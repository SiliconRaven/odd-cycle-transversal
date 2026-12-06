import OCT.TapeRename
import OCT.TapeBits
import OCT.Resources

/-! Composition rules for fixed programs. The abstract domain X is used
only for specifications. Programs get the bits of src x, not x itself. -/
namespace OCT.Stack

variable {X Y : Type} {src dst mid : X → Bits} {b d : X → ℕ}

theorem Computes.mono (h : Computes src dst b) (le : ∀ x, b x ≤ d x) :
    Computes src dst d := by
  obtain ⟨R, fin, dec, r, cmd, run⟩ := h
  exact ⟨R, fin, dec, r, cmd, fun x => (run x).mono (le x)⟩

theorem Computes.poly (h : Computes src dst b) {c d : ℕ}
    (lim : ∀ x, b x ≤ c*((src x).length+2)^d) : Poly src dst := by
  refine ⟨Nat.log 2 c + 1 + d, h.mono (fun x => ?_)⟩
  let q := (src x).length+2
  have hc := Resources.Within.constant (q := q) (by unfold q; omega) c
  exact (lim x).trans (hc.mul (show Resources.Within q d (q^d) from le_rfl))

theorem Poly.refl (src : X → Bits) : Poly src src :=
  ⟨0, Unit, inferInstance, inferInstance, (), .skip, fun _ => ⟨0, Nat.zero_le _, .skip _⟩⟩

theorem Poly.reindex (h : Poly src dst) (r : Y → X) :
    Poly (fun y => src (r y)) (fun y => dst (r y)) := by
  obtain ⟨a, R, fin, dec, i, p, run⟩ := h
  exact ⟨a, R, fin, dec, i, p, fun y => run (r y)⟩

theorem Poly.congr (h : Poly src dst) {f g : X → Bits}
    (hi : ∀ x, src x = f x) (ho : ∀ x, dst x = g x) : Poly f g := by
  rw [← funext hi, ← funext ho]
  exact h

theorem Computes.size (h : Computes src dst b) (x : X) :
    (dst x).length ≤ (src x).length + b x := by
  obtain ⟨R, fin, dec, r, cmd, run⟩ := h
  simpa [solo, put] using (run x).length_le r

theorem Poly.size (h : Poly src dst) :
    ∃ e, ∀ x, (dst x).length + 2 ≤ ((src x).length+2)^e := by
  obtain ⟨a, h⟩ := h
  refine ⟨max 1 a + 1, fun x => ?_⟩
  let q := (src x).length + 2
  have hq : Resources.Within q 1 q := Resources.Within.linear le_rfl
  have hx : Resources.Within q a (q^a) := le_rfl
  have hy := h.size x
  have hlim : (dst x).length + 2 ≤ q+q^a := by unfold q; omega
  exact hlim.trans (hq.add hx (by unfold q; omega))

@[simp] theorem put_solo {R : Type} [DecidableEq R] (r : R) (a b : Bits) :
    put (solo r a) r b = solo r b := by simp [put, solo]

theorem Computes.trans (h : Computes src mid b) (g : Computes mid dst d) :
    Computes src dst (fun x => b x + d x) := by
  obtain ⟨R, rf, rd, i, p, hp⟩ := h
  obtain ⟨S, sf, sd, j, q, hq⟩ := g
  let z : R ⊕ S := .inl i
  refine ⟨R ⊕ S, inferInstance, inferInstance, z,
    .seq (rename p Sum.inl) (rename q (embedAt j i)), fun x => ?_⟩
  have lhs := (hp x).rename_solo (s' := solo z (src x)) Sum.inl_injective
    (by simp [z, solo, put]) (by intro k ne; simp [z, solo, put, ne])
  have rhs := (hq x).embedAt (u := solo z (mid x)) (target := i)
    (by simp [z, solo, put]) (by intro k; simp [z, solo, put])
  simp only [z, put_solo] at lhs rhs
  exact lhs.seq rhs

theorem Poly.trans (h : Poly src mid) (g : Poly mid dst) : Poly src dst := by
  obtain ⟨s, hs⟩ := h.size
  obtain ⟨a, h⟩ := h
  obtain ⟨b, g⟩ := g
  refine ⟨max a (s*b)+1, (h.trans g).mono (fun x => ?_)⟩
  let q := (src x).length+2
  have ha : Resources.Within q a (q^a) := le_rfl
  have hb : Resources.Within q s ((mid x).length+2) := hs x
  exact ha.add (hb.pow b) (by unfold q; omega)

private def writeBits : Bits → Cmd Unit
  | [] => .skip
  | b :: bs => .seq (writeBits bs) (.push () b)

private theorem write_run (bs : Bits) :
    Within (writeBits bs) (solo () []) (solo () bs) (2 * bs.length) := by
  induction bs with
  | nil => exact ⟨0, le_rfl, .skip _⟩
  | cons v vs ih =>
    have push : Within (.push () v) (solo () vs) (solo () (v::vs)) 2 :=
      ⟨2, le_rfl, by simpa [solo, put] using Exec.push (solo () vs) () v⟩
    exact (ih.seq push).mono (by simp; omega)

theorem Poly.constant (src : X → Bits) (bs : Bits) : Poly src (fun _ => bs) := by
  have h : Computes src (fun _ => bs) (fun x => 2 * (src x).length + 1 + 2 * bs.length) := by
    refine ⟨Unit, inferInstance, inferInstance, (), .seq (clear ()) (writeBits bs), fun x => ?_⟩
    have hc := clear_run (solo () (src x)) ()
    rw [put_solo] at hc
    simpa [solo, put] using hc.seq (write_run bs)
  apply h.poly (c := 2*bs.length+2) (d := 1)
  intro x
  simp only [pow_one, add_mul, mul_add]
  omega

private theorem dropRight (a b : X → Bits) : Poly (fun x => pack (a x) (b x)) a := by
  have h : Computes (fun x => pack (a x) (b x)) a
      (fun x => 40*((a x).length+(b x).length+1)+2*(b x).length+1) := by
    refine ⟨Fin 3, inferInstance, inferInstance, 0, .seq (split 0 1 2) (clear 1), fun x => ?_⟩
    have g := split_run (solo (0 : Fin 3) (pack (a x) (b x)))
      (j := 1) (h := 2) (i := 0) (by decide) (by decide) (by decide)
      (by simp [solo, put]) (by simp [solo, put]) (a := a x) (b := b x) (by simp [solo, put])
    rw [put_solo] at g
    have r := g.seq (clear_run (put (solo (0 : Fin 3) (a x)) 1 (b x)) 1)
    have undo : put (solo (0 : Fin 3) (a x)) 1 [] = solo 0 (a x) := by
      ext i
      simp [put, solo, Function.update_apply]; grind
    simpa only [Nat.add_assoc, put, Function.update_self, Function.update_idem, undo] using r
  exact h.poly (c := 44) (d := 1) (by intro x; simp; omega)

private theorem dropLeft (a b : X → Bits) : Poly (fun x => pack (a x) (b x)) b := by
  have h : Computes (fun x => pack (a x) (b x)) b (fun x => 14*(a x).length+9) := by
    refine ⟨Fin 3, inferInstance, inferInstance, 0, .seq (unpack 0 1 2) (clear 1), fun x => ?_⟩
    have g := unpack_run (solo (0 : Fin 3) (pack (a x) (b x)))
      (j := 1) (h := 2) (i := 0) (by decide) (by decide) (by decide)
      (by simp [solo, put]) (by simp [solo, put]) (a := a x) (b := b x) (by simp [solo, put])
    rw [put_solo] at g
    have r := g.seq (clear_run (put (solo (0 : Fin 3) (b x)) 1 (a x)) 1)
    have undo : put (solo (0 : Fin 3) (b x)) 1 [] = solo 0 (b x) := by
      ext i
      simp [put, solo, Function.update_apply]; grind
    simp only [put, Function.update_self, Function.update_idem, undo] at r
    exact r.mono (by dsimp; omega)
  exact h.poly (c := 15) (d := 1) (by intro x; simp; omega)

theorem Poly.left (h : Poly src (fun x => pack (dst x) (mid x))) : Poly src dst :=
  h.trans (dropRight dst mid)

theorem Poly.right (h : Poly src (fun x => pack (dst x) (mid x))) : Poly src mid :=
  h.trans (dropLeft dst mid)

theorem Computes.pair (h : Computes src dst b) (g : Computes src mid d) :
    Computes src (fun x => pack (dst x) (mid x))
      (fun x => 12*(src x).length+2 + b x + d x + 40*((dst x).length+(mid x).length+1)) := by
  obtain ⟨R, rf, rd, i, p, hp⟩ := h
  obtain ⟨S, sf, sd, j, q, hq⟩ := g
  let W := Fin 3 ⊕ (R ⊕ S)
  let z : W := .inl 0
  let y : W := .inl 1
  let t : W := .inl 2
  have zy : z ≠ y := by simp [z,y,W]
  have zt : z ≠ t := by simp [z,t,W]
  have yt : y ≠ t := by simp [y,t,W]
  let e : R → W := embedAt (.inl i : R ⊕ S) (0 : Fin 3) ∘ Sum.inl
  let f : S → W := embedAt (.inr j : R ⊕ S) (1 : Fin 3) ∘ Sum.inr
  have ei : e i = z := by simp [e,z]
  have fj : f j = y := by simp [f,y]
  have he : Function.Injective e := (embedAt_injective _ _).comp Sum.inl_injective
  have hf : Function.Injective f := (embedAt_injective _ _).comp Sum.inr_injective
  let both (a b : Bits) := put (solo z a) y b
  have changeL (a b c : Bits) : put (both a b) z c = both c b := by
    funext k
    simp [both, solo, put, Function.update_apply]; grind
  have changeR (a b c : Bits) : put (both a b) y c = both a c := by simp [both, put]
  have noR (a : Bits) : both a [] = solo z a := by simp [both, solo, put, zy.symm]
  refine ⟨W, inferInstance, inferInstance, z,
    .seq (.seq (.seq (copy z y t) (rename p e)) (rename q f)) (join z y t), fun x => ?_⟩
  have dup : Within (copy z y t) (solo z (src x)) (both (src x) (src x))
      (12*(src x).length+2) := by
    simpa [both, solo, put, zy.symm, zt.symm] using
      copy_run (solo z (src x)) zy zt yt (by simp [solo, put, zt.symm])
  have first := (hp x).rename_solo (s' := both (src x) (src x)) he
    (by simp [ei, both, solo, put, zy])
    (by intro k ne; simp [e, embedAt, ne, both, solo, put, z, y, W])
  have second := (hq x).rename_solo (s' := both (dst x) (src x)) hf
    (by simp [fj, both, put])
    (by intro k ne; simp [f, embedAt, ne, both, solo, put, z, y, W])
  rw [ei, changeL] at first
  rw [fj, changeR] at second
  have last := join_run (both (dst x) (mid x)) zy zt yt (by simp [both, solo, put, yt.symm, zt.symm])
  rw [changeL, changeR, noR] at last
  have done := ((dup.seq first).seq second).seq last
  simpa only [both, put, solo, Function.update_self, Function.update_of_ne zy] using done

theorem Poly.pair (h : Poly src dst) (g : Poly src mid) :
    Poly src (fun x => pack (dst x) (mid x)) := by
  obtain ⟨a, h⟩ := h
  obtain ⟨d, g⟩ := g
  refine (h.pair g).poly (c := 256) (d := max 1 (max a d)) (fun x => ?_)
  let s := (src x).length+2
  have pos : 0 < s := by unfold s; omega
  have ha := Nat.pow_le_pow_right pos (show a ≤ max 1 (max a d) by omega)
  have hd := Nat.pow_le_pow_right pos (show d ≤ max 1 (max a d) by omega)
  have hs := Nat.pow_le_pow_right pos (show 1 ≤ max 1 (max a d) by omega)
  have h₁ := h.size x
  have h₂ := g.size x
  simp only [s, pow_one] at *
  omega

end OCT.Stack
