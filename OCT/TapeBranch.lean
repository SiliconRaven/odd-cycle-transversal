import OCT.TapePoly

namespace OCT.Stack

variable {R : Type} [DecidableEq R]

private def dispatch (r : R) (yes no : Cmd R) : Cmd R :=
  let drop2 := Cmd.seq (.pop r) (.pop r)
  .seq (.pop r) (.branch r .skip (.seq drop2 no) (.seq drop2 yes))

private theorem pop_solo (r : R) (b : Bool) (a : Bits) :
    Exec (.pop r) (solo r (b :: a)) (solo r a) 1 := by
  simpa [solo, put] using Exec.pop (solo r (b :: a)) r

private theorem dispatch_run {r : R} {yes no : Cmd R} {a b : Bits} {n : ℕ} {v : Bool}
    (h : Within (if v then yes else no) (solo r a) (solo r b) n) :
    Within (dispatch r yes no) (solo r (pack [v] a)) (solo r b) (4+n) := by
  obtain ⟨k, hk, run⟩ := h
  refine ⟨1+(1+(1+1+k)), by omega, (pop_solo r true (v :: false :: a)).seq (.branch ?_)⟩
  have drop := (pop_solo r v (false :: a)).seq (pop_solo r false a)
  cases v <;> simpa [solo, put, pick] using drop.seq run

/-- Only the selected branch runs. The two subprograms need bounds and
correctness proofs only on the inputs where they are called. -/
theorem Poly.branch {X : Type} {src dst : X → Bits} {p : X → Prop} [DecidablePred p]
    (test : Poly src (fun x => [decide (p x)]))
    (yes : Poly (fun x : {x // p x} => src x.val) (fun x => dst x.val))
    (no : Poly (fun x : {x // ¬ p x} => src x.val) (fun x => dst x.val)) :
    Poly src dst := by
  apply (test.pair (Poly.refl src)).trans
  obtain ⟨a, R, rf, rd, i, y, hy⟩ := yes
  obtain ⟨b, S, sf, sd, j, n, hn⟩ := no
  let r : R ⊕ S := .inl i
  let q := fun x => (src x).length+2
  let D := max a b
  have h : Computes (fun x => pack [decide (p x)] (src x)) dst (fun x => 4+(q x)^D) := by
    refine ⟨R ⊕ S, inferInstance, inferInstance, r,
      dispatch r (rename y Sum.inl) (rename n (embedAt j i)), fun x => ?_⟩
    apply dispatch_run
    by_cases hx : p x
    · have go := (hy ⟨x, hx⟩).rename_solo (s' := solo r (src x)) Sum.inl_injective
        (by simp [r, solo, put]) (by intro k hne; simp [r, solo, put, hne])
      have lim : (q x)^a ≤ (q x)^D := Nat.pow_le_pow_right (by unfold q; omega) (le_max_left ..)
      simpa [r, hx] using go.mono lim
    · have go := (hn ⟨x, hx⟩).embedAt (u := solo r (src x)) (target := i)
        (by simp [r, solo, put]) (by intro k; simp [r, solo, put])
      have lim : (q x)^b ≤ (q x)^D := Nat.pow_le_pow_right (by unfold q; omega) (le_max_right ..)
      simpa [r, hx] using go.mono lim
  apply h.poly (c := 5) (d := D)
  intro x
  have pos : 0 < (q x)^D := Nat.pow_pos (by unfold q; omega)
  have le : q x ≤ (pack [decide (p x)] (src x)).length + 2 := by simp [q]
  exact (show 4+(q x)^D ≤ 5*(q x)^D by omega).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le D))

end OCT.Stack
