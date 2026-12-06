import OCT.TapePoly

/-! Bounded iteration by one fixed program. A register outside the step
program holds a unary countdown. Each round charges both the loop test
and the pop, and the final empty test costs one more transition. -/
namespace OCT.Stack

abbrev LoopIndex {X : Type} (n : X → ℕ) := {z : X × ℕ // z.2 < n z.1}

variable {X : Type} {src : X → Bits} {n : X → ℕ} {F : X → ℕ → Bits}

private theorem countdown_run {B : X → ℕ}
    (step : Computes (fun z : LoopIndex n => F z.val.1 (z.val.2+1))
      (fun z => F z.val.1 z.val.2) (fun z => B z.val.1)) :
    Computes (fun x => pack (List.replicate (n x) true) (F x (n x))) (fun x => F x 0)
      (fun x => 12*n x + 8 + ((B x+2)*n x + 1)) := by
  obtain ⟨R, fin, dec, r, p, go⟩ := step
  let i : R ⊕ Bool := .inl r
  let j : R ⊕ Bool := .inr false
  let h : R ⊕ Bool := .inr true
  let body := Cmd.seq (.pop j) (rename p Sum.inl)
  refine ⟨R ⊕ Bool, inferInstance, inferInstance, i,
    .seq (unpack i j h) (.loop j body), fun x => ?_⟩
  let st (k : ℕ) (a : Bits) : Store (R ⊕ Bool) :=
    Sum.elim (solo r a) (solo false (List.replicate k true))
  have runs (k : ℕ) (hk : k ≤ n x) :
      Within (.loop j body) (st k (F x k)) (solo i (F x 0)) ((B x+2)*k+1) := by
    induction k with
    | zero =>
      have e : st 0 (F x 0) = solo i (F x 0) := by
        funext a
        cases a <;> simp [st, i, solo, put, Function.update_apply]
      rw [e]
      exact ⟨1, le_rfl, .done (by simp [solo, i, j, put])⟩
    | succ k ih =>
      have pop : Exec (.pop j) (st (k+1) (F x (k+1))) (st k (F x (k+1))) 1 := by
        convert Exec.pop (st (k+1) (F x (k+1))) j using 1
        funext a
        cases a with
        | inl a => simp [st, j, put]
        | inr a => cases a <;> simp [st, j, solo, put, List.replicate_succ]
      obtain ⟨t, ht, ht'⟩ := (go ⟨(x,k), hk⟩).inl (solo false (List.replicate k true))
      obtain ⟨u, hu, hu'⟩ := ih (by omega)
      change t ≤ B x at ht
      refine ⟨1+(1+t)+u, by rw [Nat.mul_succ]; omega,
        .more (by simp [st, j, solo, put, List.replicate_succ]) (.seq pop ht') hu'⟩
  let s := solo i (pack (List.replicate (n x) true) (F x (n x)))
  have start : Within (unpack i j h) s (st (n x) (F x (n x))) (12*n x+8) := by
    have e : put (put s i (F x (n x))) j (List.replicate (n x) true) =
        st (n x) (F x (n x)) := by
      funext a
      cases a <;> simp [s, st, i, j, solo, put, Function.update_apply]
    rw [← e]
    simpa only [List.length_replicate] using
      unpack_run s (i := i) (j := j) (h := h) (by simp [i, j]) (by simp [i, h])
        (by simp [j, h]) (by simp [s, solo, put, h, i]) (by simp [s, solo, put, j, i])
        (a := List.replicate (n x) true) (b := F x (n x)) (by simp [s, solo, put])
  exact start.seq (runs (n x) le_rfl)

private theorem countdown
    (init : Poly src (fun x => pack (List.replicate (n x) true) (F x (n x))))
    (step : Poly (fun z : LoopIndex n => F z.val.1 (z.val.2+1))
      (fun z => F z.val.1 z.val.2))
    {d : ℕ} (size : ∀ x i, i < n x → (F x (i+1)).length ≤ ((src x).length+2)^d) :
    Poly src (fun x => F x 0) := by
  obtain ⟨a, ha⟩ := init.size
  obtain ⟨b, hb⟩ := init
  obtain ⟨c, hc⟩ := step
  let q x := (src x).length + 2
  let e := (max d 1 + 1)*c
  have cap (z : LoopIndex n) :
      ((F z.val.1 (z.val.2+1)).length+2)^c ≤ (q z.val.1)^e := by
    have H : Resources.Within (q z.val.1) d _ := size _ _ z.property
    have H2 : 2 ≤ q z.val.1 := by unfold q; omega
    exact (H.add (Resources.Within.linear H2) H2).pow c
  have run := hb.trans (countdown_run (B := fun x => (q x)^e) (hc.mono cap))
  refine ⟨?_, run.mono (fun x => ?_)⟩
  swap
  have H2 : 2 ≤ q x := by unfold q; omega
  have hn : Resources.Within (q x) a (n x) := by
    have h := ha x
    simp only [pack_length, List.length_replicate] at h
    unfold Resources.Within q
    omega
  have power (k : ℕ) : Resources.Within (q x) k ((q x)^k) := le_rfl
  have K := Resources.Within.constant H2
  exact (power b).add ((((K 12).mul hn).add (K 8) H2).add
    ((((power e).add (K 2) H2).mul hn).succ H2) H2) H2

/-- Iterate a uniform step along a trajectory. The step only receives the
current state and is required to work only on reachable, nonfinal states. -/
theorem Poly.iterate
    (init : Poly src (fun x => pack (List.replicate (n x) true) (F x 0)))
    (step : Poly (fun z : LoopIndex n => F z.val.1 z.val.2)
      (fun z => F z.val.1 (z.val.2+1)))
    {d : ℕ} (size : ∀ x i, i < n x → (F x i).length ≤ ((src x).length+2)^d) :
    Poly src (fun x => F x (n x)) := by
  let rev (z : LoopIndex n) : LoopIndex n :=
    ⟨(z.val.1, n z.val.1 - (z.val.2+1)), by have := z.property; dsimp; omega⟩
  apply countdown (F := fun x i => F x (n x-i)) (n := n) (d := d)
  · simpa only [Nat.sub_self] using init
  · apply (step.reindex rev).congr (fun _ => rfl)
    intro z
    dsimp [rev]
    have := z.property
    congr 1
    omega
  · intro x i hi
    exact size x _ (by omega)

private def indexed (src : X → Bits) (F : X → ℕ → Bits) (x : X) (i : ℕ) :=
  pack (pack (src x) (List.replicate i true)) (F x i)

private theorem indexed_size (count : Poly src (fun x => List.replicate (n x) true))
    (d : ℕ) : ∃ e, ∀ x i, i ≤ n x → (F x i).length ≤ ((src x).length+2)^d →
      (indexed src F x i).length ≤ ((src x).length+2)^e := by
  obtain ⟨a, ha⟩ := count.size
  let m := max 1 (max d a)
  refine ⟨3+m, fun x i hi hf => ?_⟩
  let q := (src x).length+2
  have hq : 2 ≤ q := by unfold q; omega
  have raise (c : ℕ) (hc : c ≤ m) : q^c ≤ q^m :=
    Nat.pow_le_pow_right (by omega) hc
  have hn : n x + 2 ≤ q^m := by
    simpa using (ha x).trans (raise a (by unfold m; omega))
  have hs : q ≤ q^m := by simpa using raise 1 (by unfold m; omega)
  have hv := hf.trans (raise d (by unfold m; omega))
  calc
    _ ≤ 8 * q^m := by
      simp only [indexed, pack_length, List.length_replicate]
      omega
    _ ≤ q^3 * q^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 3)
    _ = q^(3+m) := (pow_add ..).symm

private theorem unary_push (m : X → ℕ) :
    Poly (fun x => List.replicate (m x) true) (fun x => List.replicate (m x+1) true) := by
  refine ⟨1, Unit, inferInstance, inferInstance, (), .push () true, fun x => ⟨2, by simp, ?_⟩⟩
  simpa [solo, put, List.replicate_succ] using Exec.push (solo () (List.replicate (m x) true)) () true

private theorem unary_pop (m : X → ℕ) :
    Poly (fun x => List.replicate (m x+1) true) (fun x => List.replicate (m x) true) := by
  refine ⟨0, Unit, inferInstance, inferInstance, (), .pop (), fun x => ⟨1, le_rfl, ?_⟩⟩
  simpa [solo, put, List.replicate_succ] using Exec.pop (solo () (List.replicate (m x+1) true)) ()

/-- Ascending indexed iteration. The step receives the original input,
a unary index i and state i, and returns state i+1. -/
theorem Poly.ascend
    (count : Poly src (fun x => List.replicate (n x) true))
    (init : Poly src (fun x => F x 0))
    (step : Poly (fun z : LoopIndex n =>
      pack (pack (src z.val.1) (List.replicate z.val.2 true)) (F z.val.1 z.val.2))
      (fun z => F z.val.1 (z.val.2+1)))
    {d : ℕ} (size : ∀ x i, i < n x → (F x i).length ≤ ((src x).length+2)^d) :
    Poly src (fun x => F x (n x)) := by
  obtain ⟨e, he⟩ := indexed_size (F := F) count d
  have run : Poly src (fun x => indexed src F x (n x)) := by
    apply Poly.iterate (n := n) (F := indexed src F) (d := e)
    · exact count.pair (((Poly.refl src).pair (Poly.constant src [])).pair init)
    · have h := Poly.refl (fun z : LoopIndex n => indexed src F z.val.1 z.val.2)
      exact (h.left.left.pair (h.left.right.trans (unary_push (fun z : LoopIndex n => z.val.2)))).pair step
    · exact fun x i hi => he x i hi.le (size x i hi)
  exact run.right

/-- Descending indexed iteration. At index i the step receives the original
input, unary i and state i+1, and returns state i. -/
theorem Poly.descend
    (count : Poly src (fun x => List.replicate (n x) true))
    (init : Poly src (fun x => F x (n x)))
    (step : Poly (fun z : LoopIndex n =>
      pack (pack (src z.val.1) (List.replicate z.val.2 true)) (F z.val.1 (z.val.2+1)))
      (fun z => F z.val.1 z.val.2))
    {d : ℕ} (size : ∀ x i, i ≤ n x → (F x i).length ≤ ((src x).length+2)^d) :
    Poly src (fun x => F x 0) := by
  obtain ⟨e, he⟩ := indexed_size (F := F) count d
  have run : Poly src (fun x => indexed src F x 0) := by
    apply countdown (n := n) (F := indexed src F) (d := e)
    · exact count.pair (((Poly.refl src).pair count).pair init)
    · have h := Poly.refl (fun z : LoopIndex n => indexed src F z.val.1 (z.val.2+1))
      have k := h.left.left.pair (h.left.right.trans (unary_pop (fun z : LoopIndex n => z.val.2)))
      exact k.pair ((k.pair h.right).trans step)
    · exact fun x i hi => he x (i+1) hi (size x (i+1) hi)
  exact run.right

end OCT.Stack
