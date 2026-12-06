import OCT.FoldMatrix
import OCT.FoldDet

namespace OCT.Fold
open Polynomial Finset

variable {V : Type*} [Fintype V] {n t : ℕ}

private def starts (L : ℕ) (v : V ↪ Fin n) (x : V × Fin (L-n)) :=
  (v x.1).val * L + x.2.val

omit [Fintype V] in
private theorem starts_lt (L : ℕ) (v : V ↪ Fin n) (x : V × Fin (L-n)) :
    starts L v x < n*L := by
  have h := Nat.mul_le_mul_right L (v x.1).isLt
  rw [Nat.succ_mul] at h
  unfold starts
  omega

omit [Fintype V] in
private theorem starts_injective (L : ℕ) (v : V ↪ Fin n) :
    Function.Injective (starts L v) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  change (v x).val * L + a.val = (v y).val * L + b.val at eq
  have h : (v x).val = (v y).val := by
    rcases lt_trichotomy (v x).val (v y).val with h | h | h
    · have hh := Nat.mul_le_mul_right L h
      rw [Nat.succ_mul] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_right L h
      rw [Nat.succ_mul] at hh
      omega
  have := v.injective (Fin.ext h)
  subst y
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel eq))

private theorem width_ge (n t : ℕ) : n ≤ width n t := by
  unfold width
  cases n with
  | zero => simp
  | succ n => exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)

/-- Long disjoint zero intervals give independence even with a short
polynomial multiplier chosen separately for each vertex. -/
private theorem interval_independent (v : V ↪ Fin n) (g : V → Polynomial ℚ)
    (hd : ∀ i, (g i).natDegree ≤ n*(t+n)+t)
    (hn : ∀ i, g i ≠ 0)
    (hz : ∀ i j, j < width n t → (g i).eval (point ((v i).val * width n t + j)) = 0) :
    LinearIndependent ℚ g := by
  have hc : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective v v.injective
  let K := width n t
  have h := windows g hd hc (starts K v) (starts_injective K v) (by
    intro x
    refine ⟨g x.1, Submodule.subset_span ⟨_,rfl⟩, hn _, fun i => ?_⟩
    simp only [starts, Nat.add_assoc]
    exact hz _ _ (by change x.2.val + i.val < K; omega))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  rw [linearIndependent_iff_card_eq_finrank_span]
  apply le_antisymm _ (finrank_range_le_card g)
  by_contra! bad
  have h₁ := Nat.mul_le_mul_right (n*(t+n)+t) bad
  have h₂ := Nat.mul_le_mul_right (t+n) hc
  have h₃ := congrArg (fun i => Fintype.card V * i) (Nat.sub_add_cancel (width_ge n t))
  unfold K width at h
  unfold width at h₃
  nlinarith only [h, h₁, h₂, h₃, bad]

/-- Independent column polynomials cannot also have their supported sums
vanishing on distinct matched row intervals. -/
theorem impossible [Nonempty V] (u v : V ↪ Fin n) (g : V → Polynomial ℚ)
    (E : V → V → Prop) [DecidableRel E] (diag : ∀ i, E i i)
    (hd : ∀ i, (g i).natDegree ≤ n*(t+n)+t)
    (hn : ∀ i, g i ≠ 0)
    (hz : ∀ i j, j < width n t → (g i).eval (point ((v i).val * width n t + j)) = 0)
    (hr : ∀ i j, j < height n t →
      (∑ a, if E i a then g a else 0).eval (point (n*width n t + (u i).val * height n t + j)) = 0) :
    False := by
  classical
  let K := width n t
  let L := height n t
  let y := Sum.elim (starts K v) (fun x => n*K + starts L u x)
  have hy : Function.Injective y := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (starts_injective K v e)
    · have := starts_lt K v a
      dsimp [y] at e
      omega
    · have := starts_lt K v b
      dsimp [y] at e
      omega
    · exact congrArg Sum.inr (starts_injective L u (Nat.add_left_cancel e))
  have hc : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective v v.injective
  have hi := interval_independent v g hd hn hz
  let r (i : V) := ∑ a, if E i a then g a else 0
  let c (i a : V) := if E i a then (1:ℚ) else 0
  have he (i : V) : ∑ a, c i a • g a = r i := by simp [c, r, ite_smul]
  have hm (i : V) : r i ∈ Submodule.span ℚ (Set.range g) :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c i, he i⟩
  have hne (i : V) : r i ≠ 0 := by
    intro h
    have := Fintype.linearIndependent_iff.mp hi _ ((he i).trans h) i
    simp [c, diag] at this
  have h := windows g hd hc y hy (by
    rintro (x|x)
    · refine ⟨g x.1, Submodule.subset_span ⟨_,rfl⟩, hn _, fun i => ?_⟩
      simp only [y, Sum.elim_inl, starts, Nat.add_assoc]
      exact hz _ _ (by change x.2.val + i.val < K; omega)
    · refine ⟨r x.1, hm _, hne _, fun i => ?_⟩
      simpa only [y, Sum.elim_inr, starts, Nat.add_assoc, K, L, r] using
        hr x.1 (x.2.val+i.val) (by change x.2.val + i.val < L; omega))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    ← linearIndependent_iff_card_eq_finrank_span.mp hi, ← Nat.mul_add] at h
  have hl := Nat.le_of_mul_le_mul_left h (Fintype.card_pos (α := V))
  have hw := width_ge n t
  unfold K L width height at hl
  unfold width at hw
  omega

end OCT.Fold
