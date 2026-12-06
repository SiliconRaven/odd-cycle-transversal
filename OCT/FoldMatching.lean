import OCT.Fold
import OCT.FoldSpace
import OCT.Paths

namespace OCT.FoldRows

open Finset

variable {U P : Type} [Fintype U] [Fintype P] [DecidableEq U] [DecidableEq P] {N : ℕ}
  (t : ℕ) (u : U ↪ Fin N) (z : U ⊕ P ↪ Fin N)
  (E : U → U ⊕ P → Prop) [DecidableRel E] {X : Finset U} {A : Finset P}

/-- The matching assigns every row a distinct column which survives clearing. -/
theorem lower (h : Paths.Matchable E X A) :
    Fintype.card U * t ≤ rank t u z E X A := by
  obtain ⟨f,σ,hσ⟩ := h
  apply Fold.rank_lower t u z (cleared E X A) (σ.symm.toEmbedding.trans (Paths.replacement X A f))
  intro i
  change E i (Paths.replacement X A f (σ.symm i)) ∧
    Paths.replacement X A f (σ.symm i) ∉ exclude X A
  refine ⟨by simpa using hσ (σ.symm i), ?_⟩
  by_cases hx : σ.symm i ∈ X
  · simp [exclude, hx, (f ⟨_,hx⟩).prop]
  · simp [exclude, hx]

omit [DecidableRel E] in
/-- Nonreachable surviving rows use only nonreachable nontarget columns
or deleted ports. All other rows are put into the support cover. -/
private theorem support_cover {Y : Finset (U ⊕ P)}
    (hb : Paths.Blocked E X A Y) (hy : Y.card < X.card) :
    ∃ r : Finset U, ∃ s : Finset (U ⊕ P),
      r.card + s.card < Fintype.card U ∧ ∀ i ∉ r, ∀ j ∉ s, ¬ cleared E X A i j := by
  classical
  obtain ⟨R,hp,he,hx⟩ := hb
  let B := univ.filter fun i : U => ¬ R (.inl i)
  have hX : X ⊆ B := by simpa [B, Finset.subset_iff] using hx
  refine ⟨univ \ (B \ Y.toLeft), (B \ X).disjSum Y.toRight, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, card_disjSum, card_sdiff_of_subset hX]
    have := card_le_card hX
    have := card_le_univ (B \ Y.toLeft)
    have := card_sdiff_add_card_inter B Y.toLeft
    have := card_le_card (inter_subset_right : B ∩ Y.toLeft ⊆ Y.toLeft)
    have := Y.card_toLeft_add_card_toRight
    omega
  intro i hi j hj ⟨hij,hj'⟩
  have hh : ¬ R (.inl i) ∧ Sum.inl i ∉ Y := by simpa [B] using hi
  have hn : ¬ R j := fun h => hh.1 (he j i hij h hh.2)
  cases j with
  | inl v =>
    have hv : v ∉ X := by simpa [exclude] using hj'
    simp [B, hv, hn] at hj
  | inr p =>
    exact hn (hp p (by simpa [exclude] using hj') (by simpa using hj))

/-- A blocker smaller than the target set loses at least one row block. -/
theorem upper {Y : Finset (U ⊕ P)} (hb : Paths.Blocked E X A Y) (hy : Y.card < X.card) :
    rank t u z E X A ≤ (Fintype.card U - 1) * Fold.height N t := by
  obtain ⟨r,s,hsize,hzero⟩ := support_cover E hb hy
  have h := Coordinate.rank_cover (Fold.matrix t u z (cleared E X A))
    (r ×ˢ univ) (s ×ˢ univ) (by
      intro i hi j hj
      exact ite_eq_right (hzero i.1 (by simpa using hi) j.1 (by simpa using hj)))
  simp only [card_product, card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  calc
    _ ≤ (r.card + s.card) * Fold.height N t := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end OCT.FoldRows
