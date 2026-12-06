import OCT.CubicMatrix
import OCT.Coordinate
import OCT.Private

/-! Test quotients for the folded matrix. Excluded columns account for both
targets already used and inactive source ports. -/
namespace OCT.FoldRows

open Module

variable {U P : Type} [Fintype U] [Fintype P] [DecidableEq U] [DecidableEq P] {N : ℕ}

def exclude (X : Finset U) (A : Finset P) := X.disjSum (Finset.univ \ A)

def cleared (E : U → U ⊕ P → Prop) (X : Finset U) (A : Finset P) (i : U) (j : U ⊕ P) :=
  E i j ∧ j ∉ exclude X A

instance (E : U → U ⊕ P → Prop) [DecidableRel E] (X : Finset U) (A : Finset P) :
    DecidableRel (cleared E X A) :=
  fun i j => inferInstanceAs (Decidable (E i j ∧ j ∉ exclude X A))

noncomputable section

variable (P) in
def point (t : ℕ) (v : U) :=
  Coordinate.space ({Sum.inl v} ×ˢ Finset.univ : Finset ((U ⊕ P) × Fin t))

theorem units_point {n t : ℕ} (f : Fin n → U) (v : Fin n) :
    Private.units (fun i (j : Fin t) => (Sum.inl (f i), j)) v = point P t (f v) := by
  rw [Coordinate.units_eq, point]
  congr 1
  ext ⟨x, y⟩
  simp [eq_comm]

variable (t : ℕ) (u : U ↪ Fin N) (z : U ⊕ P ↪ Fin N)
  (E : U → U ⊕ P → Prop) [DecidableRel E]

def rank (X : Finset U) (A : Finset P) :=
  ((Fold.matrix t u z (cleared E X A)).map (Int.cast : ℤ → ℚ)).rank

def space (X : Finset U) (A : Finset P) :=
  Private.rows (Fold.matrix t u z E) ⊔
    Coordinate.space (exclude X A ×ˢ (Finset.univ : Finset (Fin t)))

theorem rows_augment_eq (S : Finset P) :
    Private.rows (augment t u z E S) = space t u z E ∅ S := by
  let F := ((augment t u z E S).map (Int.cast : ℤ → ℚ)).row
  let G := ((Fold.matrix t u z E).map (Int.cast : ℤ → ℚ)).row
  have left (i) : F (.inl i) = G i := rfl
  have right (p : P) (a : Fin t) :
      F (.inr (p, a)) = if p ∈ S then 0 else Pi.single (Sum.inr p, a) 1 := by
    ext j
    change (((if p ∈ S then 0 else Pi.single (Sum.inr p, a) 1 : (U ⊕ P) × Fin t → ℤ) j : ℤ) : ℚ) = _
    by_cases h : p ∈ S <;> simp [h, Pi.single_apply]
  rw [space, ← Coordinate.span_eq]
  unfold Private.rows
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i | ⟨p, a⟩, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · change F _ ∈ _
      rw [right]
      split_ifs with h
      · exact Submodule.zero_mem _
      · apply Submodule.mem_sup_right
        exact Submodule.subset_span ⟨(.inr p, a), by simp [exclude, h], rfl⟩
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨.inl i, left i⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i | p, a⟩, h, rfl⟩
      · simp [exclude] at h
      · have hp : p ∉ S := by simpa [exclude] using h
        exact Submodule.subset_span ⟨.inr (p, a), (right p a).trans (ite_eq_right hp)⟩

theorem dim_space (X : Finset U) (A : Finset P) :
    finrank ℚ (space t u z E X A) = rank t u z E X A + (exclude X A).card * t := by
  have h : Coordinate.mask (Fold.matrix t u z E)
      (exclude X A ×ˢ (Finset.univ : Finset (Fin t))) =
      Fold.matrix t u z (cleared E X A) := by
    ext i j
    by_cases hj : j.1 ∈ exclude X A <;> simp [Coordinate.mask, Fold.matrix, cleared, hj]
  rw [space, Coordinate.dim_rows_sup, h, Finset.card_product, Finset.card_fin]
  rfl

variable {X Y : Finset U} {A B : Finset P} {v : U}

omit [DecidableEq U] in
theorem space_mono (hx : X ⊆ Y) (ha : B ⊆ A) :
    space t u z E X A ≤ space t u z E Y B := by
  apply sup_le_sup_left
  apply Coordinate.mono
  exact Finset.product_subset_product
    (Finset.disjSum_mono hx (Finset.sdiff_subset_sdiff_right _ ha)) le_rfl

theorem space_insert (X : Finset U) (A : Finset P) (v : U) :
    space t u z E (insert v X) A = space t u z E X A ⊔ point P t v := by
  unfold space point
  rw [sup_assoc, ← Coordinate.union]
  congr 2
  ext ⟨i | p, a⟩ <;> simp [exclude, or_comm, eq_comm]

theorem gain_zero (A : Finset P) (hv : v ∈ X) :
    Private.gain (space t u z E X A) (point P t v) = 0 := by
  rw [Private.gain, ← space_insert, Finset.insert_eq_of_mem hv, Nat.sub_self]

theorem gain_eq (A : Finset P) (hv : v ∉ X) :
    Private.gain (space t u z E X A) (point P t v) + rank t u z E X A =
      rank t u z E (insert v X) A + t := by
  have hm := Submodule.finrank_mono (space_mono t u z E (Finset.subset_insert v X)
    (show A ⊆ A from le_rfl))
  have hc : (exclude (insert v X) A).card = (exclude X A).card + 1 := by
    simp [exclude, hv, add_right_comm]
  rw [Private.gain, ← space_insert]
  rw [dim_space, dim_space, hc, add_mul, one_mul] at hm ⊢
  omega

theorem gain_large (hv : v ∉ X)
    (h : Fintype.card U * t ≤ rank t u z E (insert v X) A) :
    t - Fintype.card U * (2 * N) ≤ Private.gain (space t u z E X A) (point P t v) := by
  have hb : rank t u z E X A ≤ Fintype.card U * Fold.height N t := by
    simpa only [rank, Fintype.card_prod, Fintype.card_fin] using
      ((Fold.matrix t u z (cleared E X A)).map (Int.cast : ℤ → ℚ)).rank_le_card_height
  rw [Fold.height, mul_add] at hb
  have := gain_eq t u z E A hv
  omega

theorem gain_small (hv : v ∉ X) (h : Fintype.card U * t ≤ rank t u z E X A)
    (h' : rank t u z E (insert v X) A ≤ (Fintype.card U - 1) * Fold.height N t) :
    Private.gain (space t u z E X A) (point P t v) ≤ Fintype.card U * (2 * N) := by
  have pos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨v⟩
  have hsum : (Fintype.card U - 1) * Fold.height N t + Fold.height N t =
      Fintype.card U * t + Fintype.card U * (2 * N) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, Fold.height, mul_add]
  have := gain_eq t u z E A hv
  have ht : t ≤ Fold.height N t := Nat.le_add_right _ _
  omega

theorem gain_top {S : Finset P} (h : Fintype.card U * t ≤ rank t u z E ∅ S) :
    Private.gain (space t u z E ∅ S) ⊤ ≤ S.card * t := by
  have he : (exclude (∅ : Finset U) S).card + S.card = Fintype.card P := by
    simp only [exclude, Finset.card_disjSum, Finset.card_empty, zero_add]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  rw [Private.gain, sup_top_eq, finrank_top, finrank_pi, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, dim_space, add_mul, ← he, add_mul]
  omega

end
end OCT.FoldRows
