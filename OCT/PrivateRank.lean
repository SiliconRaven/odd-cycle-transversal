import OCT.Private
import OCT.PrivateMatrix
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace OCT.Private

open Module
open scoped TensorProduct

noncomputable section

variable {I J A B V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] {n t : ℕ}

private def family (f : A → V) := Submodule.span ℚ (Set.range f)

private theorem family_le (f : A → V) (P : Submodule ℚ V) :
    family f ≤ P ↔ ∀ a, f a ∈ P := by
  rw [family, Submodule.span_le, Set.range_subset_iff]
  rfl

private theorem family_map (f : A → V) (l : V →ₗ[ℚ] W) :
    (family f).map l = family (l ∘ f) := by
  rw [family, Submodule.map_span, family, Set.range_comp]

private theorem family_sum (f : A → V) (g : B → V) :
    family (Sum.elim f g) = family f ⊔ family g := by
  apply eq_of_forall_ge_iff
  intro P
  simp only [family_le, sup_le_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]

private theorem family_select (s : Finset (Fin n)) (f : Fin n → A → V) :
    family (fun p : Fin n × A => if p.1 ∈ s then f p.1 p.2 else 0) =
      s.sup (fun v => family (f v)) := by
  apply eq_of_forall_ge_iff
  intro P
  rw [family_le, Finset.sup_le_iff]
  simp only [family_le]
  constructor
  · intro h v hv a
    simpa [hv] using h (v, a)
  · rintro h ⟨v, a⟩
    by_cases hv : v ∈ s
    · simpa [hv] using h v hv a
    · simp [hv]

private def pair (f : A → V) (g : B → W) (p : A × B) := f p.1 ⊗ₜ[ℚ] g p.2

private theorem family_pair (f : A → V) (g : B → W) :
    family (pair f g) = block (family f) (family g) := by
  unfold block family
  rw [Submodule.map₂_span_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨(a, b), rfl⟩

private theorem base_eq (R S : Submodule ℚ V) :
    base R S = block R (block ⊤ ⊤) ⊔
      (block ⊤ (block S ⊤) ⊔ block ⊤ (block ⊤ R)) := by
  rw [base, relations, relations, block_top]
  unfold block
  rw [Submodule.map₂_sup_right]

variable [Fintype J] [DecidableEq J]

private def unit (j : J) : J → ℚ := Pi.single j 1

private theorem family_unit : family (unit : J → J → ℚ) = ⊤ := by
  have h : unit = (Pi.basisFun ℚ J : J → J → ℚ) :=
    funext fun j => (Pi.basisFun_apply _ _ _).symm
  rw [h, family, Basis.span_eq]

private abbrev Triple (J : Type) := (J → ℚ) ⊗[ℚ] ((J → ℚ) ⊗[ℚ] (J → ℚ))

private def coordinates : Triple J ≃ₗ[ℚ] (J × J × J → ℚ) :=
  let b := Pi.basisFun ℚ J
  (b.tensorProduct (b.tensorProduct b)).equivFun

omit [DecidableEq J] in
private theorem coord_pure (f g h : J → ℚ) (x y z : J) :
    coordinates (f ⊗ₜ[ℚ] (g ⊗ₜ[ℚ] h)) (x, y, z) = h z * g y * f x := by
  simp [coordinates, Basis.equivFun_apply]

variable (F G : Matrix I J ℤ) (c d : Fin n → Fin t → J) (s : Finset (Fin n))

private def selected (v : Fin n) :=
  pair (unit ∘ c v) (pair (unit ∘ c v) (unit ∘ d v))

private def vectors : Index I J n t → Triple J :=
  let f := (F.map (Int.cast : ℤ → ℚ)).row
  let g := (G.map (Int.cast : ℤ → ℚ)).row
  Sum.elim (pair f (pair unit unit)) <|
  Sum.elim (pair unit (pair g unit)) <|
  Sum.elim (pair unit (pair unit f)) <|
  fun p => if p.1 ∈ s then selected c d p.1 p.2 else 0

private theorem vectors_span :
    family (vectors F G c d s) =
      base (rows F) (rows G) ⊔ s.sup (vertex (units c) (units d)) := by
  rw [base_eq]
  simp only [vectors, family_sum, family_pair, family_unit, sup_assoc]
  rw [family_select s (selected c d)]
  simp only [selected, family_pair]
  rfl

private theorem coord_vectors :
    coordinates.toLinearMap ∘ vectors F G c d s =
      ((matrix F G c d s).map (Int.cast : ℤ → ℚ)).row := by
  funext p q
  rcases q with ⟨x, y, z⟩
  rcases p with ⟨i, u, v⟩ | ⟨u, i, v⟩ | ⟨u, v, i⟩ | ⟨v, a, b, k⟩
  case inr.inr.inr =>
    by_cases hv : v ∈ s <;>
      simp [vectors, hv, selected, pair, coord_pure, unit, Pi.single_apply, matrix,
        Matrix.row, ite_and, mul_ite]
  all_goals
    simp [vectors, pair, coord_pure, unit, Pi.single_apply, matrix,
      Matrix.row, ite_and, mul_ite, ite_mul]

variable [Finite I]

/-- Every rank test is a dimension in the same tensor space, for any set of vertices. -/
theorem matrix_rank :
    ((matrix F G c d s).map (Int.cast : ℤ → ℚ)).rank =
      finrank ℚ ↥(base (rows F) (rows G) ⊔ s.sup (vertex (units c) (units d))) := by
  rw [← vectors_span, ← (coordinates (J := J)).finrank_map_eq, family_map,
    coord_vectors, family, Matrix.finrank_span_range_row]

theorem keepMatrix_eq :
    keepMatrix F G c d = keep (rows F) (rows G) (units c) (units d) t := by
  simp only [keepMatrix, keep, matrix_rank, loss_eq]

end
end OCT.Private
