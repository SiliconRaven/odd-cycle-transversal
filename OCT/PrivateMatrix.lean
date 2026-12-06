import Mathlib.LinearAlgebra.Matrix.Rank

namespace OCT.Private

variable {I J : Type} {n t : ℕ}

abbrev Index (I J : Type) (n t : ℕ) :=
  (I × J × J) ⊕ (J × I × J) ⊕ (J × J × I) ⊕ (Fin n × Fin t × Fin t × Fin t)

/-- The first three groups of rows encode the relations. Unselected vertex rows
are zero so the index sets stay fixed throughout the rank tests. -/
def matrix [DecidableEq J] (F G : Matrix I J ℤ) (c d : Fin n → Fin t → J)
    (s : Finset (Fin n)) : Matrix (Index I J n t) (J × J × J) ℤ
  | .inl (i, u, v), (x, y, z) => if y = u ∧ z = v then F i x else 0
  | .inr (.inl (u, i, v)), (x, y, z) => if x = u ∧ z = v then G i y else 0
  | .inr (.inr (.inl (u, v, i))), (x, y, z) => if x = u ∧ y = v then F i z else 0
  | .inr (.inr (.inr (v, a, b, k))), (x, y, z) =>
    if v ∈ s ∧ x = c v a ∧ y = c v b ∧ z = d v k then 1 else 0

noncomputable section

def rows (F : Matrix I J ℤ) : Submodule ℚ (J → ℚ) :=
  Submodule.span ℚ (Set.range (F.map (Int.cast : ℤ → ℚ)).row)

def units [DecidableEq J] (c : Fin n → Fin t → J) (v : Fin n) : Submodule ℚ (J → ℚ) :=
  Submodule.span ℚ (Set.range (fun a => Pi.single (c v a) 1))

theorem units_bound [DecidableEq J] (c : Fin n → Fin t → J) (v : Fin n) :
    Module.finrank ℚ (units c v) ≤ t := by
  exact (finrank_range_le_card (fun a => (Pi.single (c v a) 1 : J → ℚ))).trans_eq
    (Fintype.card_fin _)

def keepMatrix [Fintype J] [DecidableEq J] (F G : Matrix I J ℤ)
    (c d : Fin n → Fin t → J) : Finset (Fin n) :=
  Finset.univ.filter fun v => t ^ 3 < 2 *
    (((matrix F G c d Finset.univ).map (Int.cast : ℤ → ℚ)).rank -
     ((matrix F G c d (Finset.univ.erase v)).map (Int.cast : ℤ → ℚ)).rank)

end
end OCT.Private
