import OCT.PrivateMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OCT.Coordinate

open Module Private

variable {I J : Type} [Fintype J]

/-- Zero the indicated columns, without changing the index types. -/
def mask [DecidableEq J] (F : Matrix I J ℤ) (s : Finset J) : Matrix I J ℤ :=
  fun i j => if j ∈ s then 0 else F i j

noncomputable section

def space (s : Finset J) := Pi.spanSubset ℚ (↑s : Set J)

theorem mem_space {s : Finset J} {v : J → ℚ} :
    v ∈ space s ↔ ∀ j ∉ s, v j = 0 := Pi.mem_spanSubset_iff

theorem dim_space (s : Finset J) : finrank ℚ (space s) = s.card := by
  rw [space, Pi.dim_spanSubset, Set.ncard_coe_finset]

theorem mono {s t : Finset J} (h : s ⊆ t) : space s ≤ space t :=
  fun _ hx => mem_space.mpr fun j hj => mem_space.mp hx j fun h' => hj (h h')

variable [DecidableEq J]

theorem union (s t : Finset J) : space (s ∪ t) = space s ⊔ space t := by
  unfold space Pi.spanSubset
  rw [Finset.coe_union, Set.image_union, Submodule.span_union]

theorem span_eq (s : Finset J) :
    Submodule.span ℚ ((fun j => Pi.single j 1) '' (↑s : Set J)) = space s := by
  unfold space Pi.spanSubset
  rw [show (⇑(Pi.basisFun ℚ J)) = fun j => Pi.single j 1 from
    funext fun j => Pi.basisFun_apply _ _ _]

theorem units_eq {n t : ℕ} (c : Fin n → Fin t → J) (v : Fin n) :
    units c v = space (Finset.univ.image (c v)) := by
  rw [← span_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  rfl

omit [DecidableEq J] in
private theorem rows_le {F G : Matrix I J ℤ} {s : Finset J}
    (h : ∀ i j, j ∉ s → F i j = G i j) : rows F ≤ rows G ⊔ space s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let f := (F.map (Int.cast : ℤ → ℚ)).row i
  let g := (G.map (Int.cast : ℤ → ℚ)).row i
  have hg : g ∈ rows G := Submodule.subset_span ⟨i, rfl⟩
  have hs : f - g ∈ space s := mem_space.mpr fun j hj => by
    simp [f, g, Matrix.row, h i j hj]
  exact Submodule.mem_sup.mpr ⟨g, hg, f - g, hs, add_sub_cancel _ _⟩

private theorem disjoint_mask (F : Matrix I J ℤ) (s : Finset J) :
    Disjoint (rows (mask F s)) (space s) := by
  have hm : rows (mask F s) ≤ space (Finset.univ \ s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply mem_space.mpr
    intro j hj
    have := show j ∈ s by simpa using hj
    simp [Matrix.row, mask, this]
  apply Submodule.disjoint_def.mpr
  intro f hf hg
  funext j
  by_cases h : j ∈ s
  · exact mem_space.mp (hm hf) j (by simp [h])
  · exact mem_space.mp hg j h

variable [Finite I]

/-- Modulo a coordinate space, the remaining rows contribute their masked rank. -/
theorem dim_rows_sup (F : Matrix I J ℤ) (s : Finset J) :
    finrank ℚ ↥(rows F ⊔ space s) =
      ((mask F s).map (Int.cast : ℤ → ℚ)).rank + s.card := by
  have h : rows F ⊔ space s = rows (mask F s) ⊔ space s :=
    le_antisymm (sup_le (rows_le fun i j hj => by simp [mask, hj]) le_sup_right)
      (sup_le (rows_le fun i j hj => by simp [mask, hj]) le_sup_right)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (rows (mask F s)) (space s)
  rw [(disjoint_mask F s).eq_bot, finrank_bot, add_zero, dim_space] at hd
  rw [h, hd, rows, Matrix.finrank_span_range_row]

omit [DecidableEq J] in
/-- Covering the support by rows and columns gives a rank upper bound. -/
theorem rank_cover (F : Matrix I J ℤ) (r : Finset I) (s : Finset J)
    (hzero : ∀ i ∉ r, ∀ j ∉ s, F i j = 0) :
    (F.map (Int.cast : ℤ → ℚ)).rank ≤ r.card + s.card := by
  classical
  let f := (F.map (Int.cast : ℤ → ℚ)).row
  let D := Submodule.span ℚ (Set.range (fun i : ↥r => f i))
  have h : rows F ≤ D ⊔ space s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ r
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact Submodule.mem_sup_right (mem_space.mpr fun j hj => by
        simp [Matrix.row, hzero i hi j hj])
  have hd : finrank ℚ D ≤ r.card :=
    (finrank_range_le_card (fun i : ↥r => f i)).trans_eq (Fintype.card_coe _)
  rw [← Matrix.finrank_span_range_row]
  exact (Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank D (space s)).trans
      (Nat.add_le_add hd (dim_space s).le))

end
end OCT.Coordinate
