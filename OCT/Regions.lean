import OCT.Shadow
import OCT.Dimension
import Mathlib.Data.Finset.Powerset

/-! The frequency cover of §7, on the finite sets used by the algorithm.
The empty separator is included, and no scan of all subsets of U is needed. -/
namespace OCT.Regions

open Finset
variable {U : Type} [DecidableEq U] [Fintype U]
abbrev Family (U : Type) := Finset (Finset U)

def weight (F : Family U) (J : Finset U) : ℕ := (F.filter (J ⊆ ·)).card

def region (B : ℕ) (F : Family U) (J : Finset U) : Finset U :=
  univ.filter fun u => weight F J ≤ B * weight F (insert u J)

def probes (F : Family U) : Family U := F.biUnion powerset

omit [Fintype U] in
theorem positive (F : Family U) (J : Finset U) :
    0 < weight F J ↔ J ∈ probes F := by
  simp [weight, card_pos, filter_nonempty_iff, probes]

theorem mass (F : Family U) (J : Finset U) (b : ℕ) (hsize : ∀ Z ∈ F, Z.card = b) :
    ∑ u : U, weight F (insert u J) = b * weight F J := by
  let A := F.filter (J ⊆ ·)
  have eqn (u : U) : weight F (insert u J) = (A.filter (u ∈ ·)).card := by
    unfold weight
    congr 1
    ext Z
    simp [A, insert_subset_iff, and_left_comm, and_comm, and_assoc]
  simp_rw [eqn, card_filter]
  rw [sum_comm]
  have inside (Z : Finset U) (hz : Z ∈ A) : (∑ u : U, if u ∈ Z then 1 else 0) = b := by
    simpa using hsize Z (mem_filter.mp hz).1
  rw [sum_congr rfl inside]
  simp [weight, A, mul_comm]

theorem region_size (B b : ℕ) (F : Family U) (J : Finset U) (hj : J ∈ probes F)
    (size : ∀ Z ∈ F, Z.card = b) : (region B F J).card ≤ B*b := by
  apply Nat.le_of_mul_le_mul_right _ ((positive F J).mpr hj)
  calc
    _ = ∑ _ ∈ region B F J, weight F J := by simp
    _ ≤ ∑ u ∈ region B F J, B * weight F (insert u J) :=
      sum_le_sum (fun _ hu => (mem_filter.mp hu).2)
    _ ≤ ∑ u : U, B * weight F (insert u J) := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum, mass F J b size, mul_assoc]

theorem covers (B b : ℕ) (F : Family U) (X : Finset U)
    (small : F.card < B ^ b) (large : b ≤ X.card)
    (listed : ∀ Y ⊆ X, Y.card = b → Y ∈ F) :
    ∃ J ∈ probes F, X ⊆ region B F J := by
  have extn (J : Finset U) (sub : J ⊆ X) (valid : J.card ≤ b) : J ∈ probes F := by
    obtain ⟨Y, jY, yX, cnt⟩ := exists_subsuperset_card_eq sub valid large
    exact mem_biUnion.mpr ⟨Y, listed Y yX cnt, mem_powerset.mpr jY⟩
  have find (i : ℕ) : ∀ J ⊆ X, J.card + i ≤ b → weight F J < B^i →
      ∃ Z ∈ probes F, X ⊆ region B F Z := by
    induction i with
    | zero =>
      intro J hJ sz h
      have hpos := (positive F J).mpr (extn J hJ (by omega))
      simp only [pow_zero] at h
      omega
    | succ i ih =>
      intro J hJ sz h
      by_cases hit : X ⊆ region B F J
      · exact ⟨J, extn J hJ (by omega), hit⟩
      obtain ⟨u, hu, miss⟩ := not_subset.mp hit
      have rare : B * weight F (insert u J) < weight F J := by simpa [region] using miss
      have next : weight F (insert u J) < B^i := by
        rw [pow_succ'] at h
        exact Nat.lt_of_mul_lt_mul_left (rare.trans h)
      have bound := card_insert_le u J
      exact ih (insert u J) (insert_subset hu hJ) (by omega) next
  exact find b ∅ (by simp) (by simp) (by simpa [weight] using small)

def build (m b : ℕ) (L : ℕ → Family U) : Family U :=
  (range b).biUnion L ∪ (probes (L b)).image (region (Dimension.B m b) (L b))

theorem build_spec (m b : ℕ) (L : ℕ → Family U) (hb : 0 < b) (hm : b ≤ m)
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card = j)
    (cnt : ∀ j ≤ b, (L j).card ≤ Dimension.d m j) :
    let C := build m b L
    (∀ X, (∀ j ≤ b, ∀ Y ⊆ X, Y.card = j → Y ∈ L j) → ∃ J ∈ C, X ⊆ J) ∧
      (∀ J ∈ C, J.card * b ≤ 101*m^2) ∧
      C.card ≤ (∑ j ∈ range (b+1), Dimension.d m j) + 2^b * Dimension.d m b := by
  let B := Dimension.B m b
  have sz := size b le_rfl
  have cardB := cnt b le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    by_cases hx : X.card < b
    · exact ⟨X, mem_union_left _ (mem_biUnion.mpr
        ⟨X.card, mem_range.mpr hx, hX _ hx.le _ Subset.rfl rfl⟩), Subset.rfl⟩
    obtain ⟨J, hj, inc⟩ := covers B b (L b) X
      (cardB.trans_lt (Dimension.saturation hb hm)) (by omega) (hX b le_rfl)
    exact ⟨_, mem_union_right _ (mem_image.mpr ⟨J, hj, rfl⟩), inc⟩
  · intro J hj
    have h : J.card ≤ B*b := by
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨j, jb, mem⟩ := mem_biUnion.mp hj
        have le := (mem_range.mp jb).le
        rw [size j le J mem]
        exact le.trans (Nat.le_mul_of_pos_left _ (Dimension.B_pos m b))
      obtain ⟨Y, hy, rfl⟩ := mem_image.mp hj
      exact region_size B b (L b) Y hy sz
    exact (Nat.mul_le_mul_right b h).trans (Dimension.region_bound hm)
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · refine card_biUnion_le.trans ((sum_le_sum (fun j hj => cnt j (mem_range.mp hj).le)).trans ?_)
      exact sum_le_sum_of_subset (range_mono (by omega))
    · apply card_image_le.trans
      refine card_biUnion_le.trans ?_
      have eq (Y) (hy : Y ∈ L b) : Y.powerset.card = 2^b := by rw [card_powerset, sz Y hy]
      rw [sum_congr rfl eq]
      simpa [mul_comm] using Nat.mul_le_mul_left (2^b) cardB

end OCT.Regions
