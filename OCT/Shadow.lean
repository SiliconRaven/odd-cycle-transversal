import Mathlib.Data.Sym.Card
import OCT.Selection
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Coefficients of the product in §6. At depth j only pairs of
degree-j monomials are stored. Multiplication goes from one level to
the next, without indexing all ordered sequences of choices. -/
namespace OCT.Shadow

variable {U S T K Γ : Type} [Fintype S] [Fintype T]
variable [DecidableEq S] [DecidableEq T]

abbrev Row (S T : Type) (j : ℕ) := Sym S j × Sym T j

theorem row_count (j : ℕ) : Fintype.card (Row S T j) =
    (Fintype.card S + j - 1).choose j * (Fintype.card T + j - 1).choose j := by
  simp [Row, Sym.card_sym_eq_choose]

section
variable [CommSemiring K]

def monomial (p : S → K) (q : T → K) {j : ℕ} (u : Row S T j) : K :=
  (u.1.val.map p).prod * (u.2.val.map q).prod

def eval (p : S → K) (q : T → K) (j : ℕ) : (Row S T j → K) →ₗ[K] K :=
  dotProductBilin K K (monomial p q)

def step (a : S → K) (b : T → K) {j : ℕ} (c : Row S T j → K) :
    Row S T (j+1) → K :=
  ∑ i, ∑ l, ∑ u : Row S T j,
    Pi.single (Sym.cons i u.1, Sym.cons l u.2) (a i * b l * c u)

theorem eval_step (a p : S → K) (b q : T → K) (j : ℕ) (c : Row S T j → K) :
    eval p q (j+1) (step a b c) = (a ⬝ᵥ p) * (b ⬝ᵥ q) * eval p q j c := by
  unfold step
  simp only [map_sum]
  change (∑ i, ∑ l, ∑ u : Row S T j, monomial p q ⬝ᵥ
    Pi.single (Sym.cons i u.1, Sym.cons l u.2) (a i * b l * c u)) =
      (a ⬝ᵥ p) * (b ⬝ᵥ q) * (monomial p q ⬝ᵥ c)
  simp only [dotProduct_single]
  simp only [dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum _ _ (a i * p i), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [monomial, Sym.cons, Multiset.map_cons, Multiset.prod_cons]
  ac_rfl

def coeff (a : U → S → K) (b : U → T → K) : (j : ℕ) → List U → Row S T j → K
  | 0, _ => Pi.single (Sym.nil, Sym.nil) 1
  | _+1, [] => 0
  | j+1, u::us => step (a u) (b u) (coeff a b j us)

theorem eval_coeff (a : U → S → K) (b : U → T → K) (p : S → K) (q : T → K)
    (us : List U) (j : ℕ) (hlen : us.length = j) :
    eval p q j (coeff a b j us) =
      (us.map fun u => (a u ⬝ᵥ p) * (b u ⬝ᵥ q)).prod := by
  subst j
  induction us with
  | nil =>
    change monomial p q ⬝ᵥ Pi.single (Sym.nil, Sym.nil) 1 = 1
    rw [dotProduct_single]
    simp [monomial, Sym.nil]
  | cons u us ih =>
    simp only [List.length_cons, coeff, eval_step, ih, List.map_cons, List.prod_cons]

variable [LinearOrder U]

def column (a : U → S → K) (b : U → T → K) (j : ℕ) (Y : Finset U) :=
  coeff a b j (Y.sort (· ≤ ·))

theorem eval_column (a : U → S → K) (b : U → T → K) (p : S → K) (q : T → K)
    (Y : Finset U) (j : ℕ) (hj : Y.card = j) :
    eval p q j (column a b j Y) = ∏ u ∈ Y, (a u ⬝ᵥ p) * (b u ⬝ᵥ q) := by
  unfold column
  rw [eval_coeff _ _ _ _ _ _ (by simpa using hj)]
  unfold Finset.prod
  rw [← Finset.sort_eq Y (· ≤ ·)]
  rfl

end

variable [LinearOrder U] [Field K] [LinearOrderedCommGroupWithZero Γ]

def Separates (v : Valuation K Γ) (a : U → S → K) (b : U → T → K)
    (X : Finset U) : Prop :=
  ∀ Y ⊆ X, ∃ (p : S → K) (q : T → K),
    (∀ i ∈ Y, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q)) = 1) ∧
    (∀ i ∉ Y, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q)) < 1)

theorem isolated_column (v : Valuation K Γ) (a : U → S → K) (b : U → T → K)
    (X : Finset U) (hs : Separates v a b X) {Y : Finset U} (hY : Y ⊆ X)
    (j : ℕ) (hj : Y.card = j) :
    ∃ f : (Row S T j → K) →ₗ[K] K, v (f (column a b j Y)) = 1 ∧
      ∀ Z : Finset U, Z.card = j → Z ≠ Y → v (f (column a b j Z)) < 1 := by
  obtain ⟨p, q, on, off⟩ := hs Y hY
  refine ⟨eval p q j, ?_, ?_⟩
  · rw [eval_column _ _ _ _ _ _ hj, map_prod]
    exact Finset.prod_eq_one on
  · intro Z hz ne
    have hn : ¬ Z ⊆ Y := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega))
    obtain ⟨u, hu, hnot⟩ := Finset.not_subset.mp hn
    rw [eval_column _ _ _ _ _ _ hz, map_prod, ← Finset.mul_prod_erase _ _ hu]
    have small : (∏ i ∈ Z.erase u, v ((a i ⬝ᵥ p) * (b i ⬝ᵥ q))) ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ => zero_le)
      intro i _
      by_cases h : i ∈ Y
      · exact le_of_eq (on i h)
      · exact le_of_lt (off i h)
    refine lt_of_le_of_lt ?_ (off u hnot)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left small (show 0 ≤ v ((a u ⬝ᵥ p) * (b u ⬝ᵥ q)) from zero_le)

variable [Fintype U]

/-- Lists the input columns and row indices. All conclusions are independent
of the tie-breaking order. The size condition forbids superfluous copies. -/
structure Scan (U S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] where
  entries : (j : ℕ) → Finset (Finset U) → List (Finset U × Row S T j)
  mem : ∀ j s i r, (i, r) ∈ entries j s ↔ i ∈ s
  length : ∀ j s, (entries j s).length = s.card * Fintype.card (Row S T j)

def extend (L : Finset (Finset U)) : Finset (Finset U) :=
  L.biUnion fun Y => (Finset.univ \ Y).image (fun u => insert u Y)

theorem mem_extend (L : Finset (Finset U)) (Z : Finset U) :
    Z ∈ extend L ↔ ∃ Y ∈ L, ∃ u ∉ Y, insert u Y = Z := by
  simp [extend]

theorem extend_card (L : Finset (Finset U)) :
    (extend L).card ≤ L.card * Fintype.card U := by
  unfold extend
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := L) fun Y _ =>
    (Finset.card_image_le (f := fun u => insert u Y) (s := Finset.univ \ Y)).trans
      (Finset.card_le_univ _)

variable (scan : Scan U S T) (v : Valuation K Γ) (a : U → S → K) (b : U → T → K)

def layer : ℕ → Finset (Finset U)
  | 0 => {∅}
  | j+1 => Selection.pivots v (Fintype.card (Row S T (j+1)))
      (scan.entries (j+1) (extend (layer j))) (column a b (j+1))

/-- Simultaneous guarantee for all separable X. The algorithm never reads X
or the vectors witnessing separation. -/
theorem layer_spec (j : ℕ) :
    let L := layer scan v a b j
    L.card ≤ Fintype.card (Row S T j) ∧ (∀ Y ∈ L, Y.card = j) ∧
      ∀ X : Finset U, Separates v a b X → ∀ Y ⊆ X, Y.card = j → Y ∈ L := by
  induction j with
  | zero => simp [layer, row_count]
  | succ j ih =>
    let L := layer scan v a b j
    let s := extend L
    obtain ⟨_, size, allX⟩ := ih
    have sizes (Y : Finset U) (hY : Y ∈ s) : Y.card = j+1 := by
      obtain ⟨Z, hZ, u, hu, rfl⟩ := (mem_extend L Y).mp hY
      rw [Finset.card_insert_of_notMem hu, size Z hZ]
    obtain ⟨sub, count, gen⟩ := Selection.pivots_spec v (Fintype.card (Row S T (j+1)))
      (scan.entries (j+1) s) (column a b (j+1)) Finset.univ s
      (by simp [scan.mem]) rfl
    refine ⟨count, fun Y hy => sizes Y (sub hy), ?_⟩
    intro X hs Y hY hj
    have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    have hZ : Y.erase u ∈ L := allX X hs (Y.erase u) ((Finset.erase_subset _ _).trans hY)
      (by rw [Finset.card_erase_of_mem hu, hj]; omega)
    have hy : Y ∈ s := (mem_extend L Y).mpr
      ⟨Y.erase u, hZ, u, Finset.notMem_erase _ _, Finset.insert_erase hu⟩
    obtain ⟨f, unit, rest⟩ := isolated_column v a b X hs hY (j+1) hj
    exact Selection.retained v sub gen hy f unit (fun Z hZ => rest Z (sizes Z hZ))

end OCT.Shadow
