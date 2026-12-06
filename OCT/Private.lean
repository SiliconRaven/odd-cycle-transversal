import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Linarith

namespace OCT.Private

open Module
open scoped TensorProduct

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Dimension contributed by a block modulo the existing row space. -/
def gain (R E : Submodule ℚ V) : ℕ :=
  finrank ℚ ↥(R ⊔ E) - finrank ℚ R

section
variable [FiniteDimensional ℚ V]

theorem gain_eq (R E : Submodule ℚ V) :
    gain R E = finrank ℚ (E.map R.mkQ) := by
  have h := (R.mkQ.domRestrict (R ⊔ E)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
    LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (show R ≤ R ⊔ E from le_sup_left)).finrank_eq] at h
  unfold gain
  omega

theorem gain_le_dim (R E : Submodule ℚ V) : gain R E ≤ finrank ℚ E := by
  unfold gain
  have := Submodule.finrank_sup_add_finrank_inf_eq R E
  omega

theorem gain_anti {R S : Submodule ℚ V} (h : R ≤ S) (E : Submodule ℚ V) :
    gain S E ≤ gain R E := by
  unfold gain
  have := Submodule.finrank_sup_add_finrank_inf_eq R E
  have := Submodule.finrank_sup_add_finrank_inf_eq S E
  have := Submodule.finrank_mono (inf_le_inf_right E h)
  omega

theorem gain_mono (R : Submodule ℚ V) {E F : Submodule ℚ V} (h : E ≤ F) :
    gain R E ≤ gain R F :=
  Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_left h R)) _

theorem gain_add (R E F : Submodule ℚ V) :
    gain R E + gain (R ⊔ E) F = gain R (E ⊔ F) := by
  have := Submodule.finrank_mono (show R ≤ R ⊔ E from le_sup_left)
  have := Submodule.finrank_mono (show R ⊔ E ≤ R ⊔ E ⊔ F from le_sup_left)
  unfold gain
  rw [← sup_assoc]
  omega

variable {ι : Type} [DecidableEq ι]

theorem gain_sup_le (R : Submodule ℚ V) (B : ι → Submodule ℚ V) (s : Finset ι) :
    gain R (s.sup B) ≤ ∑ i ∈ s, gain R (B i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, gain, sup_bot_eq, Nat.sub_self, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, ← gain_add]
    exact Nat.add_le_add_left ((gain_anti le_sup_left _).trans ih) _

variable [Fintype ι]

/-- Dimension lost by omitting just one vertex block. -/
def loss (R : Submodule ℚ V) (B : ι → Submodule ℚ V) (i : ι) :=
  gain (R ⊔ (Finset.univ.erase i).sup B) (B i)

omit [FiniteDimensional ℚ V] in
theorem loss_eq (R : Submodule ℚ V) (B : ι → Submodule ℚ V) (i : ι) :
    loss R B i = finrank ℚ ↥(R ⊔ Finset.univ.sup B) -
      finrank ℚ ↥(R ⊔ (Finset.univ.erase i).sup B) := by
  unfold loss gain
  rw [sup_assoc, sup_comm _ (B i), ← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ i)]

theorem sum_loss_le (R : Submodule ℚ V) (B : ι → Submodule ℚ V) (s : Finset ι) :
    ∑ i ∈ s, loss R B i ≤ gain R (s.sup B) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : s ⊆ Finset.univ.erase i := Finset.subset_erase.mpr ⟨Finset.subset_univ _, hi⟩
    rw [Finset.sum_insert hi, Finset.sup_insert, sup_comm, ← gain_add, add_comm]
    exact Nat.add_le_add ih (gain_anti (sup_le_sup_left (Finset.sup_mono hs) R) _)

/-- A larger test space can certify a loss provided it suppresses the other blocks. -/
theorem test_loss {R S : Submodule ℚ V} (h : R ≤ S) (B : ι → Submodule ℚ V) (i : ι) :
    gain S (B i) ≤ (∑ j ∈ Finset.univ.erase i, gain S (B j)) + loss R B i := by
  let E := (Finset.univ.erase i).sup B
  calc
    _ ≤ gain S (E ⊔ B i) := gain_mono _ le_sup_right
    _ = gain S E + gain (S ⊔ E) (B i) := (gain_add ..).symm
    _ ≤ _ := Nat.add_le_add (gain_sup_le ..) (gain_anti (sup_le_sup_right h E) _)

end

def block (E : Submodule ℚ V) (F : Submodule ℚ W) : Submodule ℚ (V ⊗[ℚ] W) :=
  Submodule.map₂ (TensorProduct.mk ℚ V W) E F

def relations (R : Submodule ℚ V) (S : Submodule ℚ W) : Submodule ℚ (V ⊗[ℚ] W) :=
  block R ⊤ ⊔ block ⊤ S

@[simp] theorem block_top : block (⊤ : Submodule ℚ V) (⊤ : Submodule ℚ W) = ⊤ :=
  TensorProduct.map₂_mk_top_top_eq_top ℚ V W

theorem relations_mono {R X : Submodule ℚ V} {S Y : Submodule ℚ W}
    (h : R ≤ X) (h' : S ≤ Y) : relations R S ≤ relations X Y :=
  sup_le_sup (Submodule.map₂_le_map₂ h le_rfl) (Submodule.map₂_le_map₂ le_rfl h')

theorem dim_block (E : Submodule ℚ V) (F : Submodule ℚ W) :
    finrank ℚ (block E F) = finrank ℚ E * finrank ℚ F := by
  rw [block, ← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj
    (Flat.tensorProduct_mapIncl_injective_of_left E F), finrank_tensorProduct]

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]

theorem gain_block (R E : Submodule ℚ V) (S F : Submodule ℚ W) :
    gain (relations R S) (block E F) = gain R E * gain S F := by
  have hr : relations R S = LinearMap.range (TensorProduct.map R.subtype LinearMap.id) ⊔
      LinearMap.range (TensorProduct.map LinearMap.id S.subtype) := by
    simp [relations, block, TensorProduct.range_map]
  rw [hr, gain_eq, gain_eq, gain_eq, ← dim_block,
    ← (TensorProduct.quotientTensorQuotientEquiv R S).finrank_map_eq
      (block (E.map R.mkQ) (F.map S.mkQ))]
  unfold block
  rw [Submodule.map₂_map_map, Submodule.map_map₂, Submodule.map_map₂]
  rfl

theorem gain_relations (R : Submodule ℚ V) (S : Submodule ℚ W) :
    gain (relations R S) ⊤ = gain R ⊤ * gain S ⊤ := by
  rw [← gain_block, block_top]

variable {n t k e : ℕ}

def base (R S : Submodule ℚ V) := relations R (relations S R)

def vertex (C D : Fin n → Submodule ℚ V) (v : Fin n) :=
  block (C v) (block (C v) (D v))

/-- Vertices contributing more than half their block privately. -/
def keep (R S : Submodule ℚ V) (C D : Fin n → Submodule ℚ V) (t : ℕ) :=
  Finset.univ.filter fun v => t ^ 3 < 2 * loss (base R S) (vertex C D) v

variable {R S X Y Z : Submodule ℚ V} {C D : Fin n → Submodule ℚ V} {v : Fin n}

theorem keep_card (ht : 0 < t) (hR : gain R ⊤ ≤ k * t) (hS : gain S ⊤ ≤ k * t) :
    (keep R S C D t).card ≤ 2 * k ^ 3 := by
  let A := keep R S C D t
  have h : A.card * t ^ 3 ≤ 2 * k ^ 3 * t ^ 3 := calc
    _ = ∑ _ ∈ A, t ^ 3 := by simp
    _ ≤ ∑ i ∈ A, 2 * loss (base R S) (vertex C D) i :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ = 2 * ∑ i ∈ A, loss (base R S) (vertex C D) i := (Finset.mul_sum ..).symm
    _ ≤ 2 * gain (base R S) ⊤ := Nat.mul_le_mul_left _
      ((sum_loss_le _ _ _).trans (gain_mono _ le_top))
    _ = 2 * (gain R ⊤ * (gain S ⊤ * gain R ⊤)) := by rw [base, gain_relations, gain_relations]
    _ ≤ 2 * ((k * t) * ((k * t) * (k * t))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hR (Nat.mul_le_mul hS hR))
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h (pow_pos ht _)

private theorem threshold {g : ℕ} (ht : 16 * (n + 1) * (e + 1) ≤ t)
    (hg : (t - e) ^ 3 ≤ n * (e * t ^ 2) + g) : t ^ 3 < 2 * g := by
  have he : 8 * e ≤ t := by nlinarith
  have hn : 8 * n * e ≤ t := by nlinarith
  have hpos : 0 < t ^ 3 := pow_pos (by nlinarith) _
  have h₁ : 343 * t ^ 3 ≤ 512 * (t - e) ^ 3 := calc
    _ = (7 * t) ^ 3 := by ring
    _ ≤ (8 * (t - e)) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  have h₂ : 8 * (n * (e * t ^ 2)) ≤ t ^ 3 := calc
    _ = (8 * n * e) * t ^ 2 := by ring
    _ ≤ t * t ^ 2 := Nat.mul_le_mul_right _ hn
    _ = _ := by ring
  omega

/-- In the test quotient the distinguished block survives in all three factors.
Each competing block loses nearly all of at least one factor. -/
theorem mem_keep (ht : 16 * (n + 1) * (e + 1) ≤ t)
    (hR : R ≤ X) (hS : S ≤ Y) (hR' : R ≤ Z)
    (hC : ∀ w, finrank ℚ (C w) ≤ t) (hD : ∀ w, finrank ℚ (D w) ≤ t)
    (hx : t - e ≤ gain X (C v)) (hy : t - e ≤ gain Y (C v)) (hz : t - e ≤ gain Z (D v))
    (hw : ∀ w, w ≠ v → gain X (C w) ≤ e ∨ gain Y (C w) ≤ e ∨ gain Z (D w) ≤ e) :
    v ∈ keep R S C D t := by
  let T := relations X (relations Y Z)
  have hT : base R S ≤ T := relations_mono hR (relations_mono hS hR')
  have prod (w : Fin n) :
      gain T (vertex C D w) = gain X (C w) * (gain Y (C w) * gain Z (D w)) := by
    rw [show T = relations X (relations Y Z) from rfl, vertex, gain_block, gain_block]
  have large : (t - e) ^ 3 ≤ gain T (vertex C D v) := by
    rw [prod, show (t - e) ^ 3 = (t - e) * ((t - e) * (t - e)) by ring]
    exact Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have small (w : Fin n) (h : w ≠ v) : gain T (vertex C D w) ≤ e * t ^ 2 := by
    rw [prod]
    have x := (gain_le_dim X (C w)).trans (hC w)
    have y := (gain_le_dim Y (C w)).trans (hC w)
    have z := (gain_le_dim Z (D w)).trans (hD w)
    rcases hw w h with h | h | h
    · exact (Nat.mul_le_mul h (Nat.mul_le_mul y z)).trans_eq (by ring)
    · exact (Nat.mul_le_mul x (Nat.mul_le_mul h z)).trans_eq (by ring)
    · exact (Nat.mul_le_mul x (Nat.mul_le_mul y h)).trans_eq (by ring)
  have total : ∑ w ∈ Finset.univ.erase v, gain T (vertex C D w) ≤ n * (e * t ^ 2) := calc
    _ ≤ ∑ w ∈ Finset.univ.erase v, e * t ^ 2 :=
      Finset.sum_le_sum fun w h => small w (Finset.mem_erase.mp h).1
    _ ≤ ∑ _w : Fin n, e * t ^ 2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by simp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, threshold ht ?_⟩
  exact (large.trans (test_loss hT (vertex C D) v)).trans (Nat.add_le_add_right total _)

end
end OCT.Private
