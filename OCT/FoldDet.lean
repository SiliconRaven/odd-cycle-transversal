import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OCT.Fold

open Polynomial Matrix Finset

/-- Geometric shifts let ordinary distinct roots take the place of multiplicities. -/
def point (k : ℕ) : ℚ := 2^k

theorem point_injective : Function.Injective point :=
  (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective

private theorem eventually_nonzero {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ K, ∀ k ≥ K, p.eval (point k) ≠ 0 := by
  obtain ⟨k,hk⟩ := ((finite_setOfPred_isRoot hp).preimage point_injective.injOn).bddAbove
  exact ⟨k+1, fun i hi hz => by have := hk hz; omega⟩

variable {s : ℕ} (p : Fin s → Polynomial ℚ)

private noncomputable def shifts : Matrix (Fin s) (Fin s) (Polynomial ℚ) :=
  fun i j => (p j).comp (X * C (point i))

private def sample (k : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => (p j).eval (point (k+i.val))

private theorem eval_shifts (k : ℕ) :
    (shifts p).det.eval (point k) = (sample p k).det := by
  change evalRingHom _ _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ((p j).comp _).eval _ = _
  simp [sample, point, pow_add, eval_comp]

private theorem sample_apply (c : Fin s → ℚ) (k : ℕ) (i : Fin s) :
    (sample p k *ᵥ c) i = (∑ j, c j • p j).eval (point (k+i.val)) := by
  simp [mulVec, dotProduct, sample, eval_finsetSum, smul_eq_C_mul, mul_comm]

private theorem kernel_of_zero {M : Matrix (Fin s) (Fin s) ℚ} (h : M.det = 0) :
    ∃ c ≠ 0, M *ᵥ c = 0 := by
  have hn : ¬ Function.Injective M.mulVec := by
    rw [mulVec_injective_iff, linearIndependent_col_iff, nonsingular_iff_det_ne_zero]
    exact not_ne_iff.mpr h
  obtain ⟨a,b,he,hn⟩ := Function.not_injective_iff.mp hn
  exact ⟨a-b, sub_ne_zero.mpr hn, by rw [mulVec_sub, he, sub_self]⟩

private theorem zero_last {M : Matrix (Fin (s+1)) (Fin (s+1)) ℚ}
    (h : M.det = 0) (minor : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (c : Fin (s+1) → ℚ) (hz : ∀ i : Fin s, (M *ᵥ c) i.castSucc = 0) :
    (M *ᵥ c) (Fin.last s) = 0 := by
  have ha : M.adjugate (Fin.last s) (Fin.last s) ≠ 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) minor
  have he : (M.adjugate *ᵥ (M *ᵥ c)) (Fin.last s) = 0 := by
    rw [mulVec_mulVec, adjugate_mul, h, zero_smul, zero_mulVec]
    rfl
  change ∑ i, M.adjugate (Fin.last s) i * (M *ᵥ c) i = 0 at he
  rw [Fin.sum_univ_castSucc] at he
  simpa [hz, ha] using he

/-- If the full determinant vanished identically, its smaller minor would
propagate any relation from a sufficiently late window to the entire tail. -/
private theorem shifts_ne (hp : LinearIndependent ℚ p) : (shifts p).det ≠ 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    intro bad
    let q := p ∘ Fin.castSucc
    have hq := ih q (hp.comp Fin.castSucc (Fin.castSucc_injective s))
    obtain ⟨K,hK⟩ := eventually_nonzero hq
    have allzero (k : ℕ) : (sample p k).det = 0 := by rw [← eval_shifts, bad, eval_zero]
    obtain ⟨c,hc,h0⟩ := kernel_of_zero (allzero K)
    let r := ∑ i, c i • p i
    have hz : ∀ m : ℕ, r.eval (point (K+m)) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m hm =>
        by_cases small : m < s+1
        · simpa [sample_apply, r] using congrFun h0 ⟨m,small⟩
        let k := K+(m-s)
        have minor : ((sample p k).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
          change (sample q k).det ≠ 0
          rw [← eval_shifts]
          exact hK k (by dsimp [k]; omega)
        have prev (i : Fin s) : (sample p k *ᵥ c) i.castSucc = 0 := by
          rw [sample_apply]
          simpa only [k, Fin.val_castSucc, Nat.add_assoc] using hm (m-s+i.val) (by omega)
        have last := zero_last (allzero k) minor c prev
        rwa [sample_apply, Fin.val_last, show k+s=K+m by dsimp [k]; omega] at last
    have hr : r = 0 := by
      by_contra hn
      obtain ⟨L,hL⟩ := eventually_nonzero hn
      exact hL (K+L) (by omega) (hz L)
    exact hc (funext (Fintype.linearIndependent_iff.mp hp c hr))


private theorem shifts_degree {d : ℕ} (hd : ∀ i, (p i).natDegree ≤ d) :
    (shifts p).det.natDegree ≤ s*d := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin s, d := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine natDegree_comp_le.trans ?_
      have h : (X * C (point (σ i).val)).natDegree ≤ 1 := by
        exact natDegree_mul_le.trans (by simp)
      simpa using Nat.mul_le_mul (hd i) h
    _ = _ := by simp

/-- Count distinct starting positions of windows on which some nonzero
member of the given span vanishes. The member may vary with the window. -/
private theorem windows_fin {Y : Type*} [Fintype Y] {d : ℕ} (hp : LinearIndependent ℚ p)
    (hd : ∀ i, (p i).natDegree ≤ d) (k : Y → ℕ) (hk : Function.Injective k)
    (h : ∀ y, ∃ q ∈ Submodule.span ℚ (Set.range p), q ≠ 0 ∧
      ∀ i : Fin s, q.eval (point (k y + i.val)) = 0) :
    Fintype.card Y ≤ s*d := by
  have hz (y : Y) : (shifts p).det.eval (point (k y)) = 0 := by
    rw [eval_shifts]
    obtain ⟨q,hq,hn,he⟩ := h y
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hq
    by_contra bad
    have hi : Function.Injective (sample p (k y)).mulVec := by
      rw [mulVec_injective_iff, linearIndependent_col_iff, nonsingular_iff_det_ne_zero]
      exact bad
    have hc : c = 0 := by
      apply hi
      rw [mulVec_zero]
      funext i
      rw [sample_apply]
      exact he i
    exact hn (by simp [hc])
  by_contra! bad
  exact shifts_ne p hp ((shifts p).det.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (point_injective.comp hk) hz ((shifts_degree p hd).trans_lt bad))

/-- The window bound with a possibly redundant generating family. -/
theorem windows {V Y : Type*} [Fintype V] [Fintype Y] {d n : ℕ}
    (g : V → Polynomial ℚ) (hd : ∀ i, (g i).natDegree ≤ d) (hn : Fintype.card V ≤ n)
    (k : Y → ℕ) (hk : Function.Injective k)
    (h : ∀ y, ∃ q ∈ Submodule.span ℚ (Set.range g), q ≠ 0 ∧
      ∀ i : Fin n, q.eval (point (k y + i.val)) = 0) :
    Fintype.card Y ≤ (Set.range g).finrank ℚ * d := by
  classical
  obtain ⟨I,f,hf,hs,hi⟩ := exists_linearIndependent' ℚ g
  let : Fintype I := Fintype.ofInjective f hf
  let e := (Fintype.equivFin I).symm
  let q := (g ∘ f) ∘ e
  have he : Submodule.span ℚ (Set.range q) = Submodule.span ℚ (Set.range g) := by
    rw [show q = (g ∘ f) ∘ e from rfl, Set.range_comp, e.surjective.range_eq, Set.image_univ]
    exact hs
  have hc : Fintype.card I = (Set.range g).finrank ℚ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs]
    rfl
  have hb := (Fintype.card_le_of_injective f hf).trans hn
  rw [← hc]
  refine windows_fin q (hi.comp e e.injective) (fun i => hd _) k hk ?_
  intro y
  rw [he]
  obtain ⟨r,hr,hn,hz⟩ := h y
  exact ⟨r,hr,hn,fun i => hz (Fin.castLE hb i)⟩

end OCT.Fold

