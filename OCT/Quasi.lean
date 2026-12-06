import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace OCT.Quasi

open Real

def u (c k : ℕ) : ℕ := Nat.clog 2 (c + 2) + 3 * Nat.clog 2 (k + 2)

private lemma log_ge (k : ℕ) : 1 ≤ log ((k : ℝ) + 3) :=
  (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_three])

private lemma clog_bound (k : ℕ) : (Nat.clog 2 (k + 2) : ℝ) ≤ 3 * log ((k : ℝ) + 3) := by
  let j := Nat.log 2 (k + 2)
  have hc : Nat.clog 2 (k + 2) ≤ j + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hj : (2 : ℝ)^j ≤ k + 3 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (by omega : k + 2 ≠ 0)).trans (Nat.le_succ (k + 2))
  have h := log_le_log (by positivity) hj
  rw [log_pow] at h
  have htwo : 1 ≤ 2 * log 2 := by
    have hl : 1 ≤ log ((2 : ℝ) ^ 2) :=
      (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_three])
    simpa only [log_pow, Nat.cast_ofNat] using hl
  have hc' : (Nat.clog 2 (k + 2) : ℝ) ≤ j + 1 := by exact_mod_cast hc
  linarith [log_ge k, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) j)]

private lemma dim_bound {c k L : ℕ} (hL : L ≤ c * (k + 1)^3) :
    2 + L ≤ 2 ^ u c k := by
  have h : 1 ≤ (k + 2)^3 := one_le_pow₀ (by omega)
  calc
    _ ≤ 2 * (k + 2)^3 + c * (k + 2)^3 := by
      apply Nat.add_le_add (by omega)
      exact hL.trans (by gcongr; omega)
    _ = (c + 2) * (k + 2)^3 := by ring
    _ ≤ 2 ^ Nat.clog 2 (c + 2) * (2 ^ Nat.clog 2 (k + 2)) ^ 3 := by
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)
    _ = _ := by unfold u; rw [pow_add, mul_comm 3, pow_mul]

/-- A quasipolynomial label/isolation budget fits the resource in the
time estimate. One constant works for all k, all dimensions bounded by
c(k+1)³ and every list size or weight satisfying the indicated bound. -/
theorem label_bound (c : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k L T : ℕ, L ≤ c * (k + 1)^3 →
      T ≤ 2 ^ (13 * u c k * (u c k + 1)) →
      ((2 + L + T : ℕ) : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2) := by
  let z := (Nat.clog 2 (c + 2) : ℝ) + 10
  refine ⟨13 * z^2 + 1, by positivity, ?_⟩
  intro k L T hL hT
  let v := u c k
  let n := 13 * v * (v + 1)
  let x := log ((k : ℝ) + 3)
  have hx : 1 ≤ x := log_ge k
  have hv : v ≤ n := by unfold n; nlinarith only [Nat.zero_le v]
  have hall : 2 + L + T ≤ 2 ^ (n+1) := calc
    _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add
      ((dim_bound hL).trans (Nat.pow_le_pow_right (by decide) hv)) hT
    _ = _ := by rw [pow_succ]; ring
  have hv' : (v : ℝ) + 1 ≤ z * x := by
    have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (c+2))) hx
    have hclog : (Nat.clog 2 (k+2) : ℝ) ≤ 3 * x := clog_bound k
    unfold v u z
    push_cast
    linarith
  have hn : (↑(n+1) : ℝ) ≤ (13 * z ^ 2 + 1) * x ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hv' 2
    unfold n
    push_cast
    nlinarith only [hx, hsq, Nat.cast_nonneg (α := ℝ) v]
  calc
    _ ≤ (2 : ℝ) ^ (n+1) := by exact_mod_cast hall
    _ ≤ exp 1 ^ (n+1) := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
    _ = exp (↑(n+1) : ℝ) := by rw [← exp_natCast_mul, mul_one]
    _ ≤ _ := exp_le_exp.mpr hn

end OCT.Quasi
