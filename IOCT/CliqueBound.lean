import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! The Clique reduction has budget `1 + r * (clog 2 n + 2)`. A qualitative
little-o estimate gives a parameter multiplier. A computable cutoff suffices
for a computable multiplier, even if the real-valued exponent is unknown. -/
namespace IOCT.CliqueBound

open Filter

def Cutoff (g : ℕ → ℝ) (D : ℕ → ℕ) : Prop :=
  ∀ r k : ℕ, D r ≤ k → g k ≤ (k : ℝ) / (6 * ((r : ℝ) + 1))

variable {g : ℕ → ℝ} {D : ℕ → ℕ}

/-- Convergence alone gives thresholds by choice. -/
theorem exists_cutoff (sub : Tendsto (fun k => g k / k) atTop (nhds 0)) :
    ∃ D, Cutoff g D := by
  have each (r : ℕ) : ∃ a : ℕ, ∀ k ≥ a, g k ≤ (k : ℝ) / (6 * ((r : ℝ) + 1)) := by
    let u := 6 * ((r : ℝ) + 1)
    have small := sub.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / u by dsimp [u]; positivity))
    apply eventually_atTop.1
    filter_upwards [small, eventually_gt_atTop (0 : ℕ)] with k hk hpos
    have := (div_lt_iff₀ (show (0 : ℝ) < k by exact_mod_cast hpos)).1 hk
    simpa only [one_div, inv_mul_eq_div, u] using this.le
  choose D hD using each
  exact ⟨D, hD⟩

/-- One constant covers all exceptional small inputs at the coarsest threshold. -/
private theorem linear_bound (h : Cutoff g D) : ∃ b : ℕ, ∀ k : ℕ, g k ≤ k + (b : ℝ) := by
  let b := (Finset.range (D 0)).sup (fun k => ⌈g k⌉₊)
  refine ⟨b, fun k => ?_⟩
  by_cases hk : D 0 ≤ k
  · have := h 0 k hk
    simp only [Nat.cast_zero, zero_add, mul_one] at this
    linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) k]
  · have hm : ⌈g k⌉₊ ≤ b := Finset.le_sup (f := fun j => ⌈g j⌉₊)
      (Finset.mem_range.2 (lt_of_not_ge hk))
    have hb := (Nat.le_ceil (g k)).trans (show (⌈g k⌉₊ : ℝ) ≤ b by exact_mod_cast hm)
    linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem budget_le (r n : ℕ) :
    1 + r * (Nat.clog 2 n + 2) ≤ 6 * (r + 1) * Nat.log 2 (n + 2) := by
  let l := Nat.log 2 (n + 2)
  have hl : 1 ≤ l := Nat.le_log_of_pow_le (by decide) (by simp)
  have hc : Nat.clog 2 n ≤ l + 1 := (Nat.clog_le_iff_le_pow (by decide)).2
    ((Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self (by decide) (n + 2)).le)
  change 1 + r * (Nat.clog 2 n + 2) ≤ 6 * (r + 1) * l
  nlinarith [Nat.mul_le_mul_left r hc, Nat.mul_le_mul_left r hl]

/-- The exponential factor costs at most one extra polynomial degree. -/
theorem factor (h : Cutoff g D) :
    ∃ b : ℕ, ∀ r n : ℕ,
      (2 : ℝ)^g (1 + r * (Nat.clog 2 n + 2)) ≤ (2 : ℝ)^(D r + b) * (n + 2) := by
  obtain ⟨b, hb⟩ := linear_bound h
  refine ⟨b, fun r n => ?_⟩
  let k := 1 + r * (Nat.clog 2 n + 2)
  let l := Nat.log 2 (n + 2)
  have hexp : g k ≤ (↑(D r + b + l) : ℝ) := by
    by_cases hk : D r ≤ k
    · have big : (k : ℝ) ≤ 6 * ((r : ℝ) + 1) * (l : ℝ) := by
        exact_mod_cast budget_le r n
      have hg : g k ≤ (l : ℝ) := (h r k hk).trans
        ((div_le_iff₀ (by positivity)).2 (by rwa [mul_comm]))
      exact hg.trans (Nat.cast_le.mpr (by omega))
    · have hsmall := hb k
      rw [← Nat.cast_add] at hsmall
      exact hsmall.trans (Nat.cast_le.mpr (by omega))
  calc
    (2 : ℝ)^g k ≤ (2 : ℝ)^(↑(D r + b + l) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ)^(D r + b) * (2 : ℝ)^l := by rw [Real.rpow_natCast, pow_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)

def multiplier (D : ℕ → ℕ) (b e r : ℕ) : ℕ := (2^(D r + b) + 1)^e

theorem multiplier_computable (cD : Computable D) (b e : ℕ) :
    Computable (multiplier D b e) := by
  have p : Computable₂ (fun a k : ℕ => a ^ k) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact p.comp (Computable.succ.comp
    (p.comp (Computable.const 2) (Primrec.nat_add.to_comp.comp cD (Computable.const b))))
    (Computable.const e)

/-- Include polynomial graph expansion, the solver's polynomial factor and
polynomial simulation overhead up to the solver's actual halt time `t`. -/
theorem slowdown (h : Cutoff g D) :
    ∃ b : ℕ, ∀ r n m t s d e : ℕ, m + 2 ≤ (n + 2)^s →
      (t : ℝ) ≤ ((m : ℝ) + 2)^d * (2 : ℝ)^g (1 + r * (Nat.clog 2 n + 2)) →
      (n + t + 2)^e ≤ multiplier D b e r * (n + 2)^((s*d + 1)*e) := by
  obtain ⟨b, hb⟩ := factor h
  refine ⟨b, fun r n m t s d e hm ht => ?_⟩
  have cap : t ≤ (m + 2)^d * (2^(D r + b) * (n + 2)) := by
    exact_mod_cast ht.trans (mul_le_mul_of_nonneg_left (hb r n) (by positivity))
  have tlim : t ≤ 2^(D r + b) * (n + 2)^(s*d + 1) := by
    calc
      t ≤ ((n + 2)^s)^d * (2^(D r + b) * (n + 2)) :=
        cap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm d))
      _ = _ := by rw [pow_succ, pow_mul]; ac_rfl
  have nlim : n + 2 ≤ (n + 2)^(s*d + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have all : n + t + 2 ≤ (2^(D r + b) + 1) * (n + 2)^(s*d + 1) := by
    rw [add_mul, one_mul]
    omega
  simpa only [multiplier, mul_pow, pow_mul] using Nat.pow_le_pow_left all e

end IOCT.CliqueBound
