import IOCT.CliqueBound
import OCT.InterpolationRate

/-! An IOCT algorithm matching the quantitative rate for ordinary OCT
would give a computable Clique time multiplier. -/
namespace IOCT.CliqueBound

open Filter Real OCT
open scoped Asymptotics

variable {g : ℕ → ℝ}

private theorem eighth_root (h : g =O[atTop] InterpolationRate.octRate) :
    ∀ᶠ k : ℕ in atTop, g k ≤ k / sqrt (Rates.scale k) := by
  obtain ⟨a, ha⟩ := h.bound
  let c := |a| + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun k : ℕ => sqrt (Rates.scale k)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  filter_upwards [ha, Rates.large, ht.eventually
    (Rates.log_small 2 (by positivity : 0 < 1 / (64*c)))] with k hk hl he
  obtain ⟨_, hl, hll, _⟩ := hl
  have hs : 0 < Rates.scale k := zero_lt_one.trans_le (Rates.scale_bounds hl).1
  have hq : 0 < sqrt (Rates.scale k) := sqrt_pos.mpr hs
  have hlog : log (sqrt (Rates.scale k)) = log (log k) / 8 := by
    unfold Rates.scale
    rw [log_sqrt (by positivity), log_sqrt (by positivity), log_sqrt (by linarith)]
    ring
  rw [hlog] at he
  have hnum : c * log (log k) ^ 2 ≤ sqrt (Rates.scale k) := by
    field_simp at he
    linarith
  have hpos : 0 ≤ InterpolationRate.octRate k := by
    unfold InterpolationRate.octRate Rates.octRate
    positivity
  rw [norm_of_nonneg hpos, norm_eq_abs] at hk
  calc
    g k ≤ c * InterpolationRate.octRate k :=
      ((le_abs_self _).trans hk).trans (mul_le_mul_of_nonneg_right
        (by dsimp [c]; linarith [le_abs_self a]) hpos)
    _ ≤ c * (k * log (log k) / Rates.scale k * log (log k)) := by
      unfold InterpolationRate.octRate Rates.octRate
      gcongr
      exact sqrt_le_self_iff.mpr (.inr hll)
    _ = k * (c * log (log k) ^ 2) / Rates.scale k := by ring
    _ ≤ k * sqrt (Rates.scale k) / Rates.scale k := by gcongr
    _ = _ := by field_simp; rw [sq_sqrt hs.le]

/-- The eventual threshold `N` is a single natural constant. Hard-coding it
in `r ↦ N + 4 ^ ((6 * (r+1)) ^ 8)` gives a computable cutoff. -/
theorem octRate_cutoff (h : g =O[atTop] InterpolationRate.octRate) :
    ∃ D, Computable D ∧ Cutoff g D := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eighth_root h)
  refine ⟨fun r => N + 4^((6 * (r+1))^8), ?_, ?_⟩
  · have pow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact (Primrec.nat_add.comp (Primrec.const N) (pow.comp (Primrec.const 4)
      (pow.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.succ) (Primrec.const 8)))).to_comp
  intro r k hk
  let w := 6 * (r+1)
  change N + 4^(w^8) ≤ k at hk
  have hp : (4 : ℝ)^(w^8) ≤ k := by exact_mod_cast (show 4^(w^8) ≤ k by omega)
  have hlog : (w : ℝ)^8 ≤ log k := calc
    _ ≤ (w : ℝ)^8 * log 4 := le_mul_of_one_le_right (by positivity)
      (by rw [log_four_eq]; linarith [log_two_gt_d9])
    _ = log ((4 : ℝ)^(w^8)) := by rw [log_pow, Nat.cast_pow]
    _ ≤ log k := log_le_log (by positivity) hp
  have hs : (w : ℝ) ≤ sqrt (Rates.scale k) := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    simpa only [← pow_mul, Nat.reduceMul] using hlog
  have hn : N ≤ k := (Nat.le_add_right _ _).trans hk
  refine (hN k hn).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  simpa only [w, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hs

end IOCT.CliqueBound
