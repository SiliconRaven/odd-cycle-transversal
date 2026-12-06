import OCT.Theorem
import OCT.InterpolationRate

/-! Replace the input-length factor by a polynomial in the number of
vertices, even when the binary budget is arbitrarily large. -/
namespace OCT.Tape
open Real Filter
open scoped Asymptotics

private noncomputable def extra (k : ℕ) := log ((k : ℝ) + 1)

/-- The quantitative rate already dominates the logarithmic term
in the cost of the isolation grid. -/
private theorem extra_rate : ∀ᶠ k : ℕ in atTop, extra k ≤ 72 * Rates.octRate k := by
  have base := Rates.index_rate (A := 1) (B := 0) (C := 1) (f := fun _ => 0)
    (by norm_num) (by norm_num) (by decide) (by simp)
  have grows : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [base, eventually_ge_atTop 1, grows.eventually (eventually_ge_atTop 1)] with k h hk hl
  let m := k+1
  let b := Rates.block m (Rates.index m)
  obtain ⟨hb, hb', _⟩ := Rates.block_bounds (i := Rates.index m) (Nat.succ_pos k)
  have pos : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have small : (b : ℝ) ≤ m := Nat.cast_le.mpr hb'
  have nonneg : 0 ≤ (b : ℝ) * log (2 * m / b) :=
    mul_nonneg pos.le (log_nonneg ((le_div_iff₀ pos).mpr (by linarith)))
  have grow : 1 ≤ log ((m : ℝ)+2) :=
    hl.trans (log_le_log (by positivity) (by simp [m]; linarith))
  have hi : Rates.overhead m b ≤ 72 * Rates.octRate k := by
    norm_num [Rates.cost] at h
    exact h
  calc
    extra k ≤ log ((m : ℝ)+2) := log_le_log (by positivity) (by simp [m])
    _ ≤ log ((m : ℝ)+2)^2 := by nlinarith
    _ ≤ Rates.overhead m b := le_add_of_nonneg_right nonneg
    _ ≤ _ := hi

private theorem extra_sublinear : Rates.Sublinear extra := by
  intro ε he
  filter_upwards [extra_rate, Rates.octRate_sublinear (ε/72) (by positivity)] with k h h'
  linarith

theorem absorb_size {d : ℕ} {f g : ℕ → ℝ} (hn : ∀ k, 0 ≤ g k)
    (hs : Tendsto (fun k : ℕ => g k / k) atTop (nhds 0))
    (hq : f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate)
    (hi : InterpolationRate.Rate f g) :
    ∃ (d' : ℕ) (g' : ℕ → ℝ), (∀ k, 0 ≤ g' k) ∧
      Tendsto (fun k : ℕ => g' k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g' =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f g' ∧
      ∀ n k : ℕ, (inputSize n k + 2 : ℝ)^d * (2 : ℝ)^g k ≤
        ((n : ℝ)+2)^d' * (2 : ℝ)^g' k := by
  let z := Premises.binary extra
  refine ⟨2*d, fun k => (d : ℝ) * z k + g k,
    fun k => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Premises.binary_nonneg _ _)) (hn k),
    ?_, ?_, hi.step d, fun n k => ?_⟩
  · simpa only [add_div, zero_add] using
      (Premises.scaled_tendsto (Premises.binary_tendsto extra_sublinear) d).add hs
  · intro h
    exact ((Premises.binary_bigO (by norm_num) extra_rate).const_mul_left (d : ℝ)).add (hq h)
  · have sz : (inputSize n k + 2 : ℝ) ≤ ((n : ℝ)+2)^2 * ((k : ℝ)+1) := by
      have logk : (Nat.log 2 k : ℝ) ≤ k := Nat.cast_le.mpr (Nat.log_le_self 2 k)
      have h : (k : ℝ) ≤ ((n : ℝ)+2)^2 * k :=
        le_mul_of_one_le_left (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      unfold inputSize
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hz : (k : ℝ)+1 ≤ (2 : ℝ)^z k := by
      simpa only [extra, exp_log (by positivity : 0 < (k : ℝ)+1)] using Premises.exp_le_binary extra k
    calc
      _ ≤ (((n : ℝ)+2)^2 * (2 : ℝ)^z k)^d * (2 : ℝ)^g k := by
        gcongr
        exact sz.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
      _ = _ := by
        rw [mul_pow, ← pow_mul, rpow_add (by norm_num), mul_comm (d : ℝ),
          rpow_mul (by norm_num), rpow_natCast, mul_assoc]

end OCT.Tape
