import OCT.TapeAdaptive
import OCT.TapeSize

/-! Polynomial restarts preserve a sublinear exponent even when a
query uses a different budget and the exponent is nonmonotone. -/
namespace IOCT
open OCT Filter

private noncomputable def window (g : ℕ → ℝ) (k : ℕ) :=
  max 0 ((Finset.range (6*k+2)).sup' (by simp) g)

private theorem le_window (g : ℕ → ℝ) {k j : ℕ} (hj : j ≤ 6*k+1) :
    g j ≤ window g k :=
  (Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)

private theorem window_sublinear {g : ℕ → ℝ} (h : Rates.Sublinear g) :
    Rates.Sublinear (window g) := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε/7) (by positivity))
  obtain ⟨B, hB⟩ := exists_nat_gt (window g N / ε)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop B] with k hk hb
  apply max_le (by positivity)
  apply Finset.sup'_le
  intro j hj
  by_cases far : N ≤ j
  · have big : (j : ℝ) ≤ 7 * (k : ℝ) := by
      exact_mod_cast (show j ≤ 7*k by have := Finset.mem_range.mp hj; omega)
    calc
      _ ≤ ε/7 * j := hN j far
      _ ≤ ε/7 * (7 * k) := mul_le_mul_of_nonneg_left big (by positivity)
      _ = _ := by ring
  · exact (le_window g (k := N) (by omega)).trans
      (by rw [mul_comm]; exact (div_le_iff₀ he).1 (hB.le.trans (Nat.cast_le.mpr hb)))

/-- The input length includes a binary budget of arbitrary size. Its
contribution to the time bound is absorbed into the sublinear exponent. -/
theorem restart_sublinear {g : ℕ → ℝ} (h : Rates.Sublinear g) (d e : ℕ) :
    ∃ (a : ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) ∧
      Tendsto (fun k => f k / k) atTop (nhds 0) ∧
      ∀ n (x : GraphInput n) (k j t : ℕ), j ≤ 6*k+1 →
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g j →
        (↑(((Tape.input x k).length+t+2)^e : ℕ) : ℝ) ≤ ((n : ℝ)+2)^a * (2 : ℝ)^f k := by
  let b := 2*e
  obtain ⟨a, f, hf, sf, _, _, absorb⟩ := Tape.absorb_size (d := (d+2)*b)
    (g := fun _ => 0) (f := fun _ => 0) (fun _ => le_rfl)
    (by simp) (fun _ => Asymptotics.isBigO_zero _ _) (fun _ => Asymptotics.isBigO_zero _ _)
  have pos (k) : 0 ≤ window g k := le_max_left _ _
  have sw := (window_sublinear h).tendsto (Eventually.of_forall pos)
  refine ⟨a, fun k => f k + (b : ℝ)*window g k,
    fun k => add_nonneg (hf k) (mul_nonneg (by positivity) (pos k)), ?_, ?_⟩
  · simpa only [add_div, add_zero] using sf.add (Premises.scaled_tendsto sw b)
  intro n x k j t hj ht
  let I := inputSize n k
  have ni : n ≤ I := by unfold I inputSize; omega
  have upper : Resources.Within (I+t+2) 2 ((Tape.input x k).length+t+2) := by
    have lim := Tape.input_length x k
    have four : 4 ≤ I+t+2 := by unfold I inputSize; omega
    rw [Resources.Within, pow_two]
    exact (show (Tape.input x k).length+t+2 ≤ 4*(I+t+2) by omega).trans
      (Nat.mul_le_mul_right _ four)
  have bound : (t : ℝ) ≤ ((I : ℝ)+2)^d * (2 : ℝ)^window g k := ht.trans (by
    gcongr
    · norm_num
    · exact le_window g hj)
  calc
    _ ≤ (↑((I+t+2)^b : ℕ) : ℝ) := Nat.cast_le.mpr (upper.pow e)
    _ ≤ ((I : ℝ)+2)^((d+2)*b) * (2 : ℝ)^((b : ℝ)*window g k) :=
      Premises.slowdown (pos k) bound
    _ ≤ _ := by
      rw [Real.rpow_add (by norm_num), ← mul_assoc (((n : ℝ)+2)^a)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_zero, mul_one] using absorb n k

theorem restart_bound {g : ℕ → ℝ} (h : Tendsto (fun k => g k / k) atTop (nhds 0)) (d e : ℕ) :
    ∃ (a : ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) ∧
      Tendsto (fun k => f k / k) atTop (nhds 0) ∧
      ∀ n (x : GraphInput n) (k j t : ℕ), j ≤ 6*k+1 →
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g j →
        (↑(((Tape.input x k).length+t+2)^e : ℕ) : ℝ) ≤ ((n : ℝ)+2)^a * (2 : ℝ)^f k :=
  restart_sublinear (Premises.of_limit h) d e

end IOCT
