import OCT.TapeAdaptive
import OCT.TapePass
import OCT.InterpolationRate

/-! The input-independent step count for the compiled search. -/
namespace OCT.Tape

open Function Filter OracleMachine
open scoped Asymptotics

variable {c e : ℕ} {f : ℕ → ℝ}

private theorem joint_rate {A : ℝ} {d C : ℕ} (hA : 0 ≤ A) (hc : 0 < C)
    (hr : f =O[atTop] Rates.satRate) (b : ℕ) :
    (fun k => (b:ℝ) * Premises.joint A d C f k) =O[atTop] Rates.octRate := by
  obtain ⟨B,hB,rate⟩ := Premises.of_bigO hr
  have hcoef := Time.coefficient_nonneg hA d
  have h : Premises.joint A d C f =O[atTop] Rates.octRate :=
    Premises.binary_bigO (by positivity) (Rates.best_quantitative hcoef hB hc rate)
  exact h.const_mul_left _

/-- Quantification of both the program and the rate precedes the graph
input. The analyzed runtime is the first halt time of the transition table. -/
theorem Compressor.machine (p : Compressor c e f) (hf : ∀ n, 0 ≤ f n)
    (hs : Rates.Sublinear f) :
    ∃ (P : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f g ∧
      ∀ n (x : GraphInput n) k, ∃ t, Clock.First (motor P) (start P (input x k)) t true ∧
        ValidOutput x k ((step P)^[t] (start P (input x k))).emitted ∧
        (t:ℝ) ≤ (inputSize n k+2:ℝ)^d * (2:ℝ)^g k := by
  obtain ⟨P,r,run⟩ := adaptive_machine (pass p) (pass_poly p) (pass_correct p) (pass_ready p)
  obtain ⟨A,hA,hM⟩ := Envelope.quasi c
  let D := Premises.thresholdDegree Solver.factor e
  let g := fun k => (r:ℝ) * Premises.joint A D Solver.factor f k
  have hC : 0 < Solver.factor := by decide
  refine ⟨P,(3*D+5)*r,g,?_,?_,?_,InterpolationRate.joint_scaled hA hC r,?_⟩
  · exact fun k => mul_nonneg (Nat.cast_nonneg _) (Premises.binary_nonneg _ _)
  · exact Premises.scaled_tendsto (Premises.joint_tendsto hA hC hs) r
  · exact fun hr => joint_rate hA hC hr r
  · intro n x k
    let I := inputSize n k
    have hI : 0 < I := by unfold I inputSize; omega
    have hn : n ≤ I := by unfold I inputSize; omega
    obtain ⟨i,hi,cap⟩ := Premises.restart_budget (C := Solver.factor) (e := e) (a := r)
      hI hA hf (hM k)
    let T := Adaptive.deadline k I c e f i
    obtain ⟨s,limit,first,out⟩ := run n x k T i (.inr ⟨hi, AdaptiveCost.deadline_mono k c hn⟩)
    refine ⟨s,first,out,(Nat.cast_le.mpr limit).trans ?_⟩
    simpa only [T, Adaptive.deadline, Preflight.fastBase_eq] using cap

end OCT.Tape
