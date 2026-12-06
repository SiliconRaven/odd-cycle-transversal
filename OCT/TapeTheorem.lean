import OCT.TapeCompress
import OCT.TapeRate
import OCT.TapeCodec
import OCT.TapeEdge

/-! The time variable in these theorems counts transitions of a fixed
finite program. Neither theorem is parameterized by an OCT algorithm, a
trace, a clock for graph operations, or a compiler cost assumption. -/
namespace OCT.Tape

open Function Filter OracleMachine
open scoped Asymptotics

variable {Q P : Program} {c a e : ℕ} {f : ℕ → ℝ}

/-- A single deterministic multitape program decides unrestricted vertex
OCT and emits a certificate in the affirmative case. The program and the
uniform exponent are fixed before the graph and binary budget are given. -/
theorem general_graph (cover : CoverBound Q c a) (sat : SatBound P f e)
    (rate : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f g ∧
      ∀ n (x : GraphInput n) k, ∃ t, Clock.First (motor M) (start M (input x k)) t true ∧
        ValidOutput x k ((step M)^[t] (start M (input x k))).emitted ∧
        (t : ℝ) ≤ (inputSize n k + 2 : ℝ)^d * (2 : ℝ)^g k := by
  obtain ⟨dec,ticks,e',runs,ok⟩ := (OracleMachine.external cover sat).satRun
  exact (compressor cover runs ok).machine ok.nonneg
    (rate.elim Premises.of_limit Qualitative.sublinear_of_bigO)

/-- The same premises give one uniform machine for edge bipartization. -/
theorem edge_bipartization (cover : CoverBound Q c a) (sat : SatBound P f e)
    (rate : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f g ∧
      ∀ n (x : GraphInput n) k, ∃ t, Clock.First (motor M) (start M (input x k)) t true ∧
        EdgeValidOutput x k ((step M)^[t] (start M (input x k))).emitted ∧
        (t : ℝ) ≤ (inputSize n k + 2 : ℝ)^d * (2 : ℝ)^g k := by
  obtain ⟨M,d,g,hn,hg,hq,hi,hr⟩ := general_graph cover sat rate
  exact edge_machine hn hg hq hi hr

end OCT.Tape
