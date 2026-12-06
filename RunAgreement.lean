import MatrixRun
import OCT.Unconditional

/-! The executable and the machine theorem decide the same instances.
Only the machine's halt time is bounded. Witnesses can differ. -/
namespace OCT
open Filter OracleMachine Tape
open scoped Asymptotics

theorem MatrixRun.decision_agrees :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      g =O[atTop] InterpolationRate.octRate ∧
      ∀ (n k : ℕ) (edges : List (ℕ × ℕ)), ∃ (t : ℕ) (yes : Bool),
        Clock.First (motor M)
          (start M (input (GraphInput.ofGraph (RunSAT.graph n edges)) k)) t yes ∧
        (∀ file b, (MatrixRun.general n k edges file b).found.isSome = yes) ∧
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k := by
  obtain ⟨M,d,g,_,lim,rate,run⟩ := vertex_subexponential
  refine ⟨M,d,g,lim,rate,fun n k edges => ?_⟩
  obtain ⟨t,yes,first,dec,_,bound⟩ := run n (GraphInput.ofGraph (RunSAT.graph n edges)) k
  rw [GraphInput.ofGraph_eq] at dec
  refine ⟨t,yes,first,fun file b => ?_,bound⟩
  have same := (MatrixRun.general_iff n k edges file b).trans dec.symm
  cases h : (MatrixRun.general n k edges file b).found.isSome <;> cases yes <;> simp_all

#print axioms MatrixRun.decision_agrees
end OCT
