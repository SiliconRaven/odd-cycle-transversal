import OCT.OracleCalls
import OCT.EdgeTheorem

/-! Main conclusions. External algorithms have fixed finite transition
tables. Internal work uses the structural cost model of AdaptiveCost. -/
namespace OCT
open Filter
open scoped Asymptotics

variable {Q P : OracleMachine.Program} {c a e : ℕ} {f : ℕ → ℝ}

/-- The only algorithmic premises concern general directed cut covering
and 3-SAT. Neither premise mentions OCT or a time bound for its reduction. -/
theorem general_graph (hc : OracleMachine.CoverBound Q c a)
    (hs : OracleMachine.SatBound P f e)
    (rate : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    let h := OracleMachine.external hc hs
    ∃ d : ℕ, ∃ g : ℕ → ℝ, (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      ∀ n (x : GraphInput n) k,
        ((solve h x k).found.isSome = true ↔
          ∃ D : Finset (Fin n), D.card ≤ k ∧ (x.graph.induce {u | u ∉ D}).IsBipartite) ∧
        (∀ s, (solve h x k).found = some s →
          s.1.card ≤ k ∧ (x.graph.induce {u | u ∉ s.1}).IsBipartite) ∧
        OracleCalls.steps h x k + OracleCalls.checks h x k + 8*OracleCalls.inputBits h x k +
          OracleCalls.outputAllowance h x k ≤ work h x k ∧
        (work h x k : ℝ) ≤ (inputSize n k + 2 : ℝ)^d * (2 : ℝ)^g k := by
  have h := OracleMachine.external hc hs
  have hf : Tendsto (fun n => f n / n) atTop (nhds 0) := by
    rcases rate with hr | hr
    · exact hr
    · exact (Qualitative.sublinear_of_bigO hr).tendsto (Filter.Eventually.of_forall hs.1)
  obtain ⟨d, g, nonneg, lim, bound, all⟩ := subexponential h hf
  refine ⟨d, g, nonneg, lim, bound, fun n x k => ?_⟩
  obtain ⟨ok, sound, cost⟩ := all n x k
  exact ⟨ok, sound, OracleCalls.actual_le h x k, cost⟩

/-- Edge Bipartization uses the identical external programs. -/
theorem edge_bipartization (hc : OracleMachine.CoverBound Q c a)
    (hs : OracleMachine.SatBound P f e)
    (rate : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    let h := OracleMachine.external hc hs
    EdgeTheorem.Guarantee (TimedCover.procedure (OracleMachine.cover Q) a) h.coverOK
      (TimedCover.cost (OracleMachine.cover Q) a) (TimedSAT.limited (OracleMachine.sat P))
      h.ready f := by
  have h := OracleMachine.external hc hs
  obtain ⟨p, pt, cp, hp, ht⟩ := h.coverRun
  obtain ⟨dec, ticks, E, sp, sat⟩ := h.satRun
  exact EdgeTheorem.edgeBipartization _ _ cp hp ht sp sat rate

end OCT
