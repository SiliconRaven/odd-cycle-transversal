import OCT.TapeTheorem
import OCT.TapeDecision
import OCT.TapeSize

/-! Public machine-time theorems. The halting Boolean is the decision.
The emitted string, stored last bit first, also contains the certificate.
Time is bounded in terms of the vertex count n and the original k. -/
namespace OCT.Tape

open Function Filter OracleMachine
open scoped Asymptotics

variable {Q P : Program} {c a e : ℕ} {f : ℕ → ℝ}

theorem vertex_time (cover : CoverBound Q c a) (sat : SatBound P f e)
    (rate : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f g ∧
      ∀ n (x : GraphInput n) k, ∃ (t : ℕ) (yes : Bool),
        Clock.First (motor M) (start M (input x k)) t yes ∧
        (yes = true ↔ ∃ D : Finset (Fin n), D.card ≤ k ∧
          (x.graph.induce {v | v ∉ D}).IsBipartite) ∧
        ValidOutput x k ((step M)^[t] (start M (input x k))).emitted ∧
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k := by
  obtain ⟨M,d,g,hg,hlim,hr,hi,run⟩ := general_graph cover sat rate
  obtain ⟨d',g',hn,hl,hq,hi',bd⟩ := absorb_size (d := d) hg hlim hr hi
  refine ⟨decision M,d',g',hn,hl,hq,hi',fun n x k => ?_⟩
  obtain ⟨t,first,good,time⟩ := run n x k
  obtain ⟨first',out⟩ := decision_first first rfl
  refine ⟨t,_,first',?_,out.symm ▸ good,time.trans (bd n k)⟩
  have neg := good.negative
  rcases good with ⟨eq,_⟩ | ⟨s,_,eq⟩ <;> simp [eq] at neg ⊢ <;> exact neg

theorem edge_time (cover : CoverBound Q c a) (sat : SatBound P f e)
    (rate : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f g ∧
      ∀ n (x : GraphInput n) k, ∃ (t : ℕ) (yes : Bool),
        Clock.First (motor M) (start M (input x k)) t yes ∧
        (yes = true ↔ ∃ D : Finset x.graph.edgeSet, D.card ≤ k ∧
          (x.graph.deleteEdges (EdgeTheorem.removed _ D)).IsBipartite) ∧
        EdgeValidOutput x k ((step M)^[t] (start M (input x k))).emitted ∧
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k := by
  obtain ⟨M,d,g,hg,hlim,hr,hi,run⟩ := edge_bipartization cover sat rate
  obtain ⟨d',g',hn,hl,hq,hi',bd⟩ := absorb_size (d := d) hg hlim hr hi
  refine ⟨decision M,d',g',hn,hl,hq,hi',fun n x k => ?_⟩
  obtain ⟨t,first,good,time⟩ := run n x k
  obtain ⟨first',out⟩ := decision_first first rfl
  refine ⟨t,_,first',?_,out.symm ▸ good,time.trans (bd n k)⟩
  have neg := good.negative
  rcases good with ⟨eq,_⟩ | ⟨s,_,_,eq⟩ <;> simp [eq] at neg ⊢ <;> exact neg

end OCT.Tape
