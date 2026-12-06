import OCT.Qualitative
import OCT.TimedSAT

/-! Public theorem for adjacency-table input. Both external procedures
are uniform. Their run certificates refer to the same machines that
the executable solver uses. No asymptotic estimate is an input to it. -/
namespace OCT
open Filter
open scoped Asymptotics

/-- Numbered graph given by a symmetric, loop-free Boolean table. -/
structure GraphInput (n : ℕ) where
  edges : Closure.Table n
  symm : ∀ i j, Closure.read edges i j = Closure.read edges j i
  loopless : ∀ i, Closure.read edges i i = false

def GraphInput.graph {n : ℕ} (x : GraphInput n) : SimpleGraph (Fin n) where
  Adj := fun i j => Closure.read x.edges i j = true
  symm := ⟨fun i j h => (x.symm j i).trans h⟩
  loopless := ⟨fun i h => Bool.noConfusion ((x.loopless i).symm.trans h)⟩

instance {n : ℕ} (x : GraphInput n) : DecidableRel x.graph.Adj :=
  fun i j => inferInstanceAs (Decidable (Closure.read x.edges i j = true))

def GraphInput.ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : GraphInput n where
  edges := Closure.tabulate (fun i j => decide (G.Adj i j))
  symm := by intro i j; simp only [Closure.read_tabulate, G.adj_comm i j]
  loopless := by intro i; simp

@[simp] theorem GraphInput.ofGraph_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (GraphInput.ofGraph G).graph = G := by
  ext i j
  simp [GraphInput.ofGraph, GraphInput.graph]

/-- The SAT rate is arbitrary. The size and polynomial constants for
the external cut-cover procedure are independent of the graph input. -/
structure External (cover : TimedCover.Machine) (sat : TimedSAT.Machine)
    (c a : ℕ) (f : ℕ → ℝ) : Prop where
  coverRun : ∃ p ticks, TimedCover.Runs cover p ticks ∧
    Preprocess.Spec p c ∧ Preprocess.Polynomial ticks a
  satRun : ∃ dec ticks e, TimedSAT.Runs sat dec ticks ∧ Premises.Solver dec ticks f e

variable {cover : TimedCover.Machine} {sat : TimedSAT.Machine} {c a : ℕ} {f : ℕ → ℝ}
variable (h : External cover sat c a f)

include h in
theorem External.coverOK : Preprocess.Spec (TimedCover.procedure cover a) c := by
  obtain ⟨p, ticks, runs, hp, ht⟩ := h.coverRun
  exact TimedCover.spec runs hp ht

include h in
theorem External.ready : Adaptive.Ready (TimedSAT.limited sat) := by
  obtain ⟨dec, ticks, e, runs, hs⟩ := h.satRun
  exact ⟨dec, ticks, f, e, TimedSAT.spec runs, hs⟩

/-- The actual solver. Proof fields are erased at execution. -/
def solve {n : ℕ} (x : GraphInput n) (k : ℕ) :=
  Adaptive.solve (Preprocess.wrap (TimedCover.procedure cover a))
    (Preprocess.covers h.coverOK) (TimedSAT.limited sat) h.ready (Envelope.scale c) x.graph k

/-- Dense adjacency bits, a unary vertex-count header and binary k. -/
def inputSize (n k : ℕ) := n*n + n + 2 + Nat.log 2 k

/-- Structural bit-work charging function. It is never run by solve. -/
def work {n : ℕ} (x : GraphInput n) (k : ℕ) :=
  AdaptiveCost.solveWork (TimedCover.procedure cover a) h.coverOK (TimedCover.cost cover a)
    (TimedSAT.limited sat) h.ready x.graph k (inputSize n k)

/-- Conditional, uniform general-graph OCT result in the stated cost
model. The same solver and exponent work on every input. -/
theorem subexponential (hf : Tendsto (fun n => f n / n) atTop (nhds 0)) :
    ∃ e : ℕ, ∃ g : ℕ → ℝ, (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      ∀ n (x : GraphInput n) k,
        ((solve h x k).found.isSome = true ↔
          ∃ D : Finset (Fin n), D.card ≤ k ∧ (x.graph.induce {u | u ∉ D}).IsBipartite) ∧
        (∀ s, (solve h x k).found = some s →
          s.1.card ≤ k ∧ (x.graph.induce {u | u ∉ s.1}).IsBipartite) ∧
        (work h x k : ℝ) ≤ (inputSize n k + 2 : ℝ)^e * (2 : ℝ)^g k := by
  obtain ⟨dec, ticks, E, runs, hs⟩ := h.satRun
  obtain ⟨e, g, hg, lim, rate, all⟩ :=
    Qualitative.oct _ h.coverOK _ (TimedCover.polynomial cover a)
      dec ticks hs _ (TimedSAT.spec runs) (Premises.of_limit hf)
  refine ⟨e, g, hg, lim, rate, fun n x k => ?_⟩
  exact all (Fin n) x.graph k (inputSize n k)
    (by simp only [Fintype.card_fin, inputSize]; omega) (by unfold inputSize; omega)

end OCT
