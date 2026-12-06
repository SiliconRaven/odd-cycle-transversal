import IOCT.Pinned
import IOCT.PinnedEncode
import IOCT.Barrier

/-! A speedup for independent cuts between vertices 0 and 1 of a
bipartite graph would also speed up Clique. -/
namespace IOCT.Pinned

variable {U V : Type}

theorem bipartite_comap (G : SimpleGraph V) (e : U → V) (h : G.IsBipartite) :
    (G.comap e).IsBipartite := by
  obtain ⟨c⟩ := h
  exact ⟨SimpleGraph.Coloring.mk (fun u => c (e u)) (fun a => c.valid a)⟩

theorem feasible_comap [Fintype U] [Fintype V] (G : SimpleGraph V) (e : U ≃ V)
    (s t : V) (k : ℕ) :
    Feasible (G.comap e) (e.symm s) (e.symm t) k ↔ Feasible G s t k := by
  simp only [feasible_iff_separated]
  constructor
  · rintro ⟨c,hc,hk⟩
    refine ⟨c ∘ e.symm, ⟨hc.1,hc.2.1,?_⟩, by simpa only [rare_card] using hk⟩
    exact fun u v h => hc.2.2 _ _ (by simpa using h)
  · rintro ⟨c,hc,hk⟩
    refine ⟨c ∘ e, ⟨?_,?_,fun u v h => hc.2.2 _ _ h⟩, by simpa only [rare_card] using hk⟩
    · simpa using hc.1
    · simpa using hc.2.1

open OCT OracleMachine Stack Filter
open scoped Asymptotics

/-- The two terminal indices are fixed. The input needs only the graph
and the binary budget. No behavior is required off the bipartite promise. -/
def TimeBound (P : Program) (d : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ n (x : GraphInput n) (s t : Fin n) k, s.val = 0 → t.val = 1 → x.graph.IsBipartite →
    ∃ (j : ℕ) (b : Bool), Clock.First (motor P) (start P (OCT.Tape.input x k)) j b ∧
      (b = true ↔ Feasible x.graph s t k) ∧ (j : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k

theorem encoded_iff {n r : ℕ} (x : GraphInput n) (hn : 0 < n) :
    Feasible (PinnedEncode.gadget (Clique.clash (r := r) x.graph hn)).graph
      (PinnedEncode.number _ _ (source r (Nat.clog 2 n)))
      (PinnedEncode.number _ _ (sink r (Nat.clog 2 n)))
      (Selector.budget r (Nat.clog 2 n)) ↔ Clique.Has x.graph r := by
  rw [PinnedEncode.gadget_graph]
  exact (feasible_comap _ (PinnedEncode.number _ _).symm _ _ _).trans
    ((feasible_graph _).trans (Clique.consistent_iff _ _))

variable {P : Program} {d : ℕ} {g : ℕ → ℝ}

theorem clique_clock {D : ℕ → ℕ} (io : TimeBound P d g) (cut : CliqueBound.Cutoff g D) :
    ∃ M a b e, CliqueTime M a (CliqueBound.multiplier D b e) := by
  obtain ⟨M,j,run⟩ := recode P (PinnedEncode.gadget_poly Query.graph Query.pos Query.small)
  obtain ⟨b,hb⟩ := CliqueBound.slowdown cut
  refine ⟨M, (10*d+1)*(5*j), b, 5*j, fun n x r hn hr => ?_⟩
  let h := Nat.clog 2 n
  let y := PinnedEncode.gadget (Clique.clash (r := r) x.graph hn)
  have bip : y.graph.IsBipartite := by
    rw [show y.graph = _ from PinnedEncode.gadget_graph _]
    exact bipartite_comap _ _ (bipartite _)
  obtain ⟨t,bit,ok,ans,tm⟩ := io _ y _ _ (Selector.budget r h)
    (PinnedEncode.source_val r h) (PinnedEncode.sink_val r h) bip
  obtain ⟨u,hu,first⟩ := run ⟨n,x,r,hn,hr⟩ t bit ok
  have length := input_bound x hr t
  refine ⟨u,bit,first,ans.trans (encoded_iff x hn), (hu.trans (length.pow j)).trans ?_⟩
  exact hb r n _ t 10 d (5*j) (PinnedEncode.order_bound hn hr) tm

/-- Qualitative convergence alone gives no computability guarantee for the multiplier. -/
theorem weak_clique (io : TimeBound P d g)
    (sub : Tendsto (fun k => g k / k) atTop (nhds 0)) : ∃ M a F, CliqueTime M a F := by
  obtain ⟨D,h⟩ := CliqueBound.exists_cutoff sub
  obtain ⟨M,a,_,_,go⟩ := clique_clock io h
  exact ⟨M,a,_,go⟩

theorem effective_clique (io : TimeBound P d g) (D : ℕ → ℕ)
    (comp : Computable D) (cut : CliqueBound.Cutoff g D) : CliqueFPT := by
  obtain ⟨M,a,b,e,run⟩ := clique_clock io cut
  exact ⟨M,a,_,CliqueBound.multiplier_computable comp b e,run⟩

theorem oct_rate_implies_clique (io : TimeBound P d g)
    (rate : g =O[atTop] InterpolationRate.octRate) : CliqueFPT := by
  obtain ⟨D,comp,cut⟩ := CliqueBound.octRate_cutoff rate
  exact effective_clique io D comp cut

end IOCT.Pinned
