import OCT.EdgeCost
import OCT.Qualitative
import OCT.TimedSAT
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Edge Bipartization from timed SAT and cut covering (§10)

Labels are the actual undirected edges of a finite simple graph.
Canonical endpoint order is computable. The vertex solver runs on
the gadget with tabulated adjacency; it returns a real deletion set.
The work theorem uses the same structural bit model as vertex OCT.
-/

namespace OCT.EdgeTheorem

open Filter
open scoped Asymptotics

variable {V : Type} [LinearOrder V]

private def ends : Sym2 V → V × V :=
  Sym2.lift ⟨fun x y => (min x y, max x y), by intro a b; exact Prod.ext (min_comm _ _) (max_comm _ _)⟩

private theorem ends_spec (e : Sym2 V) : s((ends e).1, (ends e).2) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases le_total a b with h | h
    · simp [ends, min_eq_left h, max_eq_right h]
    · simp [ends, min_eq_right h, max_eq_left h, Sym2.eq_swap]

variable (G : SimpleGraph V)

def endpoint (e : G.edgeSet) (b : Bool) : V :=
  if b then (ends e.val).2 else (ends e.val).1

@[simp] theorem endpoint_spec (e : G.edgeSet) :
    s(endpoint G e false, endpoint G e true) = e.val := ends_spec e.val

@[instance_reducible] def edgeOrder : LinearOrder G.edgeSet :=
  LinearOrder.lift' (fun e => toLex (ends e.val)) (by
    intro e f h
    have hh : ends e.val = ends f.val := congrArg ofLex h
    exact Subtype.ext ((ends_spec _).symm.trans (by rw [hh, ends_spec])))

/-- The actual unordered edges removed from G. -/
def removed (D : Finset G.edgeSet) : Set (Sym2 V) :=
  Subtype.val '' (D : Set G.edgeSet)

omit [LinearOrder V] in
@[simp] theorem mem_removed (e : G.edgeSet) (D : Finset G.edgeSet) :
    e.val ∈ removed G D ↔ e ∈ D := by simp [removed]

theorem bipartite (D : Finset G.edgeSet) (k : ℕ) :
    (∃ c, Edge.Valid (endpoint G) k (D,c)) ↔
      D.card ≤ k ∧ (G.deleteEdges (removed G D)).IsBipartite := by
  let H := G.deleteEdges (removed G D)
  constructor
  · rintro ⟨c,hk,h⟩
    have valid {u v} (ha : H.Adj u v) : c u ≠ c v := by
      obtain ⟨ha,hd⟩ := SimpleGraph.deleteEdges_adj.mp ha
      let e : G.edgeSet := ⟨s(u,v), ha⟩
      have hn : e ∉ D := mt (mem_removed G e D).mpr hd
      have he := h e hn
      rcases Sym2.eq_iff.mp (endpoint_spec G e) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · simpa [h₁, h₂] using he
      · simpa [h₁, h₂] using he.symm
    exact ⟨hk, ⟨H.recolorOfEquiv finTwoEquiv.symm (SimpleGraph.Coloring.mk c valid)⟩⟩
  · rintro ⟨hk,⟨t⟩⟩
    let c := H.recolorOfEquiv finTwoEquiv t
    refine ⟨c,hk,fun e he => c.valid ?_⟩
    rw [show H = G.deleteEdges (removed G D) from rfl, SimpleGraph.deleteEdges_adj,
      ← SimpleGraph.mem_edgeSet, endpoint_spec, mem_removed]
    exact ⟨e.property, he⟩

variable [Fintype V] [Fintype G.edgeSet]

private abbrev Node (k : ℕ) := Edge.Vertex V G.edgeSet k
private abbrev gadget (k : ℕ) := Edge.graph (endpoint G) k

private def table (k : ℕ) : Finset (Node G k × Node G k) :=
  Finset.univ.filter (fun p => (gadget G k).Adj p.1 p.2)

@[instance_reducible] private def lookup (k : ℕ) (t : Finset (Node G k × Node G k)) (ht : t = table G k) :
    DecidableRel (gadget G k).Adj :=
  letI : DecidableEq (Node G k) := inferInstance
  fun u v => decidable_of_iff ((u,v) ∈ t) (by simp [ht, table])

/-- The executable solver uses cover size C and timed decisions. -/
def vertex (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (lim : Fuel.Limited) (ok : Adaptive.Ready lim) (k : ℕ) :
    Iterative.Result (gadget G k) Finset.univ k (Fintype.card (Node G k)) :=
  let t := table G k
  letI := lookup G k t rfl
  letI := edgeOrder G
  letI := EdgeCost.order (V := V) (E := G.edgeSet) k
  Adaptive.solve (Preprocess.wrap p) (Preprocess.covers hp) lim ok (Envelope.scale C) (gadget G k) k

def solve (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (lim : Fuel.Limited) (ok : Adaptive.Ready lim) (k : ℕ) :
    Option (Finset G.edgeSet × (V → Bool)) :=
  if k < Fintype.card G.edgeSet then
    (vertex G p hp lim ok k).found.map Edge.decode
  else some (Finset.univ, fun _ => false)

def charge (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) (lim : Fuel.Limited) (ok : Adaptive.Ready lim) (k I : ℕ) :
    EdgeCost.Answer (Edge.Valid (endpoint G) k) :=
  EdgeCost.lift I (endpoint G) k fun _ =>
    let t := table G k
    letI := lookup G k t rfl
    letI := edgeOrder G
    letI := EdgeCost.order (V := V) (E := G.edgeSet) k
    EdgeCost.ofResult (vertex G p hp lim ok k)
      (AdaptiveCost.solveWork p hp pt lim ok (gadget G k) k (EdgeCost.target I))

theorem charge_found (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) (lim : Fuel.Limited) (ok : Adaptive.Ready lim) (k I : ℕ) :
    (charge G p hp pt lim ok k I).found = solve G p hp lim ok k := by
  unfold charge EdgeCost.lift solve
  split <;> rfl

omit [Fintype V] [Fintype G.edgeSet] in
private theorem found_spec (k : ℕ) (r : EdgeCost.Answer (Edge.Valid (endpoint G) k)) :
    (r.found.isSome = true ↔ ∃ D : Finset G.edgeSet,
      D.card ≤ k ∧ (G.deleteEdges (removed G D)).IsBipartite) ∧
    (∀ s, r.found = some s → s.1.card ≤ k ∧ (G.deleteEdges (removed G s.1)).IsBipartite) := by
  have hs (s) (he : r.found = some s) := (bipartite G s.1 k).mp ⟨s.2, r.sound s he⟩
  refine ⟨?_,hs⟩
  constructor
  · intro h
    obtain ⟨s,he⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s.1, hs s he⟩
  · rintro ⟨D, h⟩
    obtain ⟨c,hc⟩ := (bipartite G D k).mpr h
    cases he : r.found with
    | none => exact (r.complete he ⟨(D,c),hc⟩).elim
    | some _ => rfl

/-- The same exponent works for the entire input family. The solution
is a set of labels from the original graph's unordered edge set. -/
def Guarantee (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) (lim : Fuel.Limited) (ok : Adaptive.Ready lim) (f : ℕ → ℝ) : Prop :=
  ∃ d : ℕ, ∃ g : ℕ → ℝ, (∀ k, 0 ≤ g k) ∧ Tendsto (fun k => g k / k) atTop (nhds 0) ∧
    (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
    ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [Fintype G.edgeSet] (k I : ℕ),
      Fintype.card V ≤ I → Fintype.card G.edgeSet ≤ I → k < 2^I →
      let a := solve G p hp lim ok k
      (a.isSome = true ↔ ∃ D : Finset G.edgeSet,
        D.card ≤ k ∧ (G.deleteEdges (removed G D)).IsBipartite) ∧
      (∀ s, a = some s → s.1.card ≤ k ∧ (G.deleteEdges (removed G s.1)).IsBipartite) ∧
      ((charge G p hp pt lim ok k I).work : ℝ) ≤ (I+2 : ℝ)^d * (2 : ℝ)^g k

theorem reduction (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) {a : ℕ} (ht : Preprocess.Polynomial pt a)
    (dec : SatSearch.SAT) (ticks : RegionSearch.Cost) {f : ℕ → ℝ} {e : ℕ}
    (hs : Premises.Solver dec ticks f e) (lim : Fuel.Limited) (hfuel : Fuel.Spec lim dec ticks)
    (hsub : Rates.Sublinear f) :
    Guarantee p hp pt lim ⟨dec,ticks,f,e,hfuel,hs⟩ f := by
  obtain ⟨d,g,hn,hr,hq,hv⟩ := Qualitative.oct p hp pt ht dec ticks hs lim hfuel hsub
  refine ⟨200+9*d, g, hn, hr, hq, ?_⟩
  intro V _ _ G _ k I hV hE hk
  let ok : Adaptive.Ready lim := ⟨dec,ticks,f,e,hfuel,hs⟩
  have spec := found_spec G k (charge G p hp pt lim ok k I)
  rw [charge_found] at spec
  refine ⟨spec.1, spec.2, EdgeCost.lift_bound hV hE hk (hn k) ?_⟩
  intro h
  let _ := lookup G k (table G k) rfl
  let _ := edgeOrder G
  let _ := EdgeCost.order (V := V) (E := G.edgeSet) k
  have hh : Fintype.card (Node G k) ≤ EdgeCost.target I :=
    (EdgeCost.graph_size hV hE h).1.trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact (hv (Node G k) (gadget G k) k (EdgeCost.target I) hh (Nat.one_le_pow _ _ (by omega))).2.2

/-- Timed implementations of both external algorithms. The quantitative
SAT premise alone suffices via Qualitative.sublinear_of_bigO. -/
theorem edgeBipartization (cover : TimedCover.Machine) (sat : TimedSAT.Machine)
    {p : Preprocess.Procedure} {pt : Preprocess.Cost} {C a : ℕ}
    (hc : TimedCover.Runs cover p pt) (hp : Preprocess.Spec p C) (ht : Preprocess.Polynomial pt a)
    {dec : SatSearch.SAT} {ticks : RegionSearch.Cost} {f : ℕ → ℝ} {e : ℕ}
    (hm : TimedSAT.Runs sat dec ticks) (hs : Premises.Solver dec ticks f e)
    (hr : Tendsto (fun n => f n / n) atTop (nhds 0) ∨ f =O[atTop] Rates.satRate) :
    Guarantee (TimedCover.procedure cover a) (TimedCover.spec hc hp ht) (TimedCover.cost cover a)
      (TimedSAT.limited sat) ⟨dec,ticks,f,e,TimedSAT.spec hm,hs⟩ f :=
  reduction _ _ _ (TimedCover.polynomial cover a) dec ticks hs _ (TimedSAT.spec hm)
    (hr.elim Premises.of_limit Qualitative.sublinear_of_bigO)

end OCT.EdgeTheorem
