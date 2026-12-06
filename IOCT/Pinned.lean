import IOCT.Cut
import IOCT.PinnedGraph
import IOCT.Graph

/-!
# From selector conflicts to a single independent cut in a bipartite graph

XOR with the reference bipartition translates edge agreement into
inequality of colors. On the source and sink the translated colors
agree. This identifies them again at the original reference vertex.
-/
namespace IOCT.Pinned

open Selector.Vtx
open Selector (budget Vtx Conflict)

variable {r h : ℕ} {C : Conflict r h}

private def side : Vtx r h → Bool
  | z => true
  | t b | pad _ b | signal _ _ b => b
  | middle _ _ b | flag _ _ b => !b

private theorem step_side {u v : Vtx r h} (e : step C u v) : side u ≠ side v := by
  cases u <;> cases v <;> simp [side,step,Selector.edge] at * <;> grind

private theorem edge_side {p q : Point r h} (e : (graph C).Adj p q) : side p.2 ≠ side q.2 :=
  e.2.2.elim step_side fun a => (step_side a).symm

theorem bipartite (C : Conflict r h) : (graph C).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun p => finTwoEquiv.symm (side p.2))
    (fun e => finTwoEquiv.symm.injective.ne (edge_side e))⟩

private theorem target {u v : Vtx r h} (e : Selector.edge C u v) : v ≠ z := by
  rintro rfl
  cases u <;> simp [Selector.edge] at e

-- There is a single copy index avoiding all deletions, simultaneously.
private theorem spare (c : Point r h → Option Bool) (hk : (rare c).card ≤ budget r h) :
    ∃ a : Fin (budget r h + 1), ∀ u, c (a,u) ≠ none := by
  by_contra! hn
  choose u hu using hn
  let f (a : Fin (budget r h + 1)) : ↥(rare c) :=
    ⟨(a, u a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu a⟩⟩
  have inj : Function.Injective f := fun _ _ e => congrArg (fun p => p.val.1) e
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  omega

private theorem decode {c : Point r h → Option Bool}
    (hc : Separated (graph C) (source r h) (sink r h) c) (hk : (rare c).card ≤ budget r h) :
    ∃ f, Selector.Consistent C f := by
  classical
  obtain ⟨a,ha⟩ := spare c hk
  let pin (u : Vtx r h) := Selector.edge C z u ∧ u ≠ t false
  let repr (u : Vtx r h) := (if pin u then a else 0, u)
  let b u := twist (side u) (c (repr u))
  let color u := if u = z then none else b u
  have rep u : enabled C (repr u) := by
    by_cases p : pin u
    · exact Or.inr p.1
    · simp [enabled,repr,p]
  have bs : b z = some false := by
    simp [b,repr,pin,Selector.edge,side,show c (0,z) = some true from hc.1,twist]
  have bt : b (t false) = some false := by
    simp [b,repr,pin,side,show c (0,t false) = some false from hc.2.1,twist]
  have live u (e : Selector.edge C z u) : b u ≠ none := by
    by_cases eq : u = t false
    · simp [eq,bt]
    · have p : pin u := ⟨e,eq⟩
      simpa [b,repr,p] using ha u
  have step_ne u v (e : step C u v) : b u ≠ b v := by
    apply (twist_iff (step_side e) _ _).mp
    simp only [b,twist_twist]
    exact hc.2.2 _ _ ⟨rep u,rep v,Or.inl e⟩
  have edge_ne u v (e : Selector.edge C u v) : color u ≠ color v := by
    simp only [color,ite_eq_right (target e)]
    by_cases ez : u = z
    · subst u
      simpa using (live v e).symm
    rw [ite_eq_right ez]
    by_cases et : u = t false
    · subst u
      by_cases et' : v = t true
      · subst v
        exact (step_ne (t true) (t false) (by simp [step,Selector.edge])).symm
      · rw [bt,← bs]
        exact step_ne z v (Or.inl ⟨rfl,e,et'⟩)
    · exact step_ne u v (Or.inr ⟨ez,et,e⟩)
  have valid : Colored (Selector.graph C) color :=
    fun u v e => e.elim (edge_ne u v) fun h => (edge_ne v u h).symm
  exact Selector.decode valid (by simp [color])

private theorem lift {c : Vtx r h → Option Bool}
    (hc : Colored (Selector.graph C) c) (hk : (rare c).card ≤ budget r h) :
    Feasible (graph C) (source r h) (sink r h) (budget r h) := by
  classical
  have hz := Selector.anchor hc hk
  have live u (e : Selector.edge C z u) : c u ≠ none := by
    rw [← hz]
    exact (hc _ _ (Or.inl e)).symm
  obtain ⟨bit,hbit⟩ : ∃ bit, c (t false) = some bit := by
    cases e : c (t false)
    · exact (live (t false) trivial e).elim
    · exact ⟨_, rfl⟩
  let b u := twist bit (if u = z then c (t false) else c u)
  have bs : b z = some false := by simp [b,hbit,twist]
  have bt : b (t false) = some false := by simp [b,hbit,twist]
  have step_ne u v (e : step C u v) : b u ≠ b v := by
    intro eq
    have hx := congrArg (twist bit) eq
    simp only [b,twist_twist] at hx
    rcases e with ⟨rfl,ed,_⟩ | ⟨hn,_,ed⟩
    · exact hc _ _ (Or.inl ed) (by simpa [target ed] using hx)
    · exact hc _ _ (Or.inl ed) (by simpa [hn,target ed] using hx)
  let val (p : Point r h) := if enabled C p then twist (side p.2) (b p.2) else some false
  have hv : Separated (graph C) (source r h) (sink r h) val := by
    refine ⟨by simp [val,source,enabled,side,bs,twist],by simp [val,sink,enabled,side,bt,twist],?_⟩
    intro p q e
    simp only [val,ite_eq_left e.1,ite_eq_left e.2.1]
    apply (twist_iff (edge_side e) _ _).mpr
    exact e.2.2.elim (step_ne _ _) (fun d => (step_ne _ _ d).symm)
  have sub : rare val ⊆ (rare c).image (fun u => (0,u)) := by
    rintro ⟨a,u⟩ hu
    have e : enabled C (a,u) ∧ b u = none := by
      by_cases en : enabled C (a,u)
      · exact ⟨en,by simpa [rare,val,en] using hu⟩
      · simp [rare,val,en] at hu
    have hn : u ≠ z := fun eq => by simp [eq,bs] at e
    have cn : c u = none := by simpa [b,hn] using e.2
    have az : a = 0 := Fin.ext (e.1.resolve_right (fun d => live u d cn))
    exact Finset.mem_image.mpr ⟨u,by simp [rare,cn],by rw [az]⟩
  exact ⟨rare val, (Finset.card_le_card sub).trans (Finset.card_image_le.trans hk), good_rare hv⟩

theorem feasible_graph (C : Conflict r h) :
    Feasible (graph C) (source r h) (sink r h) (budget r h) ↔ ∃ f, Selector.Consistent C f := by
  constructor
  · intro hcut
    obtain ⟨c,hc,hk⟩ := (feasible_iff_separated _ _ _ _).mp hcut
    exact decode hc hk
  · intro f
    obtain ⟨c,hc,hk⟩ := (feasible_iff_color _ _).mp ((Selector.feasible_graph C).mpr f)
    exact lift hc hk

end IOCT.Pinned
