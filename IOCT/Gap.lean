import IOCT.Basic
import RunSAT

/-! A strict gap for both odd cycle transversals and fixed-color separators.
When just two distinct vertices of a bipartite graph are pinned, the
unbudgeted independent separator question is elementary. -/

namespace IOCT.Gap

/-- With singleton terminals, deleting the first terminal's neighbor set
isolates it. Bipartiteness guarantees that the deletions are independent. -/
theorem pinned_singletons {V : Type} [Fintype V] (H : SimpleGraph V)
    (bip : H.IsBipartite) (s t : V) (st : s ≠ t) :
    (∃ (D : Finset V) (hs : s ∉ D) (ht : t ∉ D), H.IsIndepSet (↑D) ∧
      ¬ (H.induce {v | v ∉ D}).Reachable ⟨s,hs⟩ ⟨t,ht⟩) ↔ ¬ H.Adj s t := by
  classical
  constructor
  · rintro ⟨D,hs,ht,_,hn⟩ e
    exact hn (SimpleGraph.Adj.reachable e)
  · intro ne
    let D := Finset.univ.filter (H.Adj s)
    have hs : s ∉ D := by simp [D]
    have ht : t ∉ D := by simp [D,ne]
    refine ⟨D,hs,ht,?_,?_⟩
    · obtain ⟨c⟩ := bip
      intro u hu v hv _ e
      have := c.valid (Finset.mem_filter.mp hu).2
      have := c.valid (Finset.mem_filter.mp hv).2
      have := c.valid e
      omega
    · intro r
      obtain ⟨v,hv⟩ := r.nonempty_neighborSet_left (fun h => st (congrArg Subtype.val h))
      exact v.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)

/-- The nine-vertex instance in independent-runs/examples/gap-{2,3}.txt. -/
abbrev G := OCT.RunSAT.graph 9
  [(3,4), (0,3), (0,5), (3,5), (1,3), (1,6), (3,6),
   (0,4), (0,7), (4,7), (2,4), (2,8), (4,8)]

def W : Finset (Fin 9) := {0,1,2}
def P : Finset (Fin 9) := {3,7,8}
def Q : Finset (Fin 9) := {4,5,6}

def Ordinary (D : Finset (Fin 9)) := (G.induce {v | v ∉ D}).IsBipartite

private theorem hit {D} (bip : Ordinary D) (x y z : Fin 9)
    (e : G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :
    ∃ a ∈ D, a = x ∨ a = y ∨ a = z := by
  by_cases hx : x ∈ D
  · exact ⟨x,hx,Or.inl rfl⟩
  by_cases hy : y ∈ D
  · exact ⟨y,hy,Or.inr (Or.inl rfl)⟩
  by_cases hz : z ∈ D
  · exact ⟨z,hz,Or.inr (Or.inr rfl)⟩
  obtain ⟨c⟩ := bip
  have := c.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) e.1
  have := c.valid (v := ⟨x,hx⟩) (w := ⟨z,hz⟩) e.2.1
  have := c.valid (v := ⟨y,hy⟩) (w := ⟨z,hz⟩) e.2.2
  omega

/-- Four triangle constraints suffice to force the two adjacent centers. -/
theorem unique_small {D : Finset (Fin 9)} (h : Ordinary D) (size : D.card ≤ 2) :
    D = {3,4} := by
  obtain ⟨a,ha,ea⟩ := hit h 0 3 5 (by decide)
  obtain ⟨b,hb,eb⟩ := hit h 1 3 6 (by decide)
  obtain ⟨c,hc,ec⟩ := hit h 0 4 7 (by decide)
  obtain ⟨d,hd,ed⟩ := hit h 2 4 8 (by decide)
  have a3 : 3 ∈ D := by
    by_contra ne
    have : a ≠ 3 := fun eq => ne (eq ▸ ha)
    have : b ≠ 3 := fun eq => ne (eq ▸ hb)
    exact (Nat.not_lt.mpr size) (Finset.two_lt_card_iff.mpr
      ⟨a,b,d,ha,hb,hd,by omega⟩)
  have c4 : 4 ∈ D := by
    by_contra ne
    have : c ≠ 4 := fun eq => ne (eq ▸ hc)
    have : d ≠ 4 := fun eq => ne (eq ▸ hd)
    exact (Nat.not_lt.mpr size) (Finset.two_lt_card_iff.mpr
      ⟨c,d,b,hc,hd,hb,by omega⟩)
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, a3, c4]
  · exact size.trans_eq (by decide)

/-- Preserve W and require every surviving W vertex to have color 1. -/
def Fixed (D : Finset (Fin 9)) : Prop :=
  Disjoint W D ∧ ∃ c : Fin 9 → Fin 2, (∀ w ∈ W, c w = 1) ∧
    ∀ u v, G.Adj u v → u ∉ D → v ∉ D → c u ≠ c v

/-- Separate P and Q in G-W. Endpoints in P or Q may be deleted. -/
def Cut (D : Finset (Fin 9)) : Prop :=
  Disjoint W D ∧
    ∀ u v : {x // x ∉ W ∧ x ∉ D}, u.val ∈ P → v.val ∈ Q →
      ¬ (G.induce {x | x ∉ W ∧ x ∉ D}).Reachable u v

private def Cover (D : Finset (Fin 9)) : Prop :=
  ∀ u v, G.Adj u v → u ∉ W → v ∉ W → u ∉ D → v ∉ D → False

private theorem sides : ∀ u v, G.Adj u v → u ∉ W → v ∉ W →
    (u ∈ P ∧ v ∈ Q) ∨ (v ∈ P ∧ u ∈ Q) := by decide

private theorem separated : Disjoint P Q := by decide

theorem interior_bipartite : Ordinary W := by
  refine ⟨SimpleGraph.Coloring.mk (fun u => if u.val ∈ P then 1 else 0) ?_⟩
  intro u v e
  rcases sides u.val v.val e u.property v.property with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;>
    simp [hp,Finset.disjoint_left.mp separated.symm hq]

private theorem cut_iff (D : Finset (Fin 9)) : Cut D ↔ Disjoint W D ∧ Cover D := by
  constructor
  · rintro ⟨hw,hc⟩
    refine ⟨hw,?_⟩
    intro u v e uw vw ud vd
    have r : (G.induce {x | x ∉ W ∧ x ∉ D}).Reachable ⟨u,uw,ud⟩ ⟨v,vw,vd⟩ :=
      SimpleGraph.Adj.reachable e
    rcases sides u v e uw vw with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact hc _ _ hp hq r
    · exact hc _ _ hp hq r.symm
  · rintro ⟨hw,hc⟩
    refine ⟨hw,?_⟩
    intro u v hp hq r
    have ne : u ≠ v := fun e => Finset.disjoint_left.mp separated (e ▸ hp) hq
    obtain ⟨x,hx⟩ := r.nonempty_neighborSet_left ne
    exact hc u.val x.val hx u.property.1 x.property.1 u.property.2 x.property.2

theorem fixed_iff_cut (D : Finset (Fin 9)) : Fixed D ↔ Cut D := by
  rw [cut_iff]
  constructor
  · rintro ⟨hw,c,one,hc⟩
    have zero (u) (uw : u ∉ W) (ud : u ∉ D) : c u = 0 := by
      have every : ∀ v ∉ W, ∃ w ∈ W, G.Adj v w := by decide
      obtain ⟨w,ww,e⟩ := every u uw
      have h := hc u w e ud (Finset.disjoint_left.mp hw ww)
      rw [one w ww] at h
      omega
    exact ⟨hw,fun u v e uw vw ud vd => hc u v e ud vd ((zero u uw ud).trans (zero v vw vd).symm)⟩
  · rintro ⟨hw,hc⟩
    refine ⟨hw,fun u => if u ∈ W then 1 else 0,by simp,?_⟩
    have ind : ∀ u v, G.Adj u v → u ∈ W → v ∉ W := by decide
    intro u v e ud vd
    by_cases uw : u ∈ W
    · simp [uw, ind u v e uw]
    by_cases vw : v ∈ W
    · simp [uw,vw]
    exact (hc u v e uw vw ud vd).elim

theorem Cut.ordinary {D} (h : Cut D) : Ordinary D := by
  obtain ⟨_,c,_,hc⟩ := (fixed_iff_cut D).mpr h
  exact ⟨SimpleGraph.Coloring.mk (fun u => c u.val)
    (fun {u v} e => hc _ _ e u.property v.property)⟩

theorem centers_cut : Cut {3,4} := by
  rw [cut_iff]
  unfold Cover
  decide

theorem right_cut : Cut Q ∧ G.IsIndepSet (↑Q) := by
  constructor
  · rw [cut_iff]
    unfold Cover
    decide
  · have ind : ∀ u v, G.Adj u v → u ∈ Q → v ∉ Q := by decide
    exact fun u hu v hv _ e => ind u v e hu hv

theorem ordinary_minimum (k : Nat) :
    (∃ D, Ordinary D ∧ D.card ≤ k) ↔ 2 ≤ k := by
  refine ⟨?_,fun h => ⟨{3,4},centers_cut.ordinary,by simpa using h⟩⟩
  rintro ⟨D,hd,hk⟩
  by_contra h
  rw [unique_small hd (by omega)] at hk
  exact h (by simpa using hk)

theorem independent_minimum (k : Nat) : Feasible G k ↔ 3 ≤ k := by
  constructor
  · rintro ⟨D,size,ind,bip⟩
    by_contra h
    rw [unique_small bip (by omega)] at ind
    exact ind (by simp) (by simp) (by decide : (3 : Fin 9) ≠ 4) (by decide)
  · intro h
    exact ⟨Q,by simpa [Q] using h,right_cut.2,right_cut.1.ordinary⟩

theorem cut_minimum (k : Nat) :
    ((∃ D, Cut D ∧ D.card ≤ k) ↔ 2 ≤ k) ∧
    ((∃ D, Cut D ∧ G.IsIndepSet (↑D) ∧ D.card ≤ k) ↔ 3 ≤ k) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨D,h,hk⟩
    exact (ordinary_minimum k).mp ⟨D,h.ordinary,hk⟩
  · intro h
    exact ⟨{3,4},centers_cut,by simpa using h⟩
  · rintro ⟨D,h,ind,hk⟩
    exact (independent_minimum k).mp ⟨D,hk,ind,h.ordinary⟩
  · intro h
    exact ⟨Q,right_cut.1,right_cut.2,by simpa [Q] using h⟩

end IOCT.Gap
