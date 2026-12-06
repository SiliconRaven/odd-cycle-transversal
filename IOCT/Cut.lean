import IOCT.Basic

/-! Independent cuts with only two pinned vertices. -/
namespace IOCT.Pinned

variable {V : Type}

def Good (G : SimpleGraph V) (s t : V) (D : Finset V) : Prop :=
  G.IsIndepSet (↑D) ∧ ∃ (hs : s ∉ D) (ht : t ∉ D),
    ¬(G.induce {v | v ∉ D}).Reachable ⟨s,hs⟩ ⟨t,ht⟩

def Feasible (G : SimpleGraph V) (s t : V) (k : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ k ∧ Good G s t D

/-- A surviving edge stays on one side, and at most one endpoint is deleted. -/
def Agrees (a b : Option Bool) : Prop :=
  (a = none → b ≠ none) ∧ (a ≠ none → b ≠ none → a = b)

def Separated (G : SimpleGraph V) (s t : V) (c : V → Option Bool) : Prop :=
  c s = some true ∧ c t = some false ∧ ∀ u v, G.Adj u v → Agrees (c u) (c v)

def twist (b : Bool) (a : Option Bool) : Option Bool := a.map (fun d => b ^^ d)

@[simp] theorem twist_twist (b : Bool) (a : Option Bool) : twist b (twist b a) = a := by
  revert b a
  decide

@[simp] theorem twist_none_iff (b : Bool) (a : Option Bool) : twist b a = none ↔ a = none := by
  cases a <;> simp [twist]

theorem twist_iff {b d : Bool} (h : b ≠ d) (a a' : Option Bool) :
    Agrees (twist b a) (twist d a') ↔ a ≠ a' := by
  unfold Agrees
  revert b d a a'
  decide

variable [Fintype V]

theorem good_rare {G : SimpleGraph V} {s t : V} {c : V → Option Bool}
    (hc : Separated G s t c) : Good G s t (rare c) := by
  refine ⟨?_, by simp [rare,hc.1], by simp [rare,hc.2.1], ?_⟩
  · intro u hu v hv _ e
    exact (hc.2.2 _ _ e).1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  · have eqc : ∀ {u v : {x // x ∉ rare c}}, (G.induce {x | x ∉ rare c}).Walk u v →
        c u = c v := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons u v _ e _ ih =>
        have hu : c u ≠ none := by simpa [rare] using u.property
        have hv : c v ≠ none := by simpa [rare] using v.property
        exact ((hc.2.2 _ _ e).2 hu hv).trans ih
    rintro ⟨w⟩
    have : c s = c t := eqc w
    rw [hc.1, hc.2.1] at this
    cases this

theorem good_iff_separated (G : SimpleGraph V) (s t : V) (D : Finset V) :
    Good G s t D ↔ ∃ c, Separated G s t c ∧ rare c = D := by
  classical
  constructor
  · rintro ⟨ind,hs,ht,hst⟩
    let H := G.induce {x | x ∉ D}
    let c := fun v => if hv : v ∈ D then none else some (decide (H.Reachable ⟨s,hs⟩ ⟨v,hv⟩))
    have cr : rare c = D := by ext v; by_cases h : v ∈ D <;> simp [rare,c,h]
    refine ⟨c,⟨by simp [c,hs], by simp [c,ht,H,hst], ?_⟩,cr⟩
    intro u v e
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
    · exact (ind hu hv e.ne e).elim
    · simp [Agrees,c,hu,hv]
    · simp [Agrees,c,hu,hv]
    · have r : H.Reachable ⟨u,hu⟩ ⟨v,hv⟩ := SimpleGraph.Adj.reachable e
      have he : H.Reachable ⟨s,hs⟩ ⟨u,hu⟩ ↔ H.Reachable ⟨s,hs⟩ ⟨v,hv⟩ :=
        ⟨fun p => p.trans r,fun p => p.trans r.symm⟩
      simp [Agrees,c,hu,hv,he]
  · rintro ⟨c,hc,rfl⟩
    exact good_rare hc

theorem feasible_iff_separated (G : SimpleGraph V) (s t : V) (k : ℕ) :
    Feasible G s t k ↔ ∃ c, Separated G s t c ∧ (rare c).card ≤ k := by
  constructor
  · rintro ⟨D,hk,hD⟩
    obtain ⟨c,hc,rfl⟩ := (good_iff_separated _ _ _ _).mp hD
    exact ⟨c,hc,hk⟩
  · rintro ⟨c,hc,hk⟩
    exact ⟨_,hk,good_rare hc⟩

end IOCT.Pinned
