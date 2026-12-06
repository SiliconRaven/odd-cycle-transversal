import IOCT.ForwardGraph
import IOCT.Anchor
import IOCT.Cut

/-!
# From a bipartite terminal cut to independent OCT

Deleting the anchor protects an intact copy of the graph. Its
bipartition supplies a reference bit at every vertex. In the original
copy the source has the opposite bit, and the sink has the same bit.
No connectivity assumption is needed.
-/
namespace IOCT.Forward

open Site
open Pinned (twist)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n} {c : Site n → Option Bool}

private theorem diff (hc : Colored (graph G s t) c) {u v : Site n}
    (e : edge G s t u v) : c u ≠ c v := hc _ _ (Or.inl e)

private theorem live (hc : Colored (graph G s t) c) (hz : c z = none) (v : Site n)
    (e : edge G s t z v) : c v ≠ none := hz ▸ (diff hc e).symm

private theorem cost (hc : Colored (graph G s t) c) (hz : c z = none)
    (v : Fin n → Option Bool) (hv : ∀ u, c (old u) = none ↔ v u = none) :
    (rare c).card = (rare v).card + 1 := by
  have eqr : rare c = insert z ((rare v).image old) := by
    ext u
    cases u with
    | z => simp [rare,hz]
    | old u => simp [rare,hv]
    | bridge => simp [rare,live hc hz bridge trivial]
    | ref u => simp [rare,live hc hz (ref u) trivial]
    | pad a b => simp [rare,live hc hz (pad a b) trivial]
  rw [eqr, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (f := old) (fun _ _ h => old.inj h)]

private theorem agree_sink :
    ∀ b : Bool, ∀ x y : Option Bool, x ≠ none → y ≠ none →
      y ≠ x → y ≠ some b → twist b x = some false := by decide

private theorem disagree_source :
    ∀ b : Bool, ∀ x : Option Bool, x ≠ none → x ≠ some b → twist b x = some true := by decide

private theorem decode (hc : Colored (graph G s t) c) (k : ℕ)
    (hk : (rare c).card ≤ min k n + 1) : Pinned.Feasible G s t k := by
  have hz : c z = none :=
    anchor_of_triangles pad (fun _ _ _ _ h => (pad.inj h).1)
      (fun _ _ => diff hc trivial) (fun _ => diff hc ⟨rfl,by decide⟩) (by omega)
  let b u := (c (ref u)).getD false
  have hb u : c (ref u) = some (b u) := by
    cases e : c (ref u)
    · exact (live hc hz (ref u) trivial e).elim
    · simp [b,e]
  let v u := twist (b u) (c (old u))
  have hs : c (old s) ≠ c (ref s) := diff hc ⟨rfl,rfl⟩
  have ht : c bridge ≠ c (ref t) := diff hc rfl
  rw [hb] at hs ht
  have valid : Pinned.Separated G s t v := by
    refine ⟨disagree_source _ _ (live hc hz (old s) (Or.inl rfl)) hs,?_,?_⟩
    · exact agree_sink _ _ _ (live hc hz (old t) (Or.inr rfl)) (live hc hz bridge trivial)
        (diff hc rfl) ht
    · intro u w e
      have hd : c (ref u) ≠ c (ref w) := diff hc e
      have hbw : b u ≠ b w := by simpa [hb] using hd
      exact (Pinned.twist_iff hbw _ _).mpr (diff hc e)
  have cnt := cost hc hz v (fun _ => (Pinned.twist_none_iff _ _).symm)
  exact ⟨rare v, by omega, Pinned.good_rare valid⟩

private def paint (t : Fin n) (b : Fin n → Bool) (v : Fin n → Option Bool) :
    Site n → Option Bool
  | z => none
  | bridge => some (!(b t))
  | pad _ a => some a
  | old u => twist (b u) (v u)
  | ref u => some (b u)

private theorem painted (b : Fin n → Bool) (hb : ∀ u w, G.Adj u w → b u ≠ b w)
    {v : Fin n → Option Bool} (hv : Pinned.Separated G s t v) :
    Colored (graph G s t) (paint t b v) := by
  have ok u w (e : edge G s t u w) : paint t b v u ≠ paint t b v w := by
    cases u <;> cases w <;> simp only [edge] at e <;> simp only [paint]
    case z.bridge | z.pad | z.ref => simp
    case z.old => rcases e with rfl|rfl <;> simp [hv.1,hv.2.1,twist]
    case pad.pad => simpa using e.2
    case bridge.old => subst_vars; simp [hv.2.1,twist]
    case bridge.ref => subst_vars; simp
    case old.old u w =>
      apply (Pinned.twist_iff (hb u w e) _ _).mp
      simp only [Pinned.twist_twist]
      exact hv.2.2 u w e
    case old.ref => obtain ⟨rfl,rfl⟩ := e; simp [hv.1,twist]
    case ref.ref => simpa using hb _ _ e
  exact fun u w a => a.elim (ok u w) (fun e => (ok w u e).symm)

/-- Saturating the binary input budget at the number of vertices keeps
the output polynomial in the input length. -/
theorem graph_iff (G : SimpleGraph (Fin n)) (s t : Fin n) (k : ℕ) (hG : G.IsBipartite) :
    Feasible (graph G s t) (min k n + 1) ↔ Pinned.Feasible G s t k := by
  constructor
  · intro h
    obtain ⟨c,hc,hk⟩ := (feasible_iff_color _ _).mp h
    exact decode hc k hk
  · intro h
    obtain ⟨v,hv,hk⟩ := (Pinned.feasible_iff_separated _ _ _ _).mp h
    obtain ⟨cl⟩ := hG
    let b := fun u => finTwoEquiv (cl u)
    have hc := painted b (fun _ _ e => finTwoEquiv.injective.ne (cl.valid e)) hv
    have cnt := cost hc rfl v (fun _ => Pinned.twist_none_iff _ _)
    have size : (rare v).card ≤ n := by simpa using (rare v).card_le_univ
    exact ⟨rare (paint t b v),by omega,good_rare hc⟩


/-- An explicit ordinary OCT of size two. -/
def remove (s : Fin n) : Finset (Site n) := {z,old s}

theorem card_remove (s : Fin n) : (remove s).card = 2 := by simp [remove]

private def plain (t : Fin n) (b : Fin n → Bool) : Site n → Bool
  | z => false
  | bridge => !(b t)
  | pad _ d => d
  | old u | ref u => b u

theorem bipartite_remove (G : SimpleGraph (Fin n)) (s t : Fin n) (hG : G.IsBipartite) :
    ((graph G s t).induce {v | v ∉ remove s}).IsBipartite := by
  obtain ⟨cl⟩ := hG
  let b := fun u => finTwoEquiv (cl u)
  have ok u v (e : edge G s t u v) (hu : u ∉ remove s) : plain t b u ≠ plain t b v := by
    cases u <;> cases v <;> simp [edge,remove,plain] at *
    case old.old | ref.ref => exact finTwoEquiv.injective.ne (cl.valid e)
    all_goals grind
  refine ⟨SimpleGraph.Coloring.mk (fun u => finTwoEquiv.symm (plain t b u.val)) ?_⟩
  intro u v e
  apply finTwoEquiv.symm.injective.ne
  rcases e with e|e
  · exact ok _ _ e u.property
  · exact (ok _ _ e v.property).symm

end IOCT.Forward
