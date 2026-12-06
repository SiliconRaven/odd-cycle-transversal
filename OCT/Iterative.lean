import OCT.Network
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Finset.Sort

/-! Iterative compression (§2). The algorithm processes the input list
from the end. It returns an actual solution or certifies infeasibility.
The call count measures invocations of the one-step compression oracle. -/
namespace OCT.Iterative

variable {V W H : Type}

abbrev Assignment (W H : Type) := (W → Bool) × (W → Bool) × (H → Bool) × (H → Bool)

/-- The witness predicate in Compression.solves. -/
def Good (G : Instance W H) (k : ℕ) (a : Assignment W H) : Prop :=
  let (d,c,x,t) := a
  cost G.w d + cost G.h x ≤ k ∧ proper G.inside d c ∧ proper G.outside x t ∧
    (∀ u v, G.cross u v → d u = false → x v = false → c u ≠ t v)

theorem solves_iff_good (G : Instance W H) (k : ℕ) : solves G k ↔ ∃ a, Good G k a := by
  constructor
  · rintro ⟨d,c,x,t,h⟩
    exact ⟨(d,c,x,t),h⟩
  · rintro ⟨⟨d,c,x,t⟩,h⟩
    exact ⟨d,c,x,t,h⟩

abbrev Oracle := (W H : Type) → [DecidableEq W] → [DecidableEq H] →
  [Fintype W] → [Fintype H] → (G : Instance W H) →
  [DecidableRel G.inside] → [DecidableRel G.cross] → [DecidableRel G.outside] →
  ℕ → Option (Assignment W H)

def Correct (o : Oracle) : Prop :=
  ∀ (W H : Type) [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside] (k : ℕ), Network.Enumerates G → Fintype.card W = k + 1 →
    (∀ a, o W H G k = some a → Good G k a) ∧ (o W H G k = none → ¬ solves G k)

abbrev Solution (V : Type) := Finset V × (V → Bool)

def Valid (G : SimpleGraph V) (S : Finset V) (k : ℕ) (a : Solution V) : Prop :=
  a.1 ⊆ S ∧ a.1.card ≤ k ∧
    ∀ u v, G.Adj u v → u ∈ S → v ∈ S → u ∉ a.1 → v ∉ a.1 → a.2 u ≠ a.2 v

variable {G : SimpleGraph V} {S : Finset V} {k : ℕ}

theorem Valid.restrict [DecidableEq V] {T : Finset V} (sub : T ⊆ S) {a : Solution V}
    (h : Valid G S k a) : Valid G T k (a.1 ∩ T, a.2) := by
  refine ⟨Finset.inter_subset_right, (Finset.card_le_card Finset.inter_subset_left).trans
    h.2.1, ?_⟩
  exact fun u v e hu hv du dv => h.2.2 u v e (sub hu) (sub hv)
    (fun d => du (Finset.mem_inter.mpr ⟨d,hu⟩)) (fun d => dv (Finset.mem_inter.mpr ⟨d,hv⟩))

/-- The deletion predicate is exactly bipartiteness of the induced graph on
the remaining vertices, including when there are no remaining vertices. -/
theorem valid_iff_bipartite (D : Finset V) :
    (∃ c, Valid G S k (D,c)) ↔ D ⊆ S ∧ D.card ≤ k ∧
      (G.induce {u | u ∈ S ∧ u ∉ D}).IsBipartite := by
  classical
  let T := {u | u ∈ S ∧ u ∉ D}
  constructor
  · rintro ⟨c,sub,hb,hc⟩
    let t : (G.induce T).Coloring Bool :=
      SimpleGraph.Coloring.mk (fun u => c u)
        (fun {u v} e => hc u v e u.property.1 v.property.1 u.property.2 v.property.2)
    exact ⟨sub,hb,⟨(G.induce T).recolorOfEquiv finTwoEquiv.symm t⟩⟩
  · rintro ⟨sub,hb,⟨t⟩⟩
    let b := (G.induce T).recolorOfEquiv finTwoEquiv t
    refine ⟨fun u => if h : u ∈ T then b ⟨u,h⟩ else false, sub,hb,?_⟩
    intro u v e hu hv du dv
    have uT : u ∈ T := ⟨hu,du⟩
    have vT : v ∈ T := ⟨hv,dv⟩
    simpa [uT,vT] using b.valid (v := ⟨u,uT⟩) (w := ⟨v,vT⟩) e

variable [LinearOrder V]

/-- The prefix S is split into the enlarged transversal A and the
previously colored vertices. Sorting provides executable enumerations. -/
def split (G : SimpleGraph V) (S A : Finset V) (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → u ∈ S \ A → v ∈ S \ A → c u ≠ c v) :
    Instance ↥A ↥(S \ A) where
  w := Finset.univ.sort (· ≤ ·)
  h := Finset.univ.sort (· ≤ ·)
  inside u v := G.Adj u v
  outside u v := G.Adj u v
  cross u v := G.Adj u v
  base u := c u
  bipartite u v e := hc u v e u.property v.property

theorem enumerates_split (G : SimpleGraph V) (S A : Finset V) (c : V → Bool) (hc) :
    Network.Enumerates (split G S A c hc) :=
  ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, Finset.sort_toFinset _ _,
    Finset.sort_toFinset _ _⟩

/-- Extend two functions on the partition to the full vertex type. -/
def join (S A : Finset V) (c : ↥A → Bool) (t : ↥(S \ A) → Bool) (v : V) : Bool :=
  if h : v ∈ A then c ⟨v,h⟩ else if h : v ∈ S \ A then t ⟨v,h⟩ else false

@[simp] theorem join_left (S A : Finset V) (c : ↥A → Bool) (t : ↥(S \ A) → Bool) (v : ↥A) :
    join S A c t v = c v := by simp [join,v.property]

@[simp] theorem join_right (S A : Finset V) (c : ↥A → Bool) (t : ↥(S \ A) → Bool)
    (v : ↥(S \ A)) : join S A c t v = t v := by
  simp [join, v.property, (Finset.mem_sdiff.mp v.property).2]

/-- Materialize the coloring once so queries in the next compression
do not recursively evaluate earlier prefixes. -/
def assemble (S A : Finset V) (a : Assignment ↥A ↥(S \ A)) : Solution V :=
  let (d,c,x,t) := a
  let blue := S.filter (fun v => join S A c t v = true)
  (S.filter (fun v => join S A d x v = true), fun v => decide (v ∈ blue))

private theorem cost_part (A : Finset V) (d : V → Bool) :
    cost ((Finset.univ : Finset ↥A).sort (· ≤ ·)) (fun v => d v) =
      (A.filter (fun v => d v = true)).card := by
  rw [Network.cost_filter _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Finset.univ_eq_attach, Finset.filter_attach (fun v => d v = true)]
  simp

private theorem cost_split (G : SimpleGraph V) (S A : Finset V) (sub : A ⊆ S)
    (c : V → Bool) (hc) (d : V → Bool) :
    cost (split G S A c hc).w (fun v => d v) +
      cost (split G S A c hc).h (fun v => d v) =
      (S.filter (fun v => d v = true)).card := by
  simp only [split, cost_part]
  have dis : Disjoint (A.filter (fun v => d v = true))
      ((S \ A).filter (fun v => d v = true)) :=
    Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint dis, ← Finset.filter_union, Finset.union_sdiff_of_subset sub]

theorem Valid.solves_split (A : Finset V) (sub : A ⊆ S) (c : V → Bool) (hc)
    {a : Solution V} (ha : Valid G S k a) : solves (split G S A c hc) k := by
  let d := fun u => decide (u ∈ a.1)
  have eq : S.filter (fun v => d v = true) = a.1 := by
    ext v
    simp only [Finset.mem_filter, d, decide_eq_true_eq]
    exact ⟨And.right,fun hv => ⟨ha.1 hv,hv⟩⟩
  have good u v (e : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S)
      (du : d u = false) (dv : d v = false) : a.2 u ≠ a.2 v :=
    ha.2.2 u v e hu hv (by simpa [d] using du) (by simpa [d] using dv)
  refine ⟨fun u => d u, fun u => a.2 u, fun v => d v, fun v => a.2 v, ?_,?_,?_,?_⟩
  · rw [cost_split G S A sub, eq]
    exact ha.2.1
  · exact fun u v e => good u v e (sub u.property) (sub v.property)
  · exact fun u v e => good u v e (Finset.mem_sdiff.mp u.property).1
      (Finset.mem_sdiff.mp v.property).1
  · exact fun u v e => good u v e (sub u.property) (Finset.mem_sdiff.mp v.property).1

theorem Good.valid_assemble (A : Finset V) (sub : A ⊆ S) (base : V → Bool) (hc)
    {a : Assignment ↥A ↥(S \ A)} (ha : Good (split G S A base hc) k a) :
    Valid G S k (assemble S A a) := by
  obtain ⟨d,c,x,t⟩ := a
  obtain ⟨hb,hi,ho,he⟩ := ha
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · have h := cost_split G S A sub base hc (join S A d x)
    simp only [join_left,join_right] at h
    exact h.symm.le.trans hb
  · intro u v e hu hv du dv
    have liveu : join S A d x u = false := by simpa [assemble,hu] using du
    have livev : join S A d x v = false := by simpa [assemble,hv] using dv
    simp [assemble,hu,hv]
    by_cases eu : u ∈ A <;> by_cases ev : v ∈ A <;>
      simp [join, eu, ev, hu, hv] at liveu livev ⊢
    · exact hi _ _ e liveu livev
    · exact he _ _ e liveu livev
    · exact (he ⟨v,ev⟩ ⟨u,Finset.mem_sdiff.mpr ⟨hu,eu⟩⟩ e.symm livev liveu).symm
    · exact ho _ _ e liveu livev

theorem split_iff (A : Finset V) (sub : A ⊆ S) (c : V → Bool) (hc) :
    solves (split G S A c hc) k ↔ ∃ a, Valid G S k a := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (solves_iff_good _ _).mp h
    exact ⟨assemble S A a, ha.valid_assemble A sub c hc⟩
  · rintro ⟨a,ha⟩
    exact ha.solves_split A sub c hc

theorem Valid.enlarge {a : Solution V} (ha : Valid G S k a) (v : V) :
    Valid G (insert v S) (k + 1) (insert v a.1, a.2) := by
  refine ⟨Finset.insert_subset_insert v ha.1,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ha.2.1 1),?_⟩
  intro u w e hu hw du dw
  simp only [Finset.mem_insert, not_or] at du dw
  exact ha.2.2 u w e ((Finset.mem_insert.mp hu).resolve_left du.1)
    ((Finset.mem_insert.mp hw).resolve_left dw.1) du.2 dw.2

structure Result (G : SimpleGraph V) (S : Finset V) (k n : ℕ) where
  found : Option (Solution V)
  sound : ∀ a, found = some a → Valid G S k a
  complete : found = none → ¬ ∃ a, Valid G S k a
  calls : ℕ
  bound : calls ≤ n

namespace Result

def yes (a : Solution V) (ha : Valid G S k a) (calls n : ℕ) (hb : calls ≤ n) :
    Result G S k n :=
  ⟨some a,fun _ eq => Option.some.inj eq ▸ ha,by simp,calls,hb⟩

def no (ha : ¬ ∃ a, Valid G S k a) (calls n : ℕ) (hb : calls ≤ n) : Result G S k n :=
  ⟨none,by simp,fun _ => ha,calls,hb⟩

omit [LinearOrder V] in
theorem isSome_iff {n : ℕ} (r : Result G S k n) :
    r.found.isSome = true ↔ ∃ a, Valid G S k a := by
  cases h : r.found with
  | none => simpa using r.complete h
  | some a => simpa using (show ∃ a, Valid G S k a from ⟨a,r.sound a h⟩)

end Result

/-- Either the enlarged solution still fits or its size is exactly k+1. -/
def advance (o : Oracle) (ok : Correct o) (G : SimpleGraph V) [dec : DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (a : Solution V) (ha : Valid G S k a) (v : V) :
    Result G (insert v S) k 1 := by
  let T := insert v S
  let A := insert v a.1
  have enlarged : Valid G T (k+1) (A,a.2) := ha.enlarge v
  if h : A.card ≤ k then
    exact .yes (A,a.2) ⟨enlarged.1,h,enlarged.2.2⟩ 0 1 (by decide)
  else
    have hc : ∀ u w, G.Adj u w → u ∈ T \ A → w ∈ T \ A → a.2 u ≠ a.2 w := by
      intro u w e hu hw
      exact enlarged.2.2 u w e (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hw).1
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hw).2
    let I := split G T A a.2 hc
    letI : DecidableRel I.inside := fun u w => dec u w
    letI : DecidableRel I.cross := fun u w => dec u w
    letI : DecidableRel I.outside := fun u w => dec u w
    have size : Fintype.card ↥A = k + 1 := by
      rw [Fintype.card_coe]
      have h' : A.card ≤ k + 1 := enlarged.2.1
      omega
    have spec := ok _ _ I k (enumerates_split _ _ _ _ _) size
    exact match eq : o _ _ I k with
      | some b => .yes (assemble T A b)
          ((spec.1 b eq).valid_assemble A enlarged.1 a.2 hc) 1 1 (by decide)
      | none => .no (fun yes => spec.2 eq ((split_iff A enlarged.1 a.2 hc).mpr yes))
          1 1 (by decide)

/-- A failed prefix also rules out the enlarged graph by restriction. -/
def prefixes (o : Oracle) (ok : Correct o) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : (vs : List V) → Result G vs.toFinset k vs.length
  | [] => .yes (∅,fun _ => false) (by simp [Valid]) 0 0 (by decide)
  | v :: vs => by
    let r := prefixes o ok G k vs
    rw [List.toFinset_cons, List.length_cons]
    exact match e : r.found with
      | none => .no (by
          rintro ⟨a,ha⟩
          exact r.complete e ⟨_,ha.restrict (Finset.subset_insert _ _)⟩)
          r.calls (vs.length + 1) (Nat.le_succ_of_le r.bound)
      | some a =>
        let next := advance o ok G k vs.toFinset a (r.sound a e) v
        ⟨next.found,next.sound,next.complete,r.calls + next.calls,
          Nat.add_le_add r.bound next.bound⟩

/-- Search and decision for a finite, ordered presentation of a simple graph.
When k is zero, a successful answer must itself color the full graph. -/
def solve [Fintype V] (o : Oracle) (ok : Correct o) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Result G Finset.univ k (Fintype.card V) := by
  if h : Fintype.card V ≤ k then
    exact .yes (Finset.univ,fun _ => false) (by simp [Valid,h]) 0 _ (Nat.zero_le _)
  else
    let r := prefixes o ok G k ((Finset.univ : Finset V).sort (· ≤ ·))
    simpa only [Finset.sort_toFinset, Finset.length_sort, Finset.card_univ] using r

theorem solve_iff [Fintype V] (o : Oracle) (ok : Correct o)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (solve o ok G k).found.isSome = true ↔ ∃ D : Finset V, D.card ≤ k ∧
      (G.induce {u | u ∉ D}).IsBipartite := by
  rw [Result.isSome_iff]
  simp only [Prod.exists,valid_iff_bipartite,Finset.subset_univ,true_and]
  refine exists_congr fun D => ?_
  have eq : {u | u ∈ (Finset.univ : Finset V) ∧ u ∉ D} = {u | u ∉ D} := by ext; simp
  rw [eq]

end OCT.Iterative
