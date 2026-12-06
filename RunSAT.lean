import OCT.CNF
import OCT.Iterative
import Lean.Data.Json

/-! An executable, exponential SAT solver for experiments with the OCT
reduction. Branch on the literals of a clause, preferring unit clauses.
Satisfying the chosen clause strictly decreases the number of clauses. -/

namespace OCT.RunSAT

open Counter (Sat)

variable {α : Type} [DecidableEq α]

private def shrink (F : Counter.CNF α) (l : α × Bool) : Counter.CNF α :=
  (F.filter fun c => decide (l ∉ c)).map fun c => c.filter fun x => decide (x.1 ≠ l.1)

private def pick (c : List (α × Bool)) (rest : Counter.CNF α) : List (α × Bool) :=
  ((c :: rest).find? fun d => d.length ≤ 1).getD c

private def search : Nat → Counter.CNF α → Option (α → Bool)
  | _, [] => some (fun _ => false)
  | 0, _ :: _ => none
  | fuel+1, c :: rest =>
    (pick c rest).reverse.findSome? fun l =>
      (search fuel (shrink (c :: rest) l)).map fun a => Function.update a l.1 l.2

def solve (F : Counter.CNF α) : Option (α → Bool) := search F.length F

private theorem shrink_iff (F : Counter.CNF α) (l : α × Bool) (a : α → Bool) :
    Sat (shrink F l) a ↔ Sat F (Function.update a l.1 l.2) := by
  constructor
  · intro h c hc
    by_cases hit : l ∈ c
    · exact ⟨l, hit, by simp⟩
    obtain ⟨x,hx,eq⟩ := h _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hit]⟩, rfl⟩)
    obtain ⟨hx,ne⟩ := List.mem_filter.mp hx
    exact ⟨x,hx,by simpa [of_decide_eq_true ne] using eq⟩
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hd,miss⟩ := List.mem_filter.mp hd
    obtain ⟨x,hx,eq⟩ := h d hd
    have ne : x.1 ≠ l.1 := by
      intro same
      have same' : x.2 = l.2 := by simpa [same] using eq.symm
      exact of_decide_eq_true miss (Prod.ext same same' ▸ hx)
    exact ⟨x,List.mem_filter.mpr ⟨hx,by simp [ne]⟩,by simpa [ne] using eq⟩

private theorem search_spec (fuel : Nat) (F : Counter.CNF α) (enough : F.length ≤ fuel) :
    (∀ a, search fuel F = some a → Sat F a) ∧
    (search fuel F = none → ¬ ∃ a, Sat F a) := by
  induction fuel generalizing F with
  | zero =>
    have : F = [] := by simpa using enough
    simp [this, search, Sat]
  | succ fuel ih =>
    cases F with
    | nil => simp [search, Sat]
    | cons c rest =>
      have hp : pick c rest ∈ c :: rest := by
        unfold pick
        cases eq : (c :: rest).find? (fun d => d.length ≤ 1)
        · exact List.mem_cons_self
        · exact List.mem_of_find?_eq_some eq
      have small (l : α × Bool) (hl : l ∈ pick c rest) :
          (shrink (c :: rest) l).length ≤ fuel := by
        have lt : (shrink (c :: rest) l).length < (c :: rest).length := by
          rw [shrink, List.length_map, List.length_filter_lt_length_iff_exists]
          exact ⟨pick c rest, hp, by simp [hl]⟩
        omega
      rw [search]
      constructor
      · intro a e
        obtain ⟨l,hl,e⟩ := List.exists_of_findSome?_eq_some e
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp e
        exact (shrink_iff _ _ _).mp ((ih _ (small l (List.mem_reverse.mp hl))).1 _ hb)
      · rintro e ⟨a,ha⟩
        obtain ⟨l,hl,eq⟩ := ha _ hp
        have hn := List.findSome?_eq_none_iff.mp e l (List.mem_reverse.mpr hl)
        refine (ih _ (small l hl)).2 (Option.map_eq_none_iff.mp hn) ⟨a,?_⟩
        exact (shrink_iff _ _ _).mpr (by simpa [← eq] using ha)

theorem solve_spec (F : Counter.CNF α) :
    (∀ a, solve F = some a → Sat F a) ∧ (solve F = none → ¬ ∃ a, Sat F a) :=
  search_spec F.length F (Nat.le_refl _)

variable {W H : Type} [DecidableEq W] [DecidableEq H]
  (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]

def region (J : Finset H) (k : Nat) : Option (CNF.Solution W H) :=
  (solve (CNF.compression G J k)).map (CNF.recover G J)

theorem region_spec [Fintype W] [Fintype H] (hg : Network.Enumerates G)
    (J : Finset H) (k : Nat) :
    (∀ a, region G J k = some a → Iterative.Good G k a) ∧
    (region G J k = none → ¬ CNF.Restricted G J k) := by
  have hw (w : W) : w ∈ G.w := List.mem_toFinset.mp (by simp [hg.wtotal])
  have hh (v : H) : v ∈ G.h := List.mem_toFinset.mp (by simp [hg.htotal])
  obtain ⟨yes,no⟩ := solve_spec (CNF.compression G J k)
  constructor
  · intro a e
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp e
    exact CNF.recover_valid G J k hw hh b (yes _ hb)
  · intro e h
    exact no (Option.map_eq_none_iff.mp e) ((CNF.restricted_iff G J k hw hh).mp h)

def graph (n : Nat) (edges : List (Nat × Nat)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ edges

instance (n : Nat) (edges : List (Nat × Nat)) : DecidableRel (graph n edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)))

/-- First row `n k`, then undirected edges on 0-based vertices. -/
def parse (s : String) : Except String (Nat × Nat × List (Nat × Nat)) := do
  let lines := (s.splitOn "\n").map fun line => line.trimAscii.toString
  let rows ← (lines.filter (· != "")).mapM fun line => do
    let parts := ((line.replace "\t" " ").splitOn " ").filter (· != "")
    let [some u, some v] := parts.map String.toNat?
      | throw s!"expected two nonnegative integers, got '{line}'"
    pure (u,v)
  let (n,k) :: edges := rows | throw "missing n k header"
  for (u,v) in edges do
    if u ≥ n || v ≥ n || u == v then throw s!"invalid edge ({u},{v})"
  return (n,k,edges)

/-- Vertex order is 0 to n−1. A null entry marks a deletion. -/
def json {n : Nat} (a : Option (Iterative.Solution (Fin n))) : Lean.Json :=
  match a with
  | none => Lean.Json.mkObj [("yes", .bool false)]
  | some (d,c) =>
    let colors : List (Option Nat) := (List.finRange n).map fun v =>
      if v ∈ d then none else some (if c v then 1 else 0)
    Lean.Json.mkObj [("yes", .bool true), ("colors", Lean.toJson colors)]

end OCT.RunSAT
