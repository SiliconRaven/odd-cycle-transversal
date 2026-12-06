import RunSAT
import OCT.EdgeTheorem

/-! Direct SAT baseline for Edge Bipartization. One color bit per vertex,
one deletion bit marking each monochromatic edge, and the verified budget counter. -/

namespace OCT.RunEdges

open Counter (Sat)
open EdgeTheorem (endpoint removed)

variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def ordered (E : Type) [Fintype E] [LinearOrder E] : List E :=
  Finset.univ.sort (· ≤ ·)

private def edges : List G.edgeSet := @ordered G.edgeSet _ (EdgeTheorem.edgeOrder G)

private theorem edges_total : (edges G).toFinset = Finset.univ := by
  unfold edges ordered
  exact Finset.sort_toFinset _ _

private theorem count (d : G.edgeSet → Bool) :
    ((edges G).filter d).length = (Finset.univ.filter (fun e => d e = true)).card := by
  have nd : (edges G).Nodup := by
    unfold edges ordered
    exact Finset.sort_nodup _ _
  rw [← CNF.cost_filter, Network.cost_filter _ nd, edges_total]

private abbrev Var := Fin n ⊕ (G.edgeSet ⊕ Fin (20 * (edges G).length))

private def clauses (e : G.edgeSet) : Counter.CNF (Var G) :=
  let d := Sum.inr (Sum.inl e)
  let u := Sum.inl (endpoint G e false)
  let v := Sum.inl (endpoint G e true)
  [[(d,true),(u,true),(v,true)],[(d,true),(u,false),(v,false)],
   [(d,false),(u,true),(v,false)],[(d,false),(u,false),(v,true)]]

private def formula (k : Nat) : Counter.CNF (Var G) :=
  (edges G).flatMap (clauses G) ++ Counter.rename Sum.inr (Counter.formula (edges G) k)

private def decode (a : Var G → Bool) : Finset G.edgeSet × (Fin n → Bool) :=
  (Finset.univ.filter (fun e => a (.inr (.inl e)) = true), a ∘ Sum.inl)

def run (k : Nat) : Option (Finset G.edgeSet × (Fin n → Bool)) :=
  (RunSAT.solve (formula G k)).map (decode G)

private theorem sat_clauses (a : Var G → Bool) (e : G.edgeSet) :
    Sat (clauses G e) a ↔ (a (.inr (.inl e)) = false ↔
      a (.inl (endpoint G e false)) ≠ a (.inl (endpoint G e true))) := by
  simp only [Sat, clauses, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq, or_and_right, exists_or, exists_eq_left]
  cases a (.inr (.inl e)) <;> cases a (.inl (endpoint G e false)) <;>
    cases a (.inl (endpoint G e true)) <;> simp

private theorem sat_parts (k : Nat) (a : Var G → Bool) :
    Sat (formula G k) a ↔
    (∀ e, a (.inr (.inl e)) = false ↔
      a (.inl (endpoint G e false)) ≠ a (.inl (endpoint G e true))) ∧
      Sat (Counter.formula (edges G) k) (a ∘ Sum.inr) := by
  simp only [formula, Counter.sat_append, Counter.sat_rename]
  apply and_congr_left'
  constructor
  · intro hs e
    have member : e ∈ edges G := List.mem_toFinset.mp (by simp [edges_total])
    exact (sat_clauses G a e).mp (fun c hc => hs c (List.mem_flatMap.mpr ⟨e,member,hc⟩))
  · intro h c hc
    obtain ⟨e,_,hc⟩ := List.mem_flatMap.mp hc
    exact (sat_clauses G a e).mpr (h e) c hc

theorem run_sound (k : Nat) {s} (h : run G k = some s) :
    Edge.Valid (endpoint G) k s := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨proper,budget⟩ := (sat_parts G k a).mp ((RunSAT.solve_spec _).1 _ ha)
  let d := fun e => a (.inr (.inl e))
  have eq : a ∘ Sum.inr = Sum.elim d (fun i => a (.inr (.inr i))) := by
    funext x; cases x <;> rfl
  rw [eq] at budget
  have bound := (Counter.sat_formula (edges G) k d).mp ⟨_,budget⟩
  rw [count] at bound
  exact ⟨bound,fun e he => (proper e).mp (by simpa [decode] using he)⟩

private theorem encode (k : Nat) (D : Finset G.edgeSet) (c : Fin n → Bool)
    (h : Edge.Valid (endpoint G) k (D,c)) : ∃ a, Sat (formula G k) a := by
  let d := fun e => decide (c (endpoint G e false) = c (endpoint G e true))
  have bound : ((edges G).filter d).length ≤ k := by
    rw [count]
    refine (Finset.card_le_card ?_).trans h.1
    intro e he
    by_contra ne
    exact h.2 e ne (of_decide_eq_true (Finset.mem_filter.mp he).2)
  obtain ⟨b,hb⟩ := (Counter.sat_formula (edges G) k d).mpr bound
  refine ⟨Sum.elim c (Sum.elim d b), (sat_parts G k _).mpr ⟨?_,hb⟩⟩
  simp [d]

theorem run_iff (k : Nat) :
    (run G k).isSome = true ↔ ∃ D : Finset G.edgeSet,
      D.card ≤ k ∧ (G.deleteEdges (removed G D)).IsBipartite := by
  simp only [← EdgeTheorem.bipartite]
  cases h : run G k with
  | some s => exact ⟨fun _ => ⟨s.1,s.2,run_sound G k h⟩,fun _ => rfl⟩
  | none =>
    have no := (RunSAT.solve_spec (formula G k)).2 (Option.map_eq_none_iff.mp h)
    exact ⟨by simp,fun ⟨D,c,valid⟩ => (no (encode G k D c valid)).elim⟩

private def json (a : Option (Finset G.edgeSet × (Fin n → Bool))) : Lean.Json :=
  match a with
  | none => Lean.Json.mkObj [("yes", .bool false)]
  | some (d,c) =>
    let pairs := ((edges G).filter (· ∈ d)).map fun e =>
      [(endpoint G e false).val, (endpoint G e true).val]
    Lean.Json.mkObj [("yes", .bool true), ("deleted", Lean.toJson pairs),
      ("colors", Lean.toJson (List.ofFn fun v => (c v).toNat))]

end OCT.RunEdges

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "expected one or more graph files")
  for file in files do
    let text ← IO.FS.readFile file
    let (n,k,edges) ← IO.ofExcept (OCT.RunSAT.parse text)
    let start ← IO.monoNanosNow
    let G := OCT.RunSAT.graph n edges
    let answer := OCT.RunEdges.json G (OCT.RunEdges.run G k)
    let elapsed := (← IO.monoNanosNow) - start
    let fields := Lean.Json.mkObj [
      ("file", Lean.toJson ((System.FilePath.mk file).fileName.getD file)),
      ("elapsed_ns", Lean.toJson elapsed)]
    IO.println (answer.mergeObj fields).compress
