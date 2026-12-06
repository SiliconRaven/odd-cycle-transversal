import RunSAT
import IOCT.Basic

/-! Extend the OCT region encoding with independence clauses. The solver below
uses the whole graph as its region and the executable DPLL from RunSAT. -/

namespace IOCT.RunIndependent

open OCT
open Counter (Sat)

section Region
variable {T H : Type} (I : Instance T H) [DecidableRel I.inside]

def Independent (d : T → Bool) : Prop :=
  ∀ u v, I.inside u v → d u = false ∨ d v = false

private def clashes : Counter.CNF (CNF.BudgetVar I) :=
  ((I.w ×ˢ I.w).filter fun uv => decide (I.inside uv.1 uv.2)).map fun (u,v) =>
    [(.inl (u, none), false), (.inl (v, none), false)]

private theorem sat_clashes (allT : ∀ u, u ∈ I.w) (a : CNF.BudgetVar I → Bool) :
    Sat (clashes I) a ↔ Independent I (CNF.deleted (a ∘ Sum.inl)) := by
  simp only [Sat, clashes, List.forall_mem_map]
  simp [List.mem_product, allT, Independent, CNF.deleted, or_and_right, exists_or]

variable [DecidableEq H] [DecidableRel I.cross] [DecidableRel I.outside]

def formula (k : Nat) : Counter.CNF (CNF.BudgetVar I) :=
  CNF.budgeted I k ++ clashes I

theorem formula_width (k : Nat) : Counter.Width3 (formula I k) := by
  rw [formula, Counter.width_append]
  refine ⟨CNF.budgeted_width I k, ?_⟩
  intro l hl
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hl
  simp

variable (allT : ∀ u, u ∈ I.w) (allH : ∀ v, v ∈ I.h)
include allT allH

private theorem valid (k : Nat) (a : CNF.BudgetVar I → Bool) (h : Sat (formula I k) a) :
    let d := CNF.deleted (a ∘ Sum.inl)
    let c := CNF.color (a ∘ Sum.inl)
    cost I.w d ≤ k ∧ Independent I d ∧ proper I.inside d c ∧ CNF.Extends I d c := by
  rw [formula, Counter.sat_append, sat_clashes I allT] at h
  obtain ⟨sat, bound⟩ := CNF.budget_decode I k a h.1
  exact ⟨bound, h.2, CNF.decode I allT allH _ sat⟩

/-- Vertices outside the region stay in the graph. No extra SAT variables. -/
theorem formula_iff (k : Nat) :
    (∃ a, Sat (formula I k) a) ↔
    ∃ d c, cost I.w d ≤ k ∧ Independent I d ∧ proper I.inside d c ∧ CNF.Extends I d c := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,_,valid I allT allH k a ha⟩
  · rintro ⟨d,c,hb,ind,hc,he⟩
    obtain ⟨a,ha,rfl⟩ := (CNF.satisfiable_iff I allT allH d).mpr ⟨c,hc,he⟩
    rw [CNF.cost_filter, ← Counter.sat_formula] at hb
    obtain ⟨b,hb⟩ := hb
    refine ⟨Sum.elim a b, ?_⟩
    have eq : Sum.elim a b ∘ CNF.wire I = Sum.elim (CNF.deleted a) b := by
      funext i; cases i <;> rfl
    simp only [formula, CNF.budgeted, Counter.sat_append, Counter.sat_rename, eq,
      sat_clashes I allT]
    exact ⟨⟨ha,hb⟩,ind⟩

end Region

variable {n : Nat} (G : SimpleGraph (Fin n))

private abbrev full : Instance (Fin n) Empty where
  w := List.finRange n
  h := []
  inside := G.Adj
  outside _ _ := False
  cross _ _ := False
  base _ := false
  bipartite _ _ := False.elim

private def paint (d c : Fin n → Bool) (v : Fin n) : Option Bool :=
  if d v then none else some (c v)

private theorem paint_iff (d c : Fin n → Bool) :
    Colored G (paint d c) ↔ Independent (full G) d ∧ proper G.Adj d c := by
  simp only [Colored, Independent, proper, ← forall_and]
  apply forall_congr'; intro u
  apply forall_congr'; intro v
  cases hu : d u <;> cases hv : d v <;> simp [paint, hu, hv]

private theorem count (d c : Fin n → Bool) :
    cost (List.finRange n) d = (rare (paint d c)).card := by
  rw [Network.cost_filter _ (List.nodup_finRange n)]
  congr 1
  ext; simp [rare,paint]

variable [DecidableRel G.Adj]

def run (k : Nat) : Option (Fin n → Option Bool) :=
  (RunSAT.solve (formula (full G) k)).map fun a =>
    paint (CNF.deleted (a ∘ Sum.inl)) (CNF.color (a ∘ Sum.inl))

theorem run_sound (k : Nat) {c} (h : run G k = some c) :
    Colored G c ∧ (rare c).card ≤ k := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bound,ind,hc,_⟩ := valid (full G) List.mem_finRange (fun v => v.elim) k a
    ((RunSAT.solve_spec _).1 _ ha)
  exact ⟨(paint_iff G _ _).mpr ⟨ind,hc⟩, (count _ _).symm.trans_le bound⟩

theorem run_iff (k : Nat) : (run G k).isSome = true ↔ Feasible G k := by
  rw [feasible_iff_color]
  cases h : run G k with
  | some c => exact ⟨fun _ => ⟨c,run_sound G k h⟩,fun _ => rfl⟩
  | none =>
    have no := (RunSAT.solve_spec (formula (full G) k)).2 (Option.map_eq_none_iff.mp h)
    rw [formula_iff (full G) List.mem_finRange (fun v => v.elim)] at no
    refine ⟨by simp, ?_⟩
    rintro ⟨f,hf,hk⟩
    let d := fun v => (f v).isNone
    let c := fun v => (f v).getD false
    have eq : paint d c = f := by
      funext v
      cases e : f v <;> simp [paint,d,c,e]
    rw [← eq] at hf hk
    obtain ⟨ind,hc⟩ := (paint_iff G d c).mp hf
    exact (no ⟨d,c,(count d c).trans_le hk,ind,hc,Empty.elim,fun v => v.elim,
      fun _ v => v.elim⟩).elim

private def json (ans : Option (Fin n → Option Bool)) : Lean.Json :=
  match ans with
  | none => Lean.Json.mkObj [("yes", .bool false)]
  | some c => Lean.Json.mkObj [("yes", .bool true),
      ("colors", Lean.toJson (List.ofFn fun v => (c v).map Bool.toNat))]

end IOCT.RunIndependent

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "expected one or more graph files")
  for file in files do
    let text ← IO.FS.readFile file
    let (n,k,edges) ← IO.ofExcept (OCT.RunSAT.parse text)
    let start ← IO.monoNanosNow
    let G := OCT.RunSAT.graph n edges
    let answer := IOCT.RunIndependent.json (IOCT.RunIndependent.run G k)
    let elapsed := (← IO.monoNanosNow) - start
    let fields := Lean.Json.mkObj [
      ("file", Lean.toJson ((System.FilePath.mk file).fileName.getD file)),
      ("elapsed_ns", Lean.toJson elapsed)]
    IO.println (answer.mergeObj fields).compress
