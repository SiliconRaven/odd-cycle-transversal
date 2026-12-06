import RunSAT

/-! Small-graph baseline: iterative compression with one region containing
the entire interior. No cut-covering, path matrices or SAT time premise. -/

namespace OCT.RunGraph

private def oracle : Iterative.Oracle :=
  fun _ _ _ _ _ _ G _ _ _ k => RunSAT.region G Finset.univ k

private theorem correct : Iterative.Correct oracle := by
  intro W H _ _ _ _ G _ _ _ k hg _
  obtain ⟨yes,no⟩ := RunSAT.region_spec G hg Finset.univ k
  refine ⟨yes,?_⟩
  rintro e ⟨d,c,x,t,hb,hi,ho,hc⟩
  exact no e ⟨d,c,x,t,hb,hi,ho,hc,by simp⟩

def run (n k : Nat) (edges : List (Nat × Nat)) :=
  Iterative.solve oracle correct (RunSAT.graph n edges) k

theorem run_iff (n k : Nat) (edges : List (Nat × Nat)) :
    (run n k edges).found.isSome = true ↔ ∃ D : Finset (Fin n), D.card ≤ k ∧
      ((RunSAT.graph n edges).induce {v | v ∉ D}).IsBipartite :=
  Iterative.solve_iff oracle correct _ _

end OCT.RunGraph

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "expected one or more graph files")
  for file in files do
    let text ← IO.FS.readFile file
    let (n,k,edges) ← IO.ofExcept (OCT.RunSAT.parse text)
    let start ← IO.monoNanosNow
    let result := OCT.RunGraph.run n k edges
    let answer := OCT.RunSAT.json result.found
    let elapsed := (← IO.monoNanosNow) - start
    let fields := Lean.Json.mkObj [
      ("file", Lean.toJson ((System.FilePath.mk file).fileName.getD file)),
      ("calls", Lean.toJson result.calls),
      ("elapsed_ns", Lean.toJson elapsed)]
    IO.println (answer.mergeObj fields).compress
