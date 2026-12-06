import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.DeriveFintype

/-! A second copy of the bipartite input supplies a consistent reference
coloring. The reduction itself need not compute any coloring or parity. -/
namespace IOCT.Forward

inductive Site (n : ℕ)
  | z
  | bridge
  | pad (a : Fin (n+2)) (b : Bool)
  | old (u : Fin n)
  | ref (u : Fin n)
  deriving DecidableEq, Fintype

variable {n : ℕ}

def edge (G : SimpleGraph (Fin n)) (s t : Fin n) : Site n → Site n → Prop
  | .z, .bridge | .z, .pad _ _ | .z, .ref _ => True
  | .z, .old u => u = s ∨ u = t
  | .pad a b, .pad d e => a = d ∧ b ≠ e
  | .old u, .old v | .ref u, .ref v => G.Adj u v
  | .old u, .ref v => u = s ∧ v = s
  | .bridge, .old u | .bridge, .ref u => u = t
  | _, _ => False

def graph (G : SimpleGraph (Fin n)) (s t : Fin n) : SimpleGraph (Site n) where
  Adj u v := edge G s t u v ∨ edge G s t v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro u; cases u <;> simp [edge]⟩

end IOCT.Forward
