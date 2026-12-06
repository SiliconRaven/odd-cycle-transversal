import IOCT.Tree
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! A selector for binary labels, linked by ordered conflicts between distinct selectors. -/
namespace IOCT.Selector

def budget (r h : ℕ) : ℕ := 1 + r * (h + 2)

abbrev Conflict (r h : ℕ) := Fin r → Tree.Label h → Fin r → Tree.Label h → Prop

variable {r h : ℕ}

def Consistent (C : Conflict r h) (f : Fin r → Tree.Label h) : Prop :=
  ∀ i j, i ≠ j → ¬C i (f i) j (f j)

inductive Vtx (r h : ℕ)
  | z
  | t (b : Bool)
  | pad (a : Fin (budget r h + 1)) (b : Bool)
  | signal (i : Fin r) (x : Tree.Node h) (b : Bool)
  | middle (i : Fin r) (x : Tree.Fork h) (b : Bool)
  | flag (i : Fin r) (x : Tree.Label h) (b : Bool)
  deriving DecidableEq, Fintype

/-- Generators of the undirected edges. No symmetry of the conflict table is required. -/
def edge (C : Conflict r h) : Vtx r h → Vtx r h → Prop
  | .z, .t _ => True
  | .z, .pad _ _ => True
  | .z, .signal _ _ _ => True
  | .t b, .t d => b ≠ d
  | .pad a b, .pad a' d => a = a' ∧ b ≠ d
  | .t b, .signal _ x d => b = false ∧ x = Tree.root h ∧ d = false
  | .signal i x b, .signal j y d => i = j ∧ x = y ∧ b ≠ d
  | .middle i x b, .middle j y d => i = j ∧ x = y ∧ b ≠ d
  | .middle i x b, .signal j y d =>
      i = j ∧ b = d ∧ (y = Tree.parent x ∨ y = Tree.child x b)
  | .flag i x b, .signal j y d => i = j ∧ b = d ∧ y = Tree.leaf x
  | .flag _ _ b, .t d => b = d
  | .flag i x b, .flag j y d => b = false ∧ d = true ∧ i ≠ j ∧ C i x j y
  | _, _ => False

def graph (C : Conflict r h) : SimpleGraph (Vtx r h) where
  Adj u v := edge C u v ∨ edge C v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro u; cases u <;> simp [edge]⟩

theorem card_vtx (r h : ℕ) : Fintype.card (Vtx r h) =
    3 + 2 * (budget r h + 1) + 2 * r * ((2 * 2^h - 1) + (2^h - 1) + 2^h) := by
  rw [← Fintype.card_congr (Vtx.proxyTypeEquiv r h)]
  simp [Tree.Node, Tree.Fork, Tree.Label]
  ring

end IOCT.Selector
