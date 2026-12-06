import IOCT.Selector

/-!
# Two pinned terminals

The anchor slot now holds the source. It takes over the root wires of
the reference vertex `t false`, whose first copy is the sink. Every
former neighbor of the anchor has more copies than the cut budget.
Extra slots for other vertices are isolated.
-/
namespace IOCT.Pinned

open Selector Selector.Vtx

abbrev Point (r h : ℕ) := Fin (budget r h + 1) × Vtx r h

def source (r h : ℕ) : Point r h := (0,z)
def sink (r h : ℕ) : Point r h := (0,t false)

variable {r h : ℕ}

def enabled (C : Conflict r h) (p : Point r h) : Prop :=
  p.1.val = 0 ∨ Selector.edge C z p.2

/-- The edge between the two references remains in the reverse orientation. -/
def step (C : Conflict r h) (u v : Vtx r h) : Prop :=
  (u = z ∧ Selector.edge C (t false) v ∧ v ≠ t true) ∨
  (u ≠ z ∧ u ≠ t false ∧ Selector.edge C u v)

def graph (C : Conflict r h) : SimpleGraph (Point r h) where
  Adj p q := enabled C p ∧ enabled C q ∧ (step C p.2 q.2 ∨ step C q.2 p.2)
  symm := ⟨fun _ _ e => ⟨e.2.1,e.1,e.2.2.symm⟩⟩
  loopless := ⟨by rintro ⟨a,u⟩; cases u <;> simp [step,Selector.edge]⟩

end IOCT.Pinned
