import OCT.Closure
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Enumeration and materialization of the graph used for all choices
of active terminals. The table uses original vertices including all ports. -/

namespace OCT.Weights

open Network

variable {W H U P : Type} {m n : ℕ}

def onList [Fintype U] [DecidableEq U] (l : List U) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) : Fin (Fintype.card U) ≃ U :=
  let e := nd.getEquivOfForallMemList l (by intro x; simp [← List.mem_toFinset, all])
  (finCongr (by simpa using Fintype.card_congr e.symm)).trans e

def onOrdered (U : Type) [Fintype U] [LinearOrder U] : Fin (Fintype.card U) ≃ U :=
  onList (Finset.univ.sort (· ≤ ·)) (by simp) (by simp)

def sumEnum (a : Fin n ≃ U) (b : Fin m ≃ P) : Fin (n + m) ≃ U ⊕ P :=
  finSumFinEquiv.symm.trans (a.sumCongr b)

def portEnum (w : Fin m ≃ W) : Fin (m * 2) ≃ Port W :=
  finProdFinEquiv.symm.trans (w.prodCongr finTwoEquiv)

abbrev Table (n m : ℕ) (α : Type) := Vector (Vector α m) n

def tabulate {α : Type} (a : Fin n ≃ U) (b : Fin m ≃ P) (f : U → P → α) : Table n m α :=
  Vector.ofFn fun i => Vector.ofFn fun j => f (a i) (b j)

def lookup {α : Type} (a : Fin n ≃ U) (b : Fin m ≃ P) (t : Table n m α) (i : U) (j : P) : α :=
  (t.get (a.symm i)).get (b.symm j)

@[simp] theorem lookup_tabulate {α : Type} (a : Fin n ≃ U) (b : Fin m ≃ P) (f : U → P → α) :
    lookup a b (tabulate a b f) = f := by
  funext i j
  simp [lookup, tabulate, Vector.get]
  change f (a (a.symm i)) (b (b.symm j)) = f i j
  simp

variable [DecidableEq W] [DecidableEq H]

instance forwardDec (E : Vertex W H → Vertex W H → Prop) [DecidableRel E] :
    DecidableRel (Network.forward E) := by
  intro v u
  rcases u with (x | x) | p <;> unfold Network.forward <;> infer_instance

instance reverseDec (E : Vertex W H → Vertex W H → Prop) [DecidableRel E] :
    DecidableRel (Network.reverse E) := by
  intro v u
  cases u <;> unfold Network.reverse <;> infer_instance

instance originalDec (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] :
    DecidableRel (Network.original G) := by
  intro u v
  rcases u with u | (p | p) <;> rcases v with v | (q | q) <;>
    unfold Network.original <;> infer_instance

variable [Fintype W] [Fintype H]

abbrev dim (W H : Type) [Fintype W] [Fintype H] :=
  Fintype.card H + (Fintype.card W * 2 + Fintype.card W * 2)

def vertices (G : Instance W H) (hg : Enumerates G) : Fin (dim W H) ≃ Vertex W H :=
  let ports := portEnum (onList G.w hg.wnodup hg.wtotal)
  sumEnum (onList G.h hg.hnodup hg.htotal) (sumEnum ports ports)

def omitted (Z : Finset H) : Vertex W H → Bool
  | .inl i => decide (i ∉ Z)
  | .inr _ => false

omit [Fintype W] [Fintype H] [DecidableEq W] in
theorem omitted_spec (Z : Finset H) (i : Vertex W H) :
    omitted Z i = true ↔ i ∉ Set.range (Torso.embed Z) := by
  cases i with
  | inl i => simp [omitted, Set.mem_range, Torso.embed]
  | inr p => simp [omitted, Set.mem_range, Torso.embed]

def torsoTable (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross]
    (hg : Enumerates G) (Z : Finset H) : Closure.Table (dim W H) :=
  let ρ := vertices G hg
  Closure.table (fun i j => decide (original G (ρ i) (ρ j))) (omitted Z ∘ ρ)

/-- Materialize the table once and pass it to this decision procedure. -/
@[instance_reducible] def torsoDec (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross]
    (hg : Enumerates G) (Z : Finset H) (t : Closure.Table (dim W H)) (ht : t = torsoTable G hg Z) :
    DecidableRel (Torso.net (original G) Z) :=
  let ρ := vertices G hg
  fun u v => decidable_of_iff
    (Closure.read t (ρ.symm (Torso.embed Z u)) (ρ.symm (Torso.embed Z v)) = true)
    (by
      rw [ht, torsoTable]
      exact Closure.table_correct (Torso.embed Z) ρ _ _
        (fun _ _ => decide_eq_true_iff) (fun i => omitted_spec Z (ρ i)) u v)

end OCT.Weights
