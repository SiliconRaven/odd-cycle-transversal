import OCT.Essential
import OCT.FoldMatrix
import OCT.PrivateMatrix
import Mathlib.Logic.Equiv.Fin.Basic

/-! Integer matrices of the deterministic cut-cover algorithm. The
additional rows kill the coordinate blocks of inactive ports. -/
namespace OCT.FoldRows

variable {U P : Type} [DecidableEq U] [DecidableEq P] {N : ℕ}

def augment (t : ℕ) (u : U ↪ Fin N) (z : U ⊕ P ↪ Fin N)
    (E : U → U ⊕ P → Prop) [DecidableRel E] (S : Finset P) :
    Matrix ((U × Fin (Fold.height N t)) ⊕ (P × Fin t)) ((U ⊕ P) × Fin t) ℤ :=
  Sum.elim (Fold.matrix t u z E)
    fun p => if p.1 ∈ S then 0 else Pi.single (.inr p.1, p.2) 1

end OCT.FoldRows

namespace OCT.Cubic
open Essential

def grid (n : ℕ) := n+n+n
def error (n : ℕ) := (n+n)*(2*grid n)
def scale (n : ℕ) := 16*(n+1)*(error n+1)

def cols (n : ℕ) : U n ⊕ Fin n ↪ Fin (grid n) :=
  ((finSumFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv).toEmbedding

def row (n : ℕ) : U n ↪ Fin (grid n) := Function.Embedding.inl.trans (cols n)

instance {n} (E : Closure.Table n) : DecidableRel (pattern E) := by
  intro i j
  rcases j with (l|r)|p <;> unfold pattern <;> infer_instance

def mat {n : ℕ} (E : Closure.Table n) (S : Finset (Fin n)) :=
  FoldRows.augment (scale n) (row n) (cols n) (pattern E) S

abbrev J (n : ℕ) := (U n ⊕ Fin n) × Fin (scale n)
def clone {n} (v : Fin n) (i : Fin (scale n)) : J n := (.inl (.inr v),i)
def orig {n} (v : Fin n) (i : Fin (scale n)) : J n := (.inl (.inl v),i)

noncomputable def shortlist : Shortlist := fun E S T =>
  Private.keepMatrix (mat E S) (mat (reverse E) T) clone orig

end OCT.Cubic
