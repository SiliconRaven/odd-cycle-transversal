import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-! A finite program with no unpriced function calls. Each register is
a stack of bits. Costs count physical transitions, including loop tests.
Pushing needs two transitions: move one cell left, then write. -/
namespace OCT.Stack

abbrev Bits := List Bool
abbrev Store (R : Type) := R → Bits

inductive Cmd (R : Type)
  | skip
  | push (i : R) (b : Bool)
  | pop (i : R)
  | seq (a b : Cmd R)
  | branch (i : R) (empty zero one : Cmd R)
  | loop (i : R) (body : Cmd R)

variable {R : Type} [DecidableEq R]

abbrev put (s : Store R) (i : R) (bs : Bits) := Function.update s i bs

def pick {α : Type} (v : Option Bool) (empty zero one : α) : α :=
  match v with
  | none => empty
  | some false => zero
  | some true => one

inductive Exec : Cmd R → Store R → Store R → ℕ → Prop
  | skip (s) : Exec .skip s s 0
  | push (s) (i) (b) : Exec (.push i b) s (put s i (b :: s i)) 2
  | pop (s) (i) : Exec (.pop i) s (put s i (s i).tail) 1
  | seq {a b s t u n m} : Exec a s t n → Exec b t u m → Exec (.seq a b) s u (n+m)
  | branch {i a b c s t n} : Exec (pick (s i).head? a b c) s t n →
      Exec (.branch i a b c) s t (1+n)
  | done {i body s} : s i = [] → Exec (.loop i body) s s 1
  | more {i body s t u n m} : s i ≠ [] → Exec body s t n →
      Exec (.loop i body) t u m → Exec (.loop i body) s u (1+n+m)

def Within (p : Cmd R) (s t : Store R) (bound : ℕ) : Prop :=
  ∃ n ≤ bound, Exec p s t n

theorem Within.seq {a b : Cmd R} {s t u : Store R} {n m : ℕ}
    (h : Within a s t n) (g : Within b t u m) : Within (.seq a b) s u (n+m) := by
  obtain ⟨i, hi, run⟩ := h
  obtain ⟨j, hj, go⟩ := g
  exact ⟨i+j, Nat.add_le_add hi hj, .seq run go⟩

theorem Within.mono {p : Cmd R} {s t : Store R} {n m : ℕ}
    (h : Within p s t n) (hm : n ≤ m) : Within p s t m := by
  obtain ⟨i, hi, run⟩ := h
  exact ⟨i, Nat.le_trans hi hm, run⟩

def solo (i : R) (bits : Bits) : Store R := put (fun _ => []) i bits

/-- One program and one set of registers, independent of the input. -/
def Computes {X : Type} (src dst : X → Bits) (bound : X → ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (r : R) (p : Cmd R),
    ∀ x, Within p (solo r (src x)) (solo r (dst x)) (bound x)

def Poly {X : Type} (src dst : X → Bits) : Prop :=
  ∃ d, Computes src dst (fun x => ((src x).length+2)^d)

def pack (a b : Bits) := a.flatMap (fun x => [true,x]) ++ false :: b

end OCT.Stack
