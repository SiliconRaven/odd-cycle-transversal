import Mathlib.Tactic.Ring
import OCT.Torso
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Floyd–Warshall with prescribed internal vertices. Each layer materializes
a dense table. The size theorem counts table reads, writes, index tests and
Boolean operations of the resulting straight-line program. -/

namespace OCT.Closure

variable {V : Type} {E : V → V → Prop} {S : V → Prop}

inductive Via (E : V → V → Prop) (S : V → Prop) (x : V) : V → Prop
  | direct {y} : E x y → Via E S x y
  | step {y z} : Via E S x y → S y → E y z → Via E S x z

private theorem Via.mono {T : V → Prop} {x y : V} (v : Via E S x y)
    (h : ∀ u, S u → T u) : Via E T x y := by
  induction v with
  | direct e => exact .direct e
  | step _ s e ih => exact .step ih (h _ s) e

private theorem Via.join {x y z : V} (v : Via E S x y) (s : S y) (w : Via E S y z) :
    Via E S x z := by
  induction w with
  | direct e => exact .step v s e
  | step _ s e ih => exact .step ih s e

/-- Repeated visits to the new pivot may be shortened to one visit. -/
private theorem via_pivot (k x y : V) (p : Prop) :
    Via E (fun u => S u ∨ u = k ∧ p) x y ↔
      Via E S x y ∨ p ∧ Via E S x k ∧ Via E S k y := by
  constructor
  · intro v
    induction v with
    | direct e => exact .inl (.direct e)
    | step _ h e ih =>
      rcases h with h | ⟨rfl, hp⟩
      · rcases ih with ih | ⟨hp, a, b⟩
        · exact .inl (.step ih h e)
        · exact .inr ⟨hp, a, .step b h e⟩
      · rcases ih with ih | ⟨_, ih, _⟩ <;> exact .inr ⟨hp, ih, .direct e⟩
  · have up {x y} (v : Via E S x y) : Via E (fun u => S u ∨ u = k ∧ p) x y :=
      v.mono fun _ h => .inl h
    rintro (h | ⟨hp, a, b⟩)
    · exact up h
    · exact (up a).join (.inr ⟨rfl,hp⟩) (up b)

private theorem via_segment {A : Type} (e : A ↪ V) (h : ∀ v, S v ↔ v ∉ Set.range e)
    (x y : V) : Via E S x y ↔ Torso.Segment e E x y := by
  constructor
  · intro v
    induction v with
    | direct a => exact .direct a
    | step _ s a ih => exact .step ih ((h _).mp s) a
  · intro v
    induction v with
    | direct a => exact .direct a
    | step _ s a ih => exact .step ih ((h _).mpr s) a

variable {n : ℕ}

abbrev Table (n : ℕ) := Vector (Vector Bool n) n

def tabulate (f : Fin n → Fin n → Bool) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def read (a : Table n) (i j : Fin n) : Bool := (a.get i).get j

@[simp] theorem read_tabulate (f : Fin n → Fin n → Bool) (i j : Fin n) :
    read (tabulate f) i j = f i j := by
  simp [read, tabulate, Vector.get]
  rfl

/-- Each instruction is one lookup, index test, or Boolean gate. -/
inductive Expr (n : ℕ) where
  | cell (i j : Fin n)
  | allowed (k : Fin n)
  | distinct (i j : Fin n)
  | and (a b : Expr n)
  | or (a b : Expr n)

def Expr.eval (a : Table n) (allowed : Fin n → Bool) : Expr n → Bool
  | .cell i j => read a i j
  | .allowed k => allowed k
  | .distinct i j => decide (i ≠ j)
  | .and x y => x.eval a allowed && y.eval a allowed
  | .or x y => x.eval a allowed || y.eval a allowed

def Expr.ops : Expr n → ℕ
  | .cell .. | .allowed .. | .distinct .. => 1
  | .and x y | .or x y => x.ops + y.ops + 1

abbrev Layer (n : ℕ) := Fin n → Fin n → Expr n

def pivot (k : Fin n) : Layer n := fun i j =>
  .or (.cell i j) (.and (.allowed k) (.and (.cell i k) (.cell k j)))

def removeLoops : Layer n := fun i j => .and (.distinct i j) (.cell i j)

/-- Instructions in the tail of the list run first. Read the old layer
from a vector so that previous entries need never be recomputed. -/
def run (edges : Fin n → Fin n → Bool) (allowed : Fin n → Bool) : List (Layer n) → Table n
  | [] => tabulate edges
  | f :: fs =>
    let prev := run edges allowed fs
    tabulate fun i j => (f i j).eval prev allowed

/-- Input read and write per initial cell. In each subsequent layer,
charge the full expression (even with short-circuiting) and the output write. -/
def ops : List (Layer n) → ℕ
  | [] => 2 * n^2
  | f :: fs => ops fs + ∑ i, ∑ j, ((f i j).ops + 1)

def program (n : ℕ) : List (Layer n) := removeLoops :: (List.finRange n).map pivot

def table (edges : Fin n → Fin n → Bool) (allowed : Fin n → Bool) : Table n :=
  run edges allowed (program n)

theorem program_ops (n : ℕ) : ops (program n) = (8*n + 6) * n^2 := by
  have aux (ks : List (Fin n)) : ops (ks.map pivot) = (8*ks.length + 2) * n^2 := by
    induction ks with
    | nil => simp [ops]
    | cons k ks ih =>
      simp [ops, pivot, Expr.ops, ih]
      ring
  simp [program, ops, removeLoops, Expr.ops, aux]
  ring

private def active (ρ : Fin n ≃ V) (a : Fin n → Bool) : List (Fin n) → V → Prop
  | [], _ => False
  | k :: ks, v => active ρ a ks v ∨ v = ρ k ∧ a k = true

private theorem active_iff (ρ : Fin n ≃ V) (a : Fin n → Bool) (ks : List (Fin n)) (v : V) :
    active ρ a ks v ↔ ρ.symm v ∈ ks ∧ a (ρ.symm v) = true := by
  induction ks with
  | nil => simp [active]
  | cons k ks ih =>
    rw [active, ih, List.mem_cons]
    by_cases h : v = ρ k
    · subst v
      simp
    · have h' : ρ.symm v ≠ k := fun he => h (by rw [← he, ρ.apply_symm_apply])
      simp [h, h']

private theorem layers_correct (ρ : Fin n ≃ V) (edges : Fin n → Fin n → Bool)
    (a : Fin n → Bool) (he : ∀ i j, edges i j = true ↔ E (ρ i) (ρ j))
    (ks : List (Fin n)) (i j : Fin n) :
    read (run edges a (ks.map pivot)) i j = true ↔ Via E (active ρ a ks) (ρ i) (ρ j) := by
  induction ks generalizing i j with
  | nil =>
    simp only [List.map_nil, run, read_tabulate, he]
    refine ⟨Via.direct, fun h => ?_⟩
    cases h with
    | direct e => exact e
    | step _ h _ => exact h.elim
  | cons k ks ih =>
    simp only [List.map_cons, run, read_tabulate, pivot, Expr.eval,
      Bool.or_eq_true, Bool.and_eq_true, ih]
    exact (via_pivot (ρ k) (ρ i) (ρ j) (a k = true)).symm

/-- Read the table only at retained endpoints, using the input vertex
numbering. The omitted-vertex bit mask is independent of active ports. -/
theorem table_correct {A : Type} (e : A ↪ V) (ρ : Fin n ≃ V)
    (edges : Fin n → Fin n → Bool) (a : Fin n → Bool)
    (he : ∀ i j, edges i j = true ↔ E (ρ i) (ρ j))
    (ha : ∀ i, a i = true ↔ ρ i ∉ Set.range e) (u v : A) :
    read (table edges a) (ρ.symm (e u)) (ρ.symm (e v)) = true ↔ Torso.arc e E u v := by
  have hs (x : V) : active ρ a (List.finRange n) x ↔ x ∉ Set.range e := by
    simp [active_iff, ha]
  simp [table, program, run, removeLoops, Expr.eval, layers_correct ρ edges a he,
    via_segment e hs, Torso.arc]

end OCT.Closure

