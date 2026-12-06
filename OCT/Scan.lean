import OCT.Shadow
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Deterministic enumeration for the shadow lists (§6)

The default finite enumeration of a symmetric power factors through
ordered tuples. Here a level is computed once and deduplicated before
forming the next product. Counts include every candidate before deduplication.
The order for scanning is determined by sorted lists of labels.
-/

namespace OCT.Scan

open Shadow

variable {A U S T : Type}

/-- The order of first appearance. The enumeration need not be duplicate free. -/
@[instance_reducible]
def orderOfList [DecidableEq A] (xs : List A) (h : ∀ x, x ∈ xs) : LinearOrder A :=
  LinearOrder.lift' (fun x => xs.idxOf x) (fun x _ he => (List.idxOf_inj (h x)).1 he)

def monomials (A : Type) [Fintype A] [DecidableEq A] : (j : ℕ) → Finset (Sym A j)
  | 0 => {Sym.nil}
  | j + 1 => (monomials A j ×ˢ Finset.univ).image (fun p => Sym.cons p.2 p.1)

theorem monomials_eq_univ (A : Type) [Fintype A] [DecidableEq A] (j : ℕ) :
    monomials A j = Finset.univ := by
  induction j with
  | zero =>
    ext u
    simp only [monomials, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact Sym.eq_nil_of_card_zero u
  | succ j ih =>
    ext u
    obtain ⟨i, v, rfl⟩ := Sym.exists_eq_cons_of_succ u
    simp only [monomials, ih, Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true]
    exact ⟨(v, i), ⟨trivial, trivial⟩, rfl⟩

def rows (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] (j : ℕ) :
    Finset (Row S T j) := monomials S j ×ˢ monomials T j

theorem rows_eq_univ (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (j : ℕ) : rows S T j = Finset.univ := by
  simp [rows, monomials_eq_univ]

private theorem sort_injective [LinearOrder A] :
    Function.Injective (fun s : Multiset A => s.sort (· ≤ ·)) := by
  intro s t h
  simpa only [Multiset.sort_eq] using congrArg (fun l : List A => (l : Multiset A)) h

private def rowKey [LinearOrder S] [LinearOrder T] {j : ℕ} (u : Row S T j) :
    List S ×ₗ List T :=
  toLex (u.1.val.sort (· ≤ ·), u.2.val.sort (· ≤ ·))

private theorem rowKey_injective [LinearOrder S] [LinearOrder T] (j : ℕ) :
    Function.Injective (rowKey (S := S) (T := T) (j := j)) := by
  intro x y h
  exact Prod.ext (Subtype.ext (sort_injective (congrArg (fun p => (ofLex p).1) h)))
    (Subtype.ext (sort_injective (congrArg (fun p => (ofLex p).2) h)))

private def sorted [LinearOrder A] (s : Finset A) := s.sort (· ≤ ·)

def rowList (S T : Type) [Fintype S] [Fintype T] [LinearOrder S] [LinearOrder T]
    [DecidableEq S] [DecidableEq T] (j : ℕ) :
    List (Row S T j) :=
  letI := LinearOrder.lift' rowKey (rowKey_injective (S := S) (T := T) j)
  sorted (rows S T j)

@[simp] theorem mem_rowList [Fintype S] [Fintype T] [LinearOrder S] [LinearOrder T]
    [DecidableEq S] [DecidableEq T]
    {j : ℕ} (r : Row S T j) : r ∈ rowList S T j := by
  simp [rowList, sorted, rows_eq_univ]

theorem nodup_rowList (S T : Type) [Fintype S] [Fintype T] [LinearOrder S] [LinearOrder T]
    [DecidableEq S] [DecidableEq T]
    (j : ℕ) : (rowList S T j).Nodup := by
  simp [rowList, sorted]

@[simp] theorem length_rowList (S T : Type) [Fintype S] [Fintype T] [LinearOrder S] [LinearOrder T]
    [DecidableEq S] [DecidableEq T]
    (j : ℕ) : (rowList S T j).length = Fintype.card (Row S T j) := by
  simp [rowList, sorted, rows_eq_univ]

private theorem columnKey_injective [LinearOrder U] :
    Function.Injective (fun s : Finset U => s.sort (· ≤ ·)) := by
  intro s t h
  exact Finset.val_injective (sort_injective h)

def columnList [LinearOrder U] (s : Finset (Finset U)) : List (Finset U) :=
  letI := LinearOrder.lift' _ (columnKey_injective (U := U))
  sorted s

@[simp] theorem mem_columnList [LinearOrder U] (s : Finset (Finset U)) (i : Finset U) :
    i ∈ columnList s ↔ i ∈ s := by simp [columnList, sorted]

@[simp] theorem length_columnList [LinearOrder U] (s : Finset (Finset U)) :
    (columnList s).length = s.card := by simp [columnList, sorted]

def scan (U S T : Type) [Fintype S] [Fintype T] [LinearOrder U] [LinearOrder S] [LinearOrder T]
    [DecidableEq S] [DecidableEq T] :
    Shadow.Scan U S T where
  entries j s := columnList s ×ˢ rowList S T j
  mem := by simp [columnList, sorted]
  length := by simp [columnList, sorted, List.length_product]

variable (A : Type) [Fintype A] [DecidableEq A]

/-- Number of insertions attempted at degree i+1, including duplicate results. -/
def candidates (i : ℕ) := (monomials A i ×ˢ (Finset.univ : Finset A)).card

theorem candidates_count (i : ℕ) :
    candidates A i = Fintype.card (Sym A i) * Fintype.card A := by
  simp [candidates, monomials_eq_univ]

theorem degree_mono [Nonempty A] : Monotone (fun j => Fintype.card (Sym A j)) := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨a⟩ := ‹Nonempty A›
  exact Fintype.card_le_of_injective (Sym.cons a) (fun x y => (Sym.cons_inj_right a x y).1)

theorem candidates_total (j : ℕ) :
    ∑ i ∈ Finset.range j, candidates A i ≤ j * (Fintype.card (Sym A j) * Fintype.card A) := by
  rcases isEmpty_or_nonempty A with h | h
  · simp [candidates_count]
  · have bound (i : ℕ) (hi : i ∈ Finset.range j) :
        candidates A i ≤ Fintype.card (Sym A j) * Fintype.card A := by
      rw [candidates_count]
      exact Nat.mul_le_mul_right _ (degree_mono A (Finset.mem_range.mp hi).le)
    simpa using Finset.sum_le_sum bound

/-- With nonempty port universes, both one-sided counts fit inside the
final row count. This bounds all pre-deduplication candidates in rows. -/
theorem row_candidates_total (S T : Type) [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] [Nonempty S] [Nonempty T] (j : ℕ) :
    (∑ i ∈ Finset.range j, (candidates S i + candidates T i)) ≤
      j * (Fintype.card (Row S T j) * (Fintype.card S + Fintype.card T)) := by
  have : Nonempty (Sym S j) := ‹Nonempty S›.map (Sym.replicate j)
  have : Nonempty (Sym T j) := ‹Nonempty T›.map (Sym.replicate j)
  have hs : Fintype.card (Sym S j) ≤ Fintype.card (Row S T j) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have ht : Fintype.card (Sym T j) ≤ Fintype.card (Row S T j) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  rw [Finset.sum_add_distrib, Nat.mul_add, Nat.mul_add]
  apply Nat.add_le_add
  · exact (candidates_total S j).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs))
  · exact (candidates_total T j).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht))

end OCT.Scan
