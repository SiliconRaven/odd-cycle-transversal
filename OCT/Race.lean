import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace OCT.Race

/-! Budgeted restart schedule. Trial code is given integer fuel only.
The test may return none for a timeout. A *completed* negative answer
can for instance be represented by some none. No asymptotic oracles are
part of the computation. -/

structure Hit (α : Type*) where
  fuel : ℕ
  index : ℕ
  result : α

variable {α : Type*}

def Success (k : ℕ) (test : ℕ → ℕ → Option α) (t : ℕ) : Prop :=
  ∃ i ≤ Nat.log 2 (k+1), (test t i).isSome

def Stops (k : ℕ) (test : ℕ → ℕ → Option α) : Prop :=
  ∃ T ≥ 1, Success k test T

section Loop

variable (k : ℕ) (test : ℕ → ℕ → Option α)

private def round (t : ℕ) : Option (Hit α) :=
  (List.range (Nat.log 2 (k+1)+1)).findSome? fun i =>
    (test t i).map fun y => ⟨t, i, y⟩

private theorem no_success {t : ℕ} (h : round k test t = none) : ¬ Success k test t := by
  rintro ⟨i, hi, hx⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
  have hn := List.findSome?_eq_none_iff.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  simp [hy] at hn

private theorem observed {t : ℕ} {r : Hit α} (h : round k test t = some r) :
    r.fuel = t ∧ r.index ≤ Nat.log 2 (k+1) ∧ test t r.index = some r.result := by
  obtain ⟨i, hi, hr⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨rfl, Nat.le_of_lt_succ (List.mem_range.mp hi), hy⟩

private def Pending (t : ℕ) : Prop := ∃ T ≥ t, Success k test T

private lemma advance {t : ℕ} (h : Pending k test t) (hn : round k test t = none) :
    Pending k test (t+1) := by
  obtain ⟨T, ht, hs⟩ := h
  have hne : t ≠ T := by rintro rfl; exact no_success k test hn hs
  exact ⟨T, by omega, hs⟩

private noncomputable def delay {t : ℕ} (h : Pending k test t) : ℕ := by
  classical
  exact Nat.find h - t

private lemma decrease {t : ℕ} (h : Pending k test t) (hn : round k test t = none) :
    delay k test (advance k test h hn) < delay k test h := by
  classical
  obtain ⟨ht, hs⟩ := Nat.find_spec h
  have hne : Nat.find h ≠ t := by
    intro he
    rw [he] at hs
    exact no_success k test hn hs
  have hl := Nat.find_min' (advance k test h hn) (m := Nat.find h) ⟨by omega, hs⟩
  unfold delay
  omega

private def go (t : ℕ) (h : Pending k test t) : Hit α :=
  match hr : round k test t with
  | some r => r
  | none => go (t+1) (advance k test h hr)
termination_by delay k test h
decreasing_by exact decrease k test h hr

/-- Tail-recursive execution. The termination certificate is erased. -/
def run (h : Stops k test) : Hit α := go k test 1 h

private theorem go_spec (t : ℕ) (h : Pending k test t) :
    let r := go k test t h
    t ≤ r.fuel ∧ r.index ≤ Nat.log 2 (k+1) ∧ test r.fuel r.index = some r.result ∧
      ∀ T ≥ t, Success k test T → r.fuel ≤ T := by
  rw [go]
  split
  · rename_i r hr
    obtain ⟨he, hi, hs⟩ := observed k test hr
    exact ⟨he.ge, hi, he.symm ▸ hs, fun T ht _ => he.le.trans ht⟩
  · rename_i hr
    obtain ⟨ht, hi, hs, hmin⟩ := go_spec (t+1) (advance k test h hr)
    refine ⟨(Nat.le_succ t).trans ht, hi, hs, fun T hT hS => hmin T ?_ hS⟩
    have hne : t ≠ T := by rintro rfl; exact no_success k test hr hS
    omega
termination_by delay k test h
decreasing_by exact decrease k test h (by assumption)

end Loop

variable {k : ℕ} {test : ℕ → ℕ → Option α}

theorem run_spec (h : Stops k test) :
    let r := run k test h
    1 ≤ r.fuel ∧ r.index ≤ Nat.log 2 (k+1) ∧ test r.fuel r.index = some r.result ∧
      ∀ T ≥ 1, Success k test T → r.fuel ≤ T :=
  go_spec k test 1 h

theorem correct {valid : α → Prop} (h : Stops k test)
    (hs : ∀ t i, 1 ≤ t → i ≤ Nat.log 2 (k+1) → ∀ y, test t i = some y → valid y) :
    valid (run k test h).result := by
  obtain ⟨ht, hi, hy, _⟩ := run_spec h
  exact hs _ _ ht hi _ hy

/-- Charge trial work through the returned index, including unsuccessful
trials. The k+t+2 allowance per visited cell budgets the integer loop
counters and the index list. This is structural work. -/
def work (k : ℕ) (ticks : ℕ → ℕ → ℕ) (r : Hit α) : ℕ :=
  ∑ u ∈ Finset.range r.fuel, ∑ i ∈ Finset.range (Nat.log 2 (k + 1) + 1),
    if u+1 = r.fuel ∧ r.index < i then 0 else k + (u+1) + 2 + ticks (u+1) i

/-- The bound holds at *any* successful fuel, so in particular at the
smallest positive threshold among all configurations. -/
theorem work_le {I a T : ℕ} {ticks : ℕ → ℕ → ℕ} (h : Stops k test) (hk : k < I)
    (hc : ∀ t i, 1 ≤ t → i ≤ Nat.log 2 (k+1) → ticks t i ≤ (I+t+2)^a)
    (hT : 1 ≤ T) (hw : Success k test T) :
    work k ticks (run k test h) ≤ (I + T + 2)^(a+4) := by
  let r := run k test h
  let q := I + T + 2
  let d := Nat.log 2 (k + 1) + 1
  have ht : r.fuel ≤ T := (run_spec h).2.2.2 _ hT hw
  have hq : 2 ≤ q := by unfold q; omega
  have hd : d ≤ q := by
    have := Nat.log_le_self 2 (k+1)
    unfold d q
    omega
  have hr : r.fuel ≤ q := ht.trans (by unfold q; omega)
  have hx : q + q ^ a ≤ q ^ (a+2) := calc
    _ ≤ q ^ (a+1) + q ^ (a+1) := by
      have h₁ : q ≤ q ^ (a+1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ a+1)
      exact Nat.add_le_add h₁ (Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ a))
    _ = 2 * q ^ (a+1) := by omega
    _ ≤ q * q ^ (a+1) := Nat.mul_le_mul_right _ hq
    _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ∑ _ ∈ Finset.range r.fuel, ∑ _ ∈ Finset.range d, q^(a+2) := by
      unfold work
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro i hi
      have hu' : u + 1 ≤ T := (Finset.mem_range.mp hu).trans_le ht
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      split
      · exact Nat.zero_le _
      · apply le_trans _ hx
        apply Nat.add_le_add (by unfold q; omega)
        exact (hc (u+1) i (by omega) hi').trans (Nat.pow_le_pow_left (by unfold q; omega) _)
    _ = r.fuel * (d * q^(a+2)) := by simp
    _ ≤ q * (q * q^(a+2)) := by gcongr
    _ = _ := by rw [← pow_succ', ← pow_succ']

end OCT.Race
