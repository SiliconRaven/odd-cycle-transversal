import IOCT.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Copying a three-color signal across a bipartition

Each of the two ordinary colors gets a six-cycle U–A–B–U–A–B.
The two U vertices must agree. A false twin of the first U makes
the cost of the block exactly five plus the cost of its common port color.
-/

namespace IOCT.Reverse

abbrev Color := Option Bool

inductive Room
  | port (p : Bool)
  | out (j : Bool) (q : Option Bool)
  | a (j p : Bool)
  | b (j p : Bool)
  deriving DecidableEq, Fintype

namespace Room

def side : Room → Bool
  | port p | b _ p => p
  | out _ q => q.getD false
  | a _ p => !p

/-- A forbidden ordinary color will be supplied by an adjacent anchor.
A forbidden deletion color is implemented by cloning the vertex. -/
def forbids : Room → Option Color
  | port _ => none
  | out j _ => some (some (!j))
  | a j _ => some (some j)
  | b _ _ => some none

def link : Room → Room → Bool
  | out j q, a l p => j == l && q.getD false == p
  | a j p, b l r => j == l && p == r
  | out j q, b l p => j == l && q.getD false != p
  | out j q, out l r => j != l && q.getD false != r.getD false
  | out _ q, port p => q.getD false != p
  | _, _ => false

def paint (t : Color) : Room → Color
  | port _ => t
  | out j _ => if t = some j then none else some j
  | a j _ => if t = some j then some (!j) else none
  | b j _ => if t = some j then some j else some (!j)

def Valid (c : Room → Color) : Prop :=
  (∀ u, u.forbids ≠ some (c u)) ∧ (∀ u v, link u v → c u ≠ c v)

theorem link_cross : ∀ u v, link u v → u.side ≠ v.side := by decide

theorem paint_valid (t : Color) : Valid (paint t) := by
  unfold Valid
  revert t
  decide

theorem paint_card : ∀ t, (rare (paint t)).card = 5 + if t = none then 1 else 0 := by
  decide

set_option synthInstance.maxSize 256 in
private theorem path_forces :
    ∀ (j : Bool) (x y z t : Color), x ≠ some (!j) → y ≠ some j → z ≠ none →
      t ≠ some (!j) → x ≠ y → y ≠ z → z ≠ t →
      (x = none → t = none) ∧ (x = t →
        y = (if x = none then some (!j) else none) ∧
        z = (if x = none then some j else some (!j))) := by
  intro j x
  cases j <;> rcases x with _ | (_ | _) <;> decide

private theorem out_eq :
    ∀ (j : Bool) (x t : Color), x ≠ some (!j) → t ≠ some (!j) →
      (x = none → t = none) → (t = none → x = none) → x = t := by decide

set_option synthInstance.maxSize 256 in
private theorem ports :
    ∀ (u v x y : Color), u ≠ some true → v ≠ some false → u ≠ v →
      u ≠ x → v ≠ x → u ≠ y → v ≠ y →
      x = y ∧ u = paint x (out false none) ∧ v = paint x (out true none) := by decide

variable {c : Room → Color}

private theorem allowed_out (hc : Valid c) (j : Bool) (q : Option Bool) :
    c (out j q) ≠ some (!j) := by simpa [forbids, eq_comm] using hc.1 (out j q)

private theorem step (hc : Valid c) (j : Bool) (q r : Option Bool)
    (hne : q.getD false ≠ r.getD false) :
    let p := q.getD false
    (c (out j q) = none → c (out j r) = none) ∧
      (c (out j q) = c (out j r) →
        c (a j p) = (if c (out j q) = none then some (!j) else none) ∧
        c (b j p) = (if c (out j q) = none then some j else some (!j))) := by
  let p := q.getD false
  apply path_forces j _ _ _ _ (allowed_out hc _ _)
  · simpa [forbids, eq_comm] using hc.1 (a j p)
  · simpa [forbids, eq_comm] using hc.1 (b j p)
  · exact allowed_out hc _ _
  · exact hc.2 _ _ (by simp [link])
  · exact hc.2 _ _ (by simp [link])
  · exact (hc.2 _ _ (by simp [link, hne.symm])).symm

private theorem synced (hc : Valid c) (j : Bool) (q : Option Bool) :
    c (out j q) = c (out j (some true)) := by
  by_cases he : q = some true
  · rw [he]
  have hn : q.getD false ≠ (some true).getD false := by
    cases q <;> simp_all
  exact out_eq j _ _ (allowed_out hc _ _) (allowed_out hc _ _)
    (step hc j _ _ hn).1 (step hc j _ _ hn.symm).1

/-- The value on one port uniquely determines every color of a valid block. -/
theorem classify (hc : Valid c) : c = paint (c (port false)) := by
  let t := c (port false)
  let f (j : Bool) := c (out j (some true))
  have hdiff : f false ≠ f true := by
    have h := hc.2 (out false none) (out true (some true)) rfl
    rwa [synced hc false none] at h
  have hport (j p : Bool) : f j ≠ c (port p) := by
    have h := hc.2 (out j (some (!p))) (port p) (by cases p <;> rfl)
    rwa [synced hc j _] at h
  obtain ⟨hp,hf,ht⟩ := ports (f false) (f true) t (c (port true))
    (allowed_out hc false _) (allowed_out hc true _) hdiff
    (hport _ _) (hport _ _) (hport _ _) (hport _ _)
  have ho (j : Bool) (q : Option Bool) : c (out j q) = paint t (out j q) := by
    rw [synced hc]
    cases j <;> assumption
  have hab (j p : Bool) : c (a j p) = paint t (a j p) ∧ c (b j p) = paint t (b j p) := by
    have hn : (some p).getD false ≠ (some (!p)).getD false := by cases p <;> decide
    have h := (step hc j _ _ hn).2 ((synced hc _ _).trans (synced hc _ _).symm)
    rw [ho] at h
    by_cases he : t = some j <;> simpa [paint, he] using h
  funext u
  cases u with
  | port p => cases p; rfl; exact hp.symm
  | out j q => exact ho j q
  | a j p => exact (hab j p).1
  | b j p => exact (hab j p).2

end Room
end IOCT.Reverse
