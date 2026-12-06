import OCT.Paths
import OCT.Preprocess

/-! Detecting essential vertices of a directed graph by tests on two
matching patterns. Endpoints of paths are deletable. -/
namespace OCT.Essential

open Closure Preprocess

variable {n : ℕ}

abbrev Minimum (E : Table n) (A B X : Finset (Fin n)) : Prop :=
  Cut E A B X ∧ ∀ Y, Cut E A B Y → X.card ≤ Y.card

def Forced (E : Table n) (A B : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ X, Minimum E A B X → v ∈ X

def Necessary (E : Table n) (S T : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ A ⊆ S, ∃ B ⊆ T, Forced E A B v

abbrev Shortlist := ∀ {n : ℕ}, Table n → Finset (Fin n) → Finset (Fin n) → Finset (Fin n)

def Shortlist.Correct (f : Shortlist) : Prop :=
  ∀ {n} (E : Table n) S T, (f E S T).card ≤ 2*(S.card+T.card)^3 ∧
    ∀ v ∉ S ∪ T, Necessary E S T v → v ∈ f E S T

theorem exists_minimum (E : Table n) (A B : Finset (Fin n)) : ∃ X, Minimum E A B X := by
  classical
  have h : ∃ k, ∃ X, Cut E A B X ∧ X.card = k :=
    ⟨B.card, B, fun _ r => by cases r <;> assumption, rfl⟩
  obtain ⟨X, hc, he⟩ := Nat.find_spec h
  exact ⟨X, hc, fun Y hy => he.le.trans (Nat.find_min' h ⟨Y, hy, rfl⟩)⟩

def reverse (E : Table n) : Table n := tabulate fun i j => read E j i

@[simp] theorem read_reverse (E : Table n) (i j : Fin n) :
    read (reverse E) i j = read E j i := by simp [reverse]

abbrev Reach (E : Table n) (A X : Finset (Fin n)) :=
  Closest.Reach (fun i j => read E i j = true) (· ∈ A) (· ∈ X)

variable {E : Table n} {A B X : Finset (Fin n)} {v : Fin n}

theorem Reach.live (h : Reach E A X v) : v ∉ X := by cases h <;> assumption

private theorem no_meeting (h : Cut E A B X) (r : Reach (reverse E) B X v) :
    ¬ Reach E A X v := by
  induction r with
  | start s _ => exact fun p => h _ p s
  | step prev e _ ih => exact fun p => ih (.step p (by simpa using e) (Reach.live prev))

theorem cut_reverse : Cut (reverse E) B A X ↔ Cut E A B X := by
  have go {F : Table n} {C D : Finset (Fin n)} (h : Cut F C D X) :
      Cut (reverse F) D C X :=
    fun _ r ha => no_meeting h r (.start ha (Reach.live r))
  exact ⟨fun h => by simpa only [Cut, read_reverse] using go h, go⟩

theorem Minimum.reverse (h : Minimum E A B X) : Minimum (reverse E) B A X :=
  ⟨cut_reverse.mpr h.1, fun Y hy => h.2 Y (cut_reverse.mp hy)⟩

theorem Forced.reverse (h : Forced E A B v) : Forced (reverse E) B A v :=
  fun X hx => h X ⟨cut_reverse.mp hx.1, fun Y hy => hx.2 Y (cut_reverse.mpr hy)⟩

abbrev U (n : ℕ) := Fin n ⊕ Fin n

/-- A vertex and its sink-only copy have the same entrances.
The ports are separate, deletable sources with matching indices. -/
def pattern (E : Table n) (v : U n) (c : U n ⊕ Fin n) : Prop :=
  c = .inl v ∨
  match c with
  | .inl (.inl u) => read E u (Sum.elim id id v) = true
  | .inl (.inr _) => False
  | .inr p => p = Sum.elim id id v

theorem pattern_diag (E : Table n) (u : U n) : pattern E u (.inl u) := .inl rfl

private def deleted (Y : Finset (U n ⊕ Fin n)) : Finset (Fin n) :=
  Y.toLeft.toLeft ∪ Y.toRight

private theorem card_deleted (Y : Finset (U n ⊕ Fin n)) :
    (deleted Y).card + Y.toLeft.toRight.card ≤ Y.card := by
  have h : (deleted Y).card ≤ Y.toLeft.toLeft.card + Y.toRight.card := Finset.card_union_le _ _
  have := Y.toLeft.card_toLeft_add_card_toRight
  have := Y.card_toLeft_add_card_toRight
  omega

/-- Project a blocker to the original graph. We may additionally free
a vertex outside A when the blocker separates its undeleted copy. -/
private theorem project (h : Cut E A B X) {C D : Finset (Fin n)} {Y}
    (b : Paths.Blocked (pattern E) (X.disjSum C) A Y)
    (free : ∀ u ∈ deleted Y, u ∉ D → u ∉ A ∧ u ∈ C ∧ u ∉ Y.toLeft.toRight) :
    Cut E A B D := by
  obtain ⟨R,hp,he,ht⟩ := b
  have step (u) (c) (hc : R c) (e : pattern E (.inl u) c) (nd : u ∉ deleted Y) :
      R (.inl (.inl u)) ∧ u ∉ X := by
    have hv := he c (.inl u) e hc (by simpa using fun hz => nd (Finset.mem_union_left _ hz))
    exact ⟨hv, fun hu => ht (.inl u) (by simpa using hu) hv⟩
  have lift : ∀ u, Reach E A D u → R (.inl (.inl u)) ∧ Reach E A X u := by
    intro u r
    induction r with
    | @start u ha hd =>
      have nd : u ∉ deleted Y := fun hy => (free u hy hd).1 ha
      have port : Sum.inr u ∉ Y := by
        intro hz
        exact nd (Finset.mem_union_right _ (Finset.mem_toRight.mpr hz))
      obtain ⟨ru,hx⟩ := step u (.inr u) (hp u ha port) (.inr rfl) nd
      exact ⟨ru, .start ha hx⟩
    | @step u v _ e hd ih =>
      have nd : v ∉ deleted Y := by
        intro hy
        obtain ⟨_,hv,hcopy⟩ := free v hy hd
        exact ht (.inr v) (by simpa using hv)
          (he (.inl (.inl u)) (.inr v) (.inr e) ih.1 (by simpa using hcopy))
      obtain ⟨rv,hx⟩ := step v (.inl (.inl u)) ih.1 (.inr e) nd
      exact ⟨rv, .step ih.2 e hx⟩
  exact fun u r => h u (lift u r).2

theorem Minimum.matchable (h : Minimum E A B X) :
    Paths.Matchable (pattern E) (X.disjSum ∅) A := by
  apply (Paths.matchable_iff_le_blocker (pattern_diag E)).mpr
  intro Y b
  have low := h.2 (deleted Y) (project h.1 b (fun _ hy hd => (hd hy).elim))
  have := card_deleted Y
  simp only [Finset.card_disjSum, Finset.card_empty, Nat.add_zero]
  omega

theorem Minimum.extra (h : Minimum E A B X) (hf : Forced E A B v) (hv : v ∉ A) :
    Paths.Matchable (pattern E) (X.disjSum {v}) A := by
  apply (Paths.matchable_iff_le_blocker (pattern_diag E)).mpr
  intro Y b
  simp only [Finset.card_disjSum, Finset.card_singleton]
  have bound := card_deleted Y
  by_cases hc : v ∈ Y.toLeft.toRight
  · have low := h.2 (deleted Y) (project h.1 b (fun _ hy hd => (hd hy).elim))
    have := Finset.card_pos.mpr ⟨v,hc⟩
    omega
  have cut : Cut E A B ((deleted Y).erase v) := project h.1 b (by
    intro u hy hd
    have eq : u = v := Classical.byContradiction fun ne => hd (Finset.mem_erase.mpr ⟨ne,hy⟩)
    subst u
    exact ⟨hv,by simp,hc⟩)
  have erase := Finset.card_le_card (Finset.erase_subset v (deleted Y))
  by_contra! bad
  have le : ((deleted Y).erase v).card ≤ X.card := by omega
  have := hf _ ⟨cut, fun Z hz => le.trans (h.2 Z hz)⟩
  simp at this

private theorem blocked_of_unreachable (hv : v ∉ X) (h : ¬ Reach E A X v) :
    Paths.Blocked (pattern E) (X.disjSum {v}) A ((X.disjSum ∅).disjSum ∅) := by
  let side : U n ⊕ Fin n → Prop
    | .inl (.inl a) => Reach E A X a
    | .inl (.inr a) => a ≠ v
    | .inr p => p ∈ A
  refine ⟨side, fun _ hp _ => hp, ?_, ?_⟩
  · intro c u e r nd
    rcases e with eq | e
    · exact eq ▸ r
    have go (live : Sum.elim id id u ∉ X) : Reach E A X (Sum.elim id id u) := by
      rcases c with (w | w) | p
      · exact .step r e live
      · exact e.elim
      · exact .start (e ▸ r) live
    rcases u with u | u
    · exact go (by simpa using nd)
    · intro eq
      subst u
      exact h (go hv)
  · rintro (u | u) hx r
    · exact Reach.live r (by simpa using hx)
    · exact r (by simpa using hx)

theorem Minimum.blocked (h : Minimum E A B X) (hv : v ∉ X) :
    Paths.Blocked (pattern E) (X.disjSum {v}) A ((X.disjSum ∅).disjSum ∅) ∨
    Paths.Blocked (pattern (Essential.reverse E)) (X.disjSum {v}) B
      ((X.disjSum ∅).disjSum ∅) := by
  by_cases r : Reach (Essential.reverse E) B X v
  · exact Or.inl (blocked_of_unreachable hv (no_meeting h.1 r))
  · exact Or.inr (blocked_of_unreachable hv r)

end OCT.Essential
