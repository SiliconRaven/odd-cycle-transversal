import OCT.FoldMatching
import OCT.PrivateRank
import OCT.TapeCubic
import OCT.EssentialMachine

/-! A cubic cut-cover construction on general directed graphs. Two
tests use copies of the vertices in opposite directions. A third test
uses originals to distinguish vertices of the *same* minimum cut. -/
namespace OCT.Cubic

open Essential Private
variable {n : ℕ} {E : Closure.Table n} {A B X : Finset (Fin n)} {v : Fin n}

noncomputable section

private def target (X : Finset (Fin n)) : Finset (U n) := X.disjSum ∅

private def test (E : Closure.Table n) (X A : Finset (Fin n)) :=
  FoldRows.space (scale n) (row n) (cols n) (pattern E) (target X) A

private theorem within_test (X : Finset (Fin n)) {S : Finset (Fin n)} (h : A ⊆ S) :
    rows (mat E S) ≤ test E X A := by
  rw [mat, FoldRows.rows_augment_eq]
  exact FoldRows.space_mono _ _ _ _ (Finset.empty_subset _) h

private theorem top (S : Finset (Fin n)) :
    gain (rows (mat E S)) ⊤ ≤ S.card * scale n := by
  rw [mat, FoldRows.rows_augment_eq]
  apply FoldRows.gain_top
  apply FoldRows.lower
  exact (Paths.matchable_iff_le_blocker (pattern_diag E)).mpr (by simp)

private theorem clone_point (v : Fin n) :
    units clone v = FoldRows.point (Fin n) (scale n) (.inr v : U n) :=
  FoldRows.units_point (P := Fin n) (fun w => (.inr w : U n)) v

private theorem orig_point (v : Fin n) :
    units orig v = FoldRows.point (Fin n) (scale n) (.inl v : U n) :=
  FoldRows.units_point (P := Fin n) (fun w => (.inl w : U n)) v

private theorem extra (X : Finset (Fin n)) (v : Fin n) :
    insert (.inr v) (target X) = X.disjSum {v} := by
  ext (i|j) <;> simp [target]

private theorem forced_gain (h : Minimum E A B X) (forced : Forced E A B v) (hv : v ∉ A) :
    scale n - error n ≤ gain (test E X A) (units clone v) := by
  rw [test, clone_point]
  have size : error n = Fintype.card (U n) * (2*grid n) := by simp [error,U]
  rw [size]
  apply FoldRows.gain_large _ _ _ _ (by simp [target])
  rw [extra]
  exact FoldRows.lower _ _ _ _ (h.extra forced hv)

private theorem orig_gain (h : Minimum E A B X) (hv : v ∈ X) :
    scale n - error n ≤ gain (test E (X.erase v) A) (units orig v) := by
  rw [test, orig_point]
  have size : error n = Fintype.card (U n) * (2*grid n) := by simp [error,U]
  rw [size]
  apply FoldRows.gain_large _ _ _ _ (by simp [target])
  have eq : insert (.inl v) (target (X.erase v)) = target X := by
    ext (i|j) <;> simp [target]; grind
  rw [eq]
  exact FoldRows.lower _ _ _ _ h.matchable

private theorem blocked_gain (h : Minimum E A B X)
    (block : Paths.Blocked (pattern E) (X.disjSum {v}) A ((X.disjSum ∅).disjSum ∅)) :
    gain (test E X A) (units clone v) ≤ error n := by
  rw [test, clone_point]
  have size : error n = Fintype.card (U n) * (2*grid n) := by simp [error,U]
  rw [size]
  apply FoldRows.gain_small _ _ _ _ (by simp [target])
  · exact FoldRows.lower _ _ _ _ h.matchable
  rw [extra]
  exact FoldRows.upper _ _ _ _ block (by simp)

theorem correct : Shortlist.Correct (@shortlist) := by
  intro n E S T
  have eq : shortlist E S T = keep (rows (mat E S)) (rows (mat (reverse E) T))
        (units clone) (units orig) (scale n) := keepMatrix_eq _ _ _ _
  simp only [eq]
  constructor
  · refine keep_card (by unfold scale; positivity) ((top S).trans ?_) ((top T).trans ?_)
    · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · rintro v hv ⟨A,hA,B,hB,hf⟩
    obtain ⟨X,h⟩ := exists_minimum E A B
    have av : v ∉ A := fun ha => hv (Finset.mem_union_left T (hA ha))
    have bv : v ∉ B := fun hb => hv (Finset.mem_union_right S (hB hb))
    refine mem_keep (e := error n) le_rfl (within_test X hA) (within_test X hB)
      (within_test (X.erase v) hA) (units_bound clone) (units_bound orig)
      (forced_gain h hf av) (forced_gain h.reverse hf.reverse bv) (orig_gain h (hf X h)) ?_
    intro w hw
    by_cases hx : w ∈ X
    · right; right
      rw [test, orig_point, FoldRows.gain_zero _ _ _ _ _ (by simp [target,hx,hw])]
      exact Nat.zero_le _
    rcases h.blocked hx with fwd | rev
    · exact .inl (blocked_gain h fwd)
    · exact .inr (.inl (blocked_gain h.reverse rev))

/-- No algorithmic premise. One finite program handles every directed
input and returns a simultaneous cover of size at most 3(|S|+|T|)^3. -/
theorem exists_cover : ∃ (Q : OracleMachine.Program) (a : ℕ), OracleMachine.CoverBound Q 3 a :=
  Essential.coverBound correct poly

end
end OCT.Cubic
