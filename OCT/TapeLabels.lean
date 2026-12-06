import OCT.SatSearch
import OCT.Tabulate

namespace OCT.Stack.Parts

def stateId : Option Bool → ℕ
  | none => 0
  | some b => b.toNat+1

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]

local instance {n : ℕ} : BEq (CNF.Var W ⊕ Fin n) := instBEqOfDecidableEq

omit [Fintype W] in
private theorem idx (l : List W) (w : W) (b : Option Bool) (h : w ∈ l)
    (r : List (CNF.Var W ⊕ Fin n)) :
    ((l ×ˢ [none,some false,some true]).map (Sum.inl (β := Fin n)) ++ r).idxOf (Sum.inl (w,b)) =
      3 * l.idxOf w + stateId b := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change ((.inl (a,none) :: .inl (a,some false) :: .inl (a,some true) ::
      ((l ×ˢ [none,some false,some true]).map (Sum.inl (β := Fin n)) ++ r)) : List (CNF.Var W ⊕ Fin n)).idxOf (Sum.inl (w,b)) = _
    by_cases he : a = w
    · subst a; rcases b with _|(_|_) <;> simp [stateId]
    · have := ih (by simp [Ne.symm he] at h; exact h)
      simp [he,this]
      omega

variable (G : Instance W H) (hg : Network.Enumerates G)
    (all : ∀ x, x ∈ CNF.labels G) (extra : ℕ)

theorem index_inl (i : Fin (Fintype.card W)) (b : Option Bool) :
    (SatSearch.index (CNF.labels G) all extra
      (.inl (Weights.onList G.w hg.wnodup hg.wtotal i, b))).val = 3*i.val + stateId b := by
  let e := Weights.onList G.w hg.wnodup hg.wtotal
  have hi : G.w.idxOf (e i) = i.val := congrArg Fin.val (e.symm_apply_apply i)
  change (CNF.labels G).idxOf (Sum.inl (e i,b)) = _
  rw [CNF.labels, idx, hi]
  simp [← List.mem_toFinset,hg.wtotal]

omit [DecidableEq H] [Fintype W] [Fintype H] in
theorem index_inr (i : Fin (20*G.w.length)) :
    (SatSearch.index (CNF.labels G) all extra (.inr i)).val = 3*G.w.length + i.val := by
  have tail (l : List (Fin (20*G.w.length))) :
      (l.map (Sum.inr (α := CNF.Var W))).idxOf (Sum.inr i) = l.idxOf i := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases he : a = i <;> simp [he,ih]
  change (CNF.labels G).idxOf (Sum.inr i) = _
  rw [CNF.labels, List.idxOf_append, ite_eq_right (by simp), tail, List.idxOf_finRange]
  simp only [List.length_map,List.length_product,List.length_cons,List.length_nil]
  omega

end OCT.Stack.Parts
