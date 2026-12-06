import OCT.TapeLists

namespace OCT.Stack

theorem pack_inj {a b c d : Bits} (h : pack a b = pack c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c <;> simp_all
  | cons x a ih =>
    cases c with
    | nil => simp at h
    | cons y c =>
      simp only [pack_cons, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hh⟩ := h
      obtain ⟨rfl, rfl⟩ := ih hh
      exact ⟨rfl, rfl⟩

theorem words_injective : Function.Injective words := by
  intro a b e
  induction a generalizing b with
  | nil =>
    have := length_le_words b
    rw [← e] at this
    simpa [words] using this
  | cons x a ih =>
    cases b with
    | nil =>
      have := length_le_words (x :: a)
      rw [e] at this
      simp [words] at this
    | cons y b =>
      obtain ⟨rfl, hh⟩ := pack_inj e
      exact congrArg (x :: ·) (ih hh)

variable {X : Type} {src a : X → Bits} {l : X → List Bits}

/-- First matching index, or the list length if no element matches. -/
theorem Poly.idxOfWord (hl : Poly src (fun x => words (l x))) (ha : Poly src a) :
    Poly src (fun x => unary ((l x).idxOf (a x))) := by
  let n := fun x => (l x).length
  let F := fun x k => unary (((l x).drop k).idxOf (a x))
  let input := fun z : LoopIndex n => pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 (z.val.2+1))
  have step : Poly input (fun z => F z.val.1 z.val.2) := by
    let proj := fun z : LoopIndex n => z.val.1
    have h := Poly.refl input
    have item := (h.left.left.trans (hl.reindex proj)).getWord h.left.right
    have needle := h.left.left.trans (ha.reindex proj)
    apply ((item.eqWord needle).ite (Poly.constant input []) h.right.succ).congr (fun _ => rfl)
    intro z
    simp only [F, proj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z.property,
      Option.getD_some, List.drop_eq_getElem_cons z.property, beq_iff_eq]
    simp only [List.idxOf_cons, beq_iff_eq]
    split <;> simp_all [unary]
  obtain ⟨d, hd⟩ := hl.lenWords.size
  have size : ∀ x k, k ≤ n x → (F x k).length ≤ ((src x).length+2)^d := by
    intro x k _
    have h := List.idxOf_le_length (l := (l x).drop k) (a := a x)
    specialize hd x
    simp only [unary, F, List.length_drop, List.length_replicate] at *
    omega
  have init : Poly src (fun x => F x (n x)) := by
    simpa [F, n, unary] using Poly.constant src []
  exact Poly.descend (F := F) hl.lenWords init step size

end OCT.Stack
