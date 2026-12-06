import OCT.TapeRank
import OCT.TapeMasks

/-! Uniform enumeration of the product and sum indices in the rank tests. -/
namespace OCT.Stack

class RankIndex (A : Type) where
  dim : ℕ
  number : A ≃ Fin dim
  key : A → Bits
  inj : Function.Injective key

namespace RankIndex

instance {n : ℕ} : RankIndex (Fin n) where
  dim := n
  number := Equiv.refl _
  key i := unary i.val
  inj i j h := Fin.ext (by simpa [unary] using congrArg List.length h)

instance {A B : Type} [RankIndex A] [RankIndex B] : RankIndex (A × B) where
  dim := dim A * dim B
  number := (Equiv.prodCongr number number).trans finProdFinEquiv
  key i := pack (key i.1) (key i.2)
  inj _ _ h := Prod.ext (inj (pack_inj h).1) (inj (pack_inj h).2)

instance {A B : Type} [RankIndex A] [RankIndex B] : RankIndex (A ⊕ B) where
  dim := dim A + dim B
  number := (Equiv.sumCongr number number).trans finSumFinEquiv
  key i := pack [i.isLeft] (Sum.elim key key i)
  inj := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (inj (pack_inj h).2)
    · cases (pack_inj h).1
    · cases (pack_inj h).1
    · exact congrArg Sum.inr (inj (pack_inj h).2)

variable {X Y : Type} {A B : X → Type} {src : X → Bits}

private theorem splitSum {inp out : (Σ x, A x ⊕ B x) → Bits}
    (tag : Poly inp (fun z => [z.2.isLeft]))
    (a : Poly (fun z : Sigma A => inp ⟨z.1, .inl z.2⟩) (fun z => out ⟨z.1, .inl z.2⟩))
    (b : Poly (fun z : Sigma B => inp ⟨z.1, .inr z.2⟩) (fun z => out ⟨z.1, .inr z.2⟩)) :
    Poly inp out := by
  have t : Poly inp (fun z => [decide (z.2.isLeft = true)]) := by simpa using tag
  apply t.branch
  · let i := fun z : {z : Σ x, A x ⊕ B x // z.2.isLeft = true} =>
      (⟨z.val.1, z.val.2.getLeft z.property⟩ : Sigma A)
    have hi (z) : (⟨(i z).1, .inl (i z).2⟩ : Σ x, A x ⊕ B x) = z.val := by
      rcases z with ⟨⟨x, a | b⟩, h⟩
      · rfl
      · cases h
    exact (a.reindex i).congr (fun z => congrArg inp (hi z)) (fun z => congrArg out (hi z))
  · let i := fun z : {z : Σ x, A x ⊕ B x // ¬ z.2.isLeft = true} =>
      (⟨z.val.1, z.val.2.getRight (by simpa using z.property)⟩ : Sigma B)
    have hi (z) : (⟨(i z).1, .inr (i z).2⟩ : Σ x, A x ⊕ B x) = z.val := by
      rcases z with ⟨⟨x, a | b⟩, h⟩
      · exact (h rfl).elim
      · rfl
    exact (b.reindex i).congr (fun z => congrArg inp (hi z)) (fun z => congrArg out (hi z))

variable [∀ x, RankIndex (A x)] [∀ x, RankIndex (B x)]

def query (src : X → Bits) (z : Sigma A) := pack (src z.1) (key z.2)

theorem sumQuery {out : (Σ x, A x ⊕ B x) → Bits}
    (a : Poly (query src) (fun z : Sigma A => out ⟨z.1, .inl z.2⟩))
    (b : Poly (query src) (fun z : Sigma B => out ⟨z.1, .inr z.2⟩)) :
    Poly (query src) out := by
  apply splitSum (Poly.refl (query src : (Σ x, A x ⊕ B x) → Bits)).right.left
  · have h := Poly.refl (fun z : Sigma A => pack (src z.1) (pack [true] (key z.2)))
    exact (h.left.pair h.right.right).trans a
  · have h := Poly.refl (fun z : Sigma B => pack (src z.1) (pack [false] (key z.2)))
    exact (h.left.pair h.right.right).trans b

def numeric (src : X → Bits) (z : Sigma A) := pack (src z.1) (unary (number z.2).val)

structure Listed (src : X → Bits) (A : X → Type) [∀ x, RankIndex (A x)] : Prop where
  count : Poly src (fun x => unary (dim (A x)))
  decode : Poly (numeric src) (fun z : Sigma A => key z.2)

theorem Listed.fin {n : X → ℕ} (h : Poly src (fun x => unary (n x))) :
    Listed src (fun x => Fin (n x)) :=
  ⟨h, Poly.index⟩

theorem Listed.lift {inp : Y → Bits} (h : Listed src A) (p : Y → X)
    (hp : Poly inp (fun y => src (p y))) : Listed inp (fun y => A (p y)) := by
  refine ⟨hp.trans (h.count.reindex p), ?_⟩
  have w := Poly.refl (numeric inp : (Σ y, A (p y)) → Bits)
  exact ((w.left.trans (hp.reindex Sigma.fst)).pair w.right).trans
    (h.decode.reindex fun z : Σ y, A (p y) => ⟨p z.1, z.2⟩)

theorem Listed.prod (a : Listed src A) (b : Listed src B) :
    Listed src (fun x => A x × B x) := by
  refine ⟨a.count.mul b.count, ?_⟩
  let inp := (numeric src : (Σ x, A x × B x) → Bits)
  have h := Poly.refl inp
  have width := h.left.trans (b.count.reindex Sigma.fst)
  have i : Poly inp (fun z => unary (number z.2.1).val) := by
    apply (h.right.div width).congr (fun _ => rfl)
    intro z
    exact congrArg (fun p => unary p.1.val)
      (finProdFinEquiv.symm_apply_apply (number z.2.1, number z.2.2))
  have j : Poly inp (fun z => unary (number z.2.2).val) := by
    apply (h.right.sub (width.mul i)).congr (fun _ => rfl)
    intro z
    exact congrArg unary (Nat.add_sub_cancel _ _)
  exact ((h.left.pair i).trans (a.decode.reindex fun z : Σ x, A x × B x => ⟨z.1, z.2.1⟩)).pair
    ((h.left.pair j).trans (b.decode.reindex fun z : Σ x, A x × B x => ⟨z.1, z.2.2⟩))

theorem Listed.sum (a : Listed src A) (b : Listed src B) :
    Listed src (fun x => A x ⊕ B x) := by
  refine ⟨a.count.add b.count, ?_⟩
  let inp := (numeric src : (Σ x, A x ⊕ B x) → Bits)
  have w := Poly.refl inp
  have size := w.left.trans (a.count.reindex Sigma.fst)
  have tag : Poly inp (fun z => [z.2.isLeft]) := by
    apply (size.le w.right).not.congr (fun _ => rfl)
    rintro ⟨x, i | j⟩
    · change [!decide (dim (A x) ≤ (number i).val)] = [true]
      simp [(number i).isLt.not_ge]
    · change [!decide (dim (A x) ≤ dim (A x) + (number j).val)] = [false]
      simp
  apply splitSum tag
  · exact (Poly.constant _ [true]).pair a.decode
  · have h := Poly.refl (fun z : Sigma B => inp ⟨z.1, .inr z.2⟩)
    have idx := h.right.sub (h.left.trans (a.count.reindex Sigma.fst))
    have num : Poly (fun z : Sigma B => inp ⟨z.1, .inr z.2⟩) (numeric src) := by
      apply (h.left.pair idx).congr (fun _ => rfl)
      intro z
      exact congrArg (fun k => pack (src z.1) (unary k)) (Nat.add_sub_cancel_left _ _)
    exact (Poly.constant _ [false]).pair (num.trans b.decode)

abbrev Q₂ (A B : X → Type) := Σ z : Sigma B, A z.1

def Cells (src : X → Bits) (F : (x : X) → Matrix (A x) (B x) ℤ) :=
  Poly (query (query src)) (fun z : Q₂ A B => enc (F z.1.1 z.2 z.1.2))

variable {F : (x : X) → Matrix (A x) (B x) ℤ} {inp : Y → Bits}

theorem Cells.read (h : Cells src F) (p : Y → X) {i : (y : Y) → A (p y)}
    {j : (y : Y) → B (p y)} (hp : Poly inp (fun y => src (p y)))
    (hi : Poly inp (fun y => key (i y))) (hj : Poly inp (fun y => key (j y))) :
    Poly inp (fun y => enc (F (p y) (i y) (j y))) :=
  ((hp.pair hj).pair hi).trans (Poly.reindex h fun y => ⟨⟨p y, j y⟩, i y⟩)

theorem Cells.lift (h : Cells src F) (p : Y → X) (hp : Poly inp (fun y => src (p y))) :
    Cells inp (fun y => F (p y)) := by
  have w := Poly.refl (query (query inp) : Q₂ (fun y => A (p y)) (fun y => B (p y)) → Bits)
  let q := fun z : Q₂ (fun y => A (p y)) (fun y => B (p y)) => z.1.1
  exact h.read (p ∘ q) (w.left.left.trans (hp.reindex q))
    w.right w.left.right

theorem Listed.at {p : Y → X} {i : (y : Y) → Fin (dim (A (p y)))}
    (h : Listed src A) (hp : Poly inp (fun y => src (p y)))
    (hi : Poly inp (fun y => unary (i y).val)) :
    Poly inp (fun y => key (number.symm (i y) : A (p y))) := by
  let ix := fun y => (⟨p y, number.symm (i y)⟩ : Sigma A)
  have q : Poly inp (fun y => numeric src (ix y)) := by
    simpa only [numeric, ix, Equiv.apply_symm_apply] using hp.pair hi
  exact q.trans (h.decode.reindex ix)

theorem Cells.rank (h : Cells src F) (a : Listed src A) (b : Listed src B) :
    Poly src (fun x => unary ((F x).map (Int.cast : ℤ → ℚ)).rank) := by
  apply Poly.matrixRankEquiv (fun x => (number (A := A x)).symm)
    (fun x => (number (A := B x)).symm) a.count b.count
  have w := Poly.refl (indexed (indexed src) :
    Index₂ (fun x => dim (A x)) (fun x => dim (B x)) → Bits)
  let q := fun z : Index₂ (fun x => dim (A x)) (fun x => dim (B x)) => z.1.1
  exact h.read q w.left.left (a.at w.left.left w.left.right)
    (b.at w.left.left w.right)

theorem testEq [∀ x, DecidableEq (A x)] {i j : (x : X) → A x}
    (hi : Poly src (fun x => key (i x))) (hj : Poly src (fun x => key (j x))) :
    Poly src (fun x => [decide (i x = j x)]) := by
  apply (hi.eqWord hj).congr (fun _ => rfl)
  intro x
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
  simp [inj.eq_iff]

end RankIndex
end OCT.Stack
