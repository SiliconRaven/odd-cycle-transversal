import OCT.TapeRankIndex
import OCT.PrivateMatrix

/-! Polynomial-time implementation of the private-rank test. -/
namespace OCT.Stack.RankIndex

variable {X Y : Type} {src : X → Bits} {inp : Y → Bits} {I J : X → Type}
    [∀ x, RankIndex (I x)] [∀ x, RankIndex (J x)]
    {n t : X → ℕ}
    {F G : (x : X) → Matrix (I x) (J x) ℤ}
    {c d : (x : X) → Fin (n x) → Fin (t x) → J x}

def Positions (src : X → Bits) (c : (x : X) → Fin (n x) → Fin (t x) → J x) :=
  Poly (indexed (indexed src)) (fun z : Index₂ n t => key (c z.1.1 z.1.2 z.2))

theorem Positions.read (h : Positions src c) (p : Y → X) {i : (y : Y) → Fin (n (p y))}
    {j : (y : Y) → Fin (t (p y))} (hp : Poly inp (fun y => src (p y)))
    (hi : Poly inp (fun y => unary (i y).val)) (hj : Poly inp (fun y => unary (j y).val)) :
    Poly inp (fun y => key (c (p y) (i y) (j y))) :=
  ((hp.pair hi).pair hj).trans (Poly.reindex h fun y => ⟨⟨p y, i y⟩, j y⟩)

theorem Positions.lift (h : Positions src c) (p : Y → X) (hp : Poly inp (fun y => src (p y))) :
    Positions inp (fun y => c (p y)) := by
  have w := Poly.refl (indexed (indexed inp) : Index₂ (n ∘ p) (t ∘ p) → Bits)
  let q := fun z : Index₂ (n ∘ p) (t ∘ p) => z.1.1
  exact h.read (p ∘ q) (w.left.left.trans (hp.reindex q))
    w.left.right w.right

variable [∀ x, DecidableEq (J x)]

private theorem privateCells {s : (x : X) → Finset (Fin (n x))}
    (hf : Cells src F) (hg : Cells src G) (hc : Positions src c) (hd : Positions src d)
    (hs : Poly src (fun x => mask (s x))) :
    Cells src (fun x => Private.matrix (F x) (G x) (c x) (d x) (s x)) := by
  let B := fun x => J x × J x × J x
  apply sumQuery
  · let A := fun x => I x × J x × J x
    let input := (query (query src) : Q₂ A B → Bits)
    have h := Poly.refl input
    have r := h.right
    have u := h.left.right
    have a := testEq u.right.left r.right.left
    have b := testEq u.right.right r.right.right
    have v := hf.read (fun z : Q₂ A B => z.1.1) h.left.left r.left u.left
    apply ((a.and b).intIte v (Poly.constant input (enc 0))).congr (fun _ => rfl)
    rintro ⟨⟨x, u, v, w⟩, i, j, k⟩
    simp [Private.matrix]
  apply sumQuery
  · let A := fun x => J x × I x × J x
    let input := (query (query src) : Q₂ A B → Bits)
    have h := Poly.refl input
    have r := h.right
    have u := h.left.right
    have a := testEq u.left r.left
    have b := testEq u.right.right r.right.right
    have v := hg.read (fun z : Q₂ A B => z.1.1) h.left.left r.right.left u.right.left
    apply ((a.and b).intIte v (Poly.constant input (enc 0))).congr (fun _ => rfl)
    rintro ⟨⟨x, u, v, w⟩, i, j, k⟩
    simp [Private.matrix]
  apply sumQuery
  · let A := fun x => J x × J x × I x
    let input := (query (query src) : Q₂ A B → Bits)
    have h := Poly.refl input
    have r := h.right
    have u := h.left.right
    have a := testEq u.left r.left
    have b := testEq u.right.left r.right.left
    have v := hf.read (fun z : Q₂ A B => z.1.1) h.left.left r.right.right u.right.right
    apply ((a.and b).intIte v (Poly.constant input (enc 0))).congr (fun _ => rfl)
    rintro ⟨⟨x, u, v, w⟩, i, j, k⟩
    simp [Private.matrix]
  · let A := fun x => Fin (n x) × Fin (t x) × Fin (t x) × Fin (t x)
    let input := (query (query src) : Q₂ A B → Bits)
    let p := fun z : Q₂ A B => z.1.1
    have h := Poly.refl input
    have r := h.right
    have u := h.left.right
    have w := h.left.left
    have a := testEq u.left (hc.read p w r.left r.right.left)
    have b := testEq u.right.left (hc.read p w r.left r.right.right.left)
    have e := testEq u.right.right (hd.read p w r.left r.right.right.right)
    have g := (w.trans (hs.reindex p)).maskMem r.left
    have ok := g.and (a.and (b.and e))
    apply (ok.intIte (Poly.constant input (enc 1)) (Poly.constant input (enc 0))).congr
      (fun _ => rfl)
    rintro ⟨⟨x, u, v, w⟩, i, j, k, l⟩
    simp [Private.matrix, p]

variable [∀ x, Fintype (J x)]

theorem keepMatrix (hi : Listed src I) (hj : Listed src J)
    (hn : Poly src (fun x => unary (n x))) (ht : Poly src (fun x => unary (t x)))
    (hf : Cells src F) (hg : Cells src G) (hc : Positions src c) (hd : Positions src d) :
    Poly src (fun x => mask (Private.keepMatrix (F x) (G x) (c x) (d x))) := by
  let nt := Listed.fin hn
  let tt := Listed.fin ht
  have cols := hj.prod (hj.prod hj)
  have rows := (hi.prod (hj.prod hj)).sum ((hj.prod (hi.prod hj)).sum
    ((hj.prod (hj.prod hi)).sum (nt.prod (tt.prod (tt.prod tt)))))
  have all := (privateCells hf hg hc hd hn.maskUniv).rank rows cols
  apply hn.tabulate
  let p := fun z : Index n => z.1
  have w := Poly.refl (indexed (n := n) src)
  have but : Poly (indexed src) (fun z : Index n => mask (Finset.univ.erase z.2)) := by
    have one := hn.maskEmpty.underIndex.maskInsert (i := fun z : Index n => z.2) w.right
    simpa [Finset.sdiff_singleton_eq_erase] using hn.maskUniv.underIndex.maskDiff one
  have other := (privateCells (hf.lift p w.left) (hg.lift p w.left)
    (hc.lift p w.left) (hd.lift p w.left) but).rank (rows.lift p w.left) (cols.lift p w.left)
  have gain := all.underIndex.sub other
  have lhs := (ht.mul ht).mul ht
  have rhs := (Poly.constant _ (unary 2)).mul gain
  apply (lhs.underIndex.succ.le rhs).congr (fun _ => rfl)
  intro z
  simp [Private.keepMatrix, p, pow_succ]

end OCT.Stack.RankIndex
