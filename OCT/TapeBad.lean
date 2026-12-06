import OCT.TapeBall
import OCT.TapeLabels

/-! Forbidden colour pairs, including conflicting incidences of a
single boundary vertex. All tests use numbered component tables. -/

namespace OCT.Stack

variable {X : Type} {src : X → Bits}

private theorem relBits {a b : X → Bool} (f : Bool → Bool → Bool)
    (h : Poly src (fun x => [a x])) (g : Poly src (fun x => [b x])) :
    Poly src (fun x => [f (a x) (b x)]) := by
  let c (i j : Bool) := Poly.constant src [f i j]
  refine (h.ite (g.ite (c true true) (c true false))
    (g.ite (c false true) (c false false))).congr (fun _ => rfl) ?_
  intro x
  cases a x <;> cases b x <;> rfl

private theorem incidences {m n : X → Nat}
    (a b : Bool) (i j : (x : X) → Fin (m x))
    (base : (x : X) → Fin (n x) → Bool)
    (cross : (x : X) → Fin (m x) → Fin (n x) → Bool)
    (comp : (x : X) → Fin (n x) → Fin (n x) → Bool)
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val))
    (hb : Poly src (fun x => List.ofFn (base x))) (hx : Poly src (fun x => matrix (cross x)))
    (hc : Poly src (fun x => matrix (comp x))) :
    Poly src (fun x => [decide (∃ v z, cross x (i x) v = true ∧ cross x (j x) z = true ∧
      comp x v z = true ∧ (a == base x v) ≠ (b == base x z))]) := by
  let p x v z := cross x (i x) v && (cross x (j x) z &&
    (comp x v z && decide ((a == base x v) ≠ (b == base x z))))
  have hn : Poly src (fun x => unary (n x)) := by simpa only [List.length_ofFn] using hb.length
  let input : Index₂ n n → Bits := indexed (indexed src)
  have hv : Poly input (fun t => unary t.1.2.val) := Poly.index.underIndex
  have hz : Poly input (fun t => unary t.2.val) := Poly.index
  have u : Poly input (fun t => unary (i t.1.1).val) := hi.underIndex.underIndex
  have w : Poly input (fun t => unary (j t.1.1).val) := hj.underIndex.underIndex
  have size : Poly input (fun t => unary (n t.1.1)) := hn.underIndex.underIndex
  have e : Poly input (fun t => matrix (cross t.1.1)) := hx.underIndex.underIndex
  have c : Poly input (fun t => matrix (comp t.1.1)) := hc.underIndex.underIndex
  have col : Poly input (fun t => List.ofFn (base t.1.1)) := hb.underIndex.underIndex
  have cell : Poly input (fun t => [p t.1.1 t.1.2 t.2]) :=
    (e.getCell size u hv).and ((e.getCell size w hz).and ((c.getCell size hv hz).and
      (relBits (fun y z => decide ((a == y) ≠ (b == z))) (col.getBit hv) (col.getBit hz))))
  have q := hn.anyFin (p := fun x v => decide (∃ z, p x v z = true))
    (hn.underIndex.anyFin (p := fun t : Index n => p t.1 t.2) cell)
  simpa only [p, Bool.and_eq_true, decide_eq_true_iff] using q

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : ∀ x, Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Network.Enumerates (G x))

theorem Poly.badPair (a b : Bool) (i j : (x : X) → Fin (Fintype.card (W x)))
    (h : Poly src (fun x => Parts.fullCode (G x) (hg x)))
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => [CNF.bad (G x) ((Parts.boundaryEnum (G x) (hg x) (i x), a),
      (Parts.boundaryEnum (G x) (hg x) (j x), b))]) := by
  let w x := Parts.boundaryEnum (G x) (hg x)
  let v x := Parts.interiorEnum (G x) (hg x)
  have inside := (h.left.getCell h.right.left hi hj).and (Poly.constant _ [decide (a = b)])
  have inc := incidences a b i j
    (fun x t => (G x).base (v x t))
    (fun x s t => decide ((G x).cross (w x s) (v x t)))
    (fun x s t => decide (v x t ∈ CNF.component (G x) (v x s)))
    hi hj h.right.right.left h.right.right.right.right (Poly.component G hg h)
  refine (inside.or inc).congr (fun _ => rfl) ?_
  intro x
  have all (t : H x) : t ∈ (G x).h := by simp [← List.mem_toFinset,(hg x).htotal]
  apply congrArg (fun p => [p])
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.bad, List.any_eq_true, all, true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
  apply or_congr_right
  constructor
  · rintro ⟨s,t,hh⟩; exact ⟨v x s,v x t,hh⟩
  · rintro ⟨s,t,hh⟩
    obtain ⟨s,rfl⟩ := (v x).surjective s
    obtain ⟨t,rfl⟩ := (v x).surjective t
    exact ⟨s,t,hh⟩

end OCT.Stack
