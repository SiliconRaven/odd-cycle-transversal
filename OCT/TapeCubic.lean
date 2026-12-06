import OCT.EssentialCode
import OCT.CubicMatrix
import OCT.TapeFold
import OCT.TapePrivate

/-! Uniform stack implementation of the cubic shortlist. -/
namespace OCT.Cubic
open Essential Stack RankIndex

variable {X : Type} {src : X → Bits} {n : X → ℕ}
    {E : (x : X) → Closure.Table (n x)} {S : (x : X) → Finset (Fin (n x))}

private theorem polyGrid (h : Poly src (fun x => unary (n x))) :
    Poly src (fun x => unary (grid (n x))) := (h.add h).add h

private theorem polyScale (h : Poly src (fun x => unary (n x))) :
    Poly src (fun x => unary (scale (n x))) :=
  ((Poly.constant src (unary 16)).mul h.succ).mul
    ((h.add h).mul ((Poly.constant src (unary 2)).mul (polyGrid h))).succ

private abbrev W (n : ℕ) := U n ⊕ Fin n
private abbrev base {m : ℕ} (u : U m) : Fin m := Sum.elim id id u

private theorem polyBase {v : (x : X) → U (n x)} (hv : Poly src (fun x => key (v x))) :
    Poly src (fun x => unary (base (v x)).val) := by
  apply hv.right.congr (fun _ => rfl)
  intro x
  cases v x <;> rfl

private theorem polyRow {v : (x : X) → U (n x)} (hn : Poly src (fun x => unary (n x)))
    (hv : Poly src (fun x => key (v x))) :
    Poly src (fun x => unary (row (n x) (v x)).val) := by
  have i := polyBase hv
  apply (hv.left.ite i (hn.add i)).congr (fun _ => rfl)
  intro x
  cases v x <;> rfl

private theorem polyCols (hn : Poly src (fun x => unary (n x))) :
    Poly (query src) (fun z : Σ x, W (n x) => unary (cols (n z.1) z.2).val) := by
  apply sumQuery
  · have h := Poly.refl (query src : (Σ x, U (n x)) → Bits)
    exact polyRow (h.left.trans (hn.reindex Sigma.fst)) h.right
  · have h := Poly.refl (query src : (Σ x, Fin (n x)) → Bits)
    exact (h.left.trans ((hn.add hn).reindex Sigma.fst)).add h.right

private theorem polyPattern {v : (x : X) → U (n x)}
    (hn : Poly src (fun x => unary (n x))) (he : Poly src (fun x => matrix (Closure.read (E x))))
    (hv : Poly src (fun x => key (v x))) :
    Poly (query src) (fun z : Σ x, W (n x) => [decide (pattern (E z.1) (v z.1) z.2)]) := by
  apply sumQuery
  · have h := Poly.refl (query src : (Σ x, U (n x)) → Bits)
    have u := h.left.trans (hv.reindex Sigma.fst)
    have diag := testEq h.right u
    have adj := (h.left.trans (he.reindex Sigma.fst)).getCell
      (h.left.trans (hn.reindex Sigma.fst)) (polyBase h.right) (polyBase u)
    apply (diag.or (h.right.left.and adj)).congr (fun _ => rfl)
    rintro ⟨x, j | j⟩ <;> apply congrArg (fun b => [b]) <;> apply Bool.eq_iff_iff.mpr <;>
      simp [pattern, base]
  · have h := Poly.refl (query src : (Σ x, Fin (n x)) → Bits)
    have u := h.left.trans ((polyBase hv).reindex Sigma.fst)
    apply (h.right.beq u).congr (fun _ => rfl)
    intro z
    apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
    simp [pattern, base, Fin.ext_iff]

private abbrev A (m : ℕ) := U m × Fin (Fold.height (grid m) (scale m))
private abbrev B (m : ℕ) := Fin m × Fin (scale m)

private theorem polyMat (hn : Poly src (fun x => unary (n x)))
    (he : Poly src (fun x => matrix (Closure.read (E x))))
    (hs : Poly src (fun x => mask (S x))) : Cells src (fun x => mat (E x) (S x)) := by
  apply sumQuery
  · let Z := Q₂ (fun x => A (n x)) (fun x => J (n x))
    let p := fun z : Z => z.1.1
    let input := (query (query src) : Z → Bits)
    have h := Poly.refl input
    have size := h.left.left.trans (hn.reindex p)
    have edge := h.left.left.trans (he.reindex p)
    have r := h.right
    have c := h.left.right
    let q := fun z : Z => (⟨z, z.1.2.1⟩ : Σ z : Z, W (n (p z)))
    have col := (h.pair c.left).trans ((polyCols size).reindex q)
    have ok := (h.pair c.left).trans ((polyPattern size edge r.left).reindex q)
    have val := (polyGrid size).foldEntry (polyScale size) (polyRow size r.left) r.right col c.right
    apply (ok.intIte val (Poly.constant input (enc 0))).congr (fun _ => rfl)
    intro z
    simp only [p, q, decide_eq_true_eq]
    rfl
  · let Z := Q₂ (fun x => B (n x)) (fun x => J (n x))
    let p := fun z : Z => z.1.1
    let input := (query (query src) : Z → Bits)
    have h := Poly.refl input
    have active := (h.left.left.trans (hs.reindex p)).maskMem h.right.left
    have pos : Poly input (fun z => key ((.inr z.2.1, z.2.2) : J (n (p z)))) :=
      ((Poly.constant input [false]).pair h.right.left).pair h.right.right
    have ok := active.not.and (testEq h.left.right pos)
    apply (ok.intIte (Poly.constant input (enc 1)) (Poly.constant input (enc 0))).congr
      (fun _ => rfl)
    intro z
    change _ = enc ((if z.2.1 ∈ S z.1.1 then 0 else
      Pi.single (Sum.inr z.2.1, z.2.2) 1 : J (n z.1.1) → ℤ) z.1.2)
    by_cases e : z.2.1 ∈ S z.1.1 <;> simp [p, e, Pi.single_apply]

/-- One fixed program for the two directions, all orders and all terminal masks. -/
theorem poly : Shortlist.Poly shortlist := by
  have h := Poly.refl Input.code
  have hn := h.right.left.maskWidth
  have hr : Poly Input.code (fun x => matrix (Closure.read (reverse x.E))) := by
    apply hn.matrix hn
    have i := Poly.refl (indexed (indexed Input.code) : Index₂ Input.n Input.n → Bits)
    simpa only [read_reverse] using
      h.left.underIndex.underIndex.getCell hn.underIndex.underIndex i.right i.left.right
  have f := polyMat hn h.left h.right.left
  have g := polyMat hn hr h.right.right
  have a := Listed.fin hn
  have ht := polyScale hn
  have b := Listed.fin ht
  have w := Listed.fin ((polyGrid hn).foldHeight ht)
  have u := a.sum a
  have rows := (u.prod w).sum (a.prod b)
  have col := (u.sum a).prod b
  apply keepMatrix rows col hn ht f g
  · have v := Poly.refl (indexed (indexed Input.code) : Index₂ Input.n (scale ∘ Input.n) → Bits)
    exact ((Poly.constant _ [true]).pair ((Poly.constant _ [false]).pair v.left.right)).pair v.right
  · have v := Poly.refl (indexed (indexed Input.code) : Index₂ Input.n (scale ∘ Input.n) → Bits)
    exact ((Poly.constant _ [true]).pair ((Poly.constant _ [true]).pair v.left.right)).pair v.right

end OCT.Cubic
