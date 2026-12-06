import OCT.TapePolynomial
import OCT.TapeNat
import OCT.TapeBranch
import OCT.Determinant

/-! Bird's recurrence with materialized polynomial matrices. -/
namespace OCT.Stack

open scoped BigOperators
open Determinant (Square spec growth)

private abbrev P := Polynomial ℤ

variable {X : Type} {src : X → Bits} {r c n : X → ℕ}

/-- Row-major table with delimited coefficient, polynomial and row lists. -/
noncomputable def polMatrix {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial ℤ)) : Bits :=
  words (List.ofFn fun i => words (List.ofFn fun j => polyCode (M i j)))

theorem Poly.polMatrix {M : (x : X) → Matrix (Fin (r x)) (Fin (c x)) (Polynomial ℤ)}
    (hr : Poly src (fun x => unary (r x))) (hc : Poly src (fun x => unary (c x)))
    (hm : Poly (indexed (indexed src)) (fun z : Index₂ r c => polyCode (M z.1.1 z.1.2 z.2))) :
    Poly src (fun x => Stack.polMatrix (M x)) :=
  hr.ofFnWords (f := fun x i => words (List.ofFn fun j => polyCode (M x i j)))
    (hc.underIndex.ofFnWords (f := fun z : Index r => fun j => polyCode (M z.1 z.2 j)) hm)

private theorem getWord_ofFn {k : ℕ} (f : Fin k → Bits) (i : Fin k) :
    (List.ofFn f).getD i.val [] = f i := by simp [List.getD_eq_getElem?_getD, i.isLt]

theorem Poly.polCell {M : (x : X) → Matrix (Fin (r x)) (Fin (c x)) (Polynomial ℤ)}
    {i : (x : X) → Fin (r x)} {j : (x : X) → Fin (c x)}
    (hm : Poly src (fun x => Stack.polMatrix (M x)))
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => polyCode (M x (i x) (j x))) := by
  unfold Stack.polMatrix at hm
  have row := hm.getWord hi
  simp only [getWord_ofFn] at row
  simpa only [getWord_ofFn] using row.getWord hj

private theorem word_size {b : Bits} {l : List Bits} (h : b ∈ l) :
    b.length ≤ (words l).length := by
  have := words_sublist_le (List.singleton_sublist.mpr h)
  simp only [words, pack_length] at this
  omega

private theorem cell_size {k : ℕ} (M : Square k P) (i j : Fin k) :
    (polyCode (M i j)).length ≤ (polMatrix M).length := by
  let row := fun i => List.ofFn fun j => polyCode (M i j)
  have h : polyCode (M i j) ∈ row i := List.mem_ofFn.mpr ⟨j, rfl⟩
  have g : words (row i) ∈ List.ofFn (fun i => words (row i)) := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact (word_size h).trans (word_size g)

private def total (k b : ℕ) := k * (2 * (k * (2*b+1)) + 1)

private theorem table_size {k b : ℕ} (M : Square k P)
    (hm : ∀ i j, (polyCode (M i j)).length ≤ b) : (polMatrix M).length ≤ total k b := by
  have aux (f : Fin k → Bits) (d : ℕ) (hf : ∀ i, (f i).length ≤ d) :
      (words (List.ofFn f)).length ≤ k * (2*d+1) := by
    simpa only [List.length_ofFn] using words_length_le (List.ofFn f) d (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hf i)
  exact aux _ _ (fun i => aux _ _ (hm i))

/-- The degree and height of every entry are bounded by the size of the input
table. Each Bird multiplication uses one entry from that initial table. -/
private def birdSize (k b : ℕ) := total k ((k*b+1)*(2*(b+k*growth k b b)+5))

private theorem polySize {b : X → ℕ} (hn : Poly src (fun x => unary (n x)))
    (hb : Poly src (fun x => unary (b x))) :
    Poly src (fun x => unary (birdSize (n x) (b x))) := by
  have two := Poly.constant src (unary 2)
  have five := Poly.constant src (unary 5)
  have grow := ((hb.add (hn.mul hb)).succ).add hn
  have entry := (hn.mul hb).succ.mul ((two.mul (hb.add (hn.mul grow))).add five)
  exact hn.mul (two.mul (hn.mul (two.mul entry).succ)).succ

private noncomputable def term {k : ℕ} (M F : Square k P) (i j l : Fin k) :=
  if i < l then F i l * M l j - F l l * M i j else 0

private theorem step_eq {k : ℕ} (M F : Square k P) (i j : Fin k) :
    BirdDet.Spec.stepEntry M F i j = ∑ l, term M F i j l := by
  rw [← Determinant.entry_val]
  simp only [Determinant.entry, Determinant.Expr.val, term, ← Finset.sum_filter]
  congr 1
  ext l; simp

private theorem det_eq {k : ℕ} (M : Square k P) (h : 0 < k) :
    M.det = if (k - 1) % 2 = 0 then spec M (k - 1) ⟨0, h⟩ ⟨0, h⟩
      else -(spec M (k - 1) ⟨0, h⟩ ⟨0, h⟩) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [OCT.bird_eq_det, BirdDet.Spec.birdDetSpec_succ, neg_one_pow_eq_pow_mod_two]
    by_cases e : m % 2 = 0
    · simp [e, spec]
    · have : m % 2 = 1 := by omega
      simp [this, spec]

private theorem spec_size {k : ℕ} (M : Square k P) {i : ℕ} (hi : i < k) :
    (polMatrix (spec M i)).length ≤ birdSize k (polMatrix M).length := by
  let b := (polMatrix M).length
  have hm (s t) : Minors.Small (M s t) b b :=
    (polyCode_small _).mono (cell_size M s t) (cell_size M s t)
  apply table_size
  intro s t
  have h := Determinant.iterate_small hm hi s t
  exact polyCode_le (h.mono (Nat.mul_le_mul_right b hi)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) b))

variable {M F : (x : X) → Square (n x) (Polynomial ℤ)}

private theorem polyTerm {i j l : (x : X) → Fin (n x)}
    (hm : Poly src (fun x => polMatrix (M x))) (hf : Poly src (fun x => polMatrix (F x)))
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val))
    (hl : Poly src (fun x => unary (l x).val)) :
    Poly src (fun x => polyCode (term (M x) (F x) (i x) (j x) (l x))) := by
  have h₁ := (hf.polCell hi hl).polMul (hm.polCell hl hj)
  have h₂ := (hf.polCell hl hl).polMul (hm.polCell hi hj)
  have h := (hi.succ.le hl).ite (h₁.polSub h₂) (Poly.constant src (polyCode 0))
  apply h.congr (fun _ => rfl)
  intro x
  unfold term
  by_cases e : (i x).val < (l x).val <;> simp [Fin.lt_def, e]

private theorem polyEntry {i j : (x : X) → Fin (n x)}
    (hn : Poly src (fun x => unary (n x)))
    (hm : Poly src (fun x => polMatrix (M x))) (hf : Poly src (fun x => polMatrix (F x)))
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => polyCode (BirdDet.Spec.stepEntry (M x) (F x) (i x) (j x))) := by
  simp only [step_eq]
  apply hn.polSum (f := fun x l => term (M x) (F x) (i x) (j x) l)
  exact polyTerm hm.underIndex hf.underIndex hi.underIndex hj.underIndex Poly.index

private theorem polyStep (hn : Poly src (fun x => unary (n x)))
    (hm : Poly src (fun x => polMatrix (M x))) (hf : Poly src (fun x => polMatrix (F x))) :
    Poly src (fun x => polMatrix (BirdDet.Spec.stepEntry (M x) (F x))) := by
  apply hn.polMatrix hn
  exact polyEntry hn.underIndex.underIndex hm.underIndex.underIndex hf.underIndex.underIndex
    Poly.index.underIndex Poly.index

private theorem polySpec (hn : Poly src (fun x => unary (n x)))
    (hm : Poly src (fun x => polMatrix (M x))) :
    Poly src (fun x => polMatrix (spec (M x) (n x - 1))) := by
  obtain ⟨d, hd⟩ := (polySize hn hm.length).size
  let B := fun x t => polMatrix (spec (M x) t)
  let count := fun x => n x - 1
  apply hn.pred.ascend (F := B) (d := d)
  · exact hm
  · let x := fun z : LoopIndex count => z.val.1
    let input := fun z : LoopIndex count =>
      pack (pack (src (x z)) (unary z.val.2)) (B (x z) z.val.2)
    have h := Poly.refl input
    have go := polyStep (h.left.left.trans (hn.reindex x))
      (h.left.left.trans (hm.reindex x)) h.right
    simpa only [B, Determinant.spec_step] using go
  · intro x i hi
    have h := hd x
    simp only [unary, List.length_replicate] at h
    exact (spec_size (M x) (by omega)).trans (Nat.le_trans (Nat.le_add_right _ 2) h)

private theorem polyNonemptyDet (hn : Poly src (fun x => unary (n x)))
    (hm : Poly src (fun x => polMatrix (M x))) (pos : ∀ x, 0 < n x) :
    Poly src (fun x => polyCode (M x).det) := by
  let i := fun x => (⟨0, pos x⟩ : Fin (n x))
  have hi : Poly src (fun x => unary (i x).val) := Poly.constant src []
  have cell := (polySpec hn hm).polCell hi hi
  have two := Poly.constant src (unary 2)
  have even := ((hn.pred.div two).mul two).beq hn.pred
  apply (even.ite cell cell.polNeg).congr (fun _ => rfl)
  intro x
  rw [det_eq (M x) (pos x)]
  have e : (n x - 1) / 2 * 2 = n x - 1 ↔ (n x - 1) % 2 = 0 := by omega
  simp only [beq_iff_eq, e]
  split <;> rfl

/-- A single fixed program works for all orders, including the empty matrix. -/
theorem Poly.detTable (hn : Poly src (fun x => unary (n x)))
    (hm : Poly src (fun x => Stack.polMatrix (M x))) :
    Poly src (fun x => polyCode (M x).det) := by
  apply ((Poly.constant src (unary 1)).le hn).branch
  · exact polyNonemptyDet (hn.reindex Subtype.val) (hm.reindex Subtype.val)
      (fun x => x.property)
  · apply (Poly.constant _ (polyCode 1)).congr (fun _ => rfl)
    intro x
    have e : n x.val = 0 := by have := x.property; omega
    have : IsEmpty (Fin (n x.val)) := by rw [e]; infer_instance
    simp

/-- The row count is recoverable from the table itself. -/
theorem poly_det (M : (x : X) → Square (n x) (Polynomial ℤ)) :
    Poly (fun x => polMatrix (M x)) (fun x => polyCode (M x).det) := by
  have h := Poly.refl (fun x => polMatrix (M x))
  have hn : Poly (fun x => polMatrix (M x)) (fun x => unary (n x)) := by
    simpa only [List.length_ofFn] using h.lenWords
  exact hn.detTable h

theorem Poly.determinant (hn : Poly src (fun x => unary (n x)))
    (hm : Poly (indexed (indexed src)) (fun z : Index₂ n n => polyCode (M z.1.1 z.1.2 z.2))) :
    Poly src (fun x => polyCode (M x).det) :=
  hn.detTable (hn.polMatrix hn hm)

theorem Poly.determinantEquiv {V : X → Type} [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
    (e : (x : X) → Fin (n x) ≃ V x) {A : (x : X) → Matrix (V x) (V x) (Polynomial ℤ)}
    (hn : Poly src (fun x => unary (n x)))
    (hm : Poly (indexed (indexed src))
      (fun z : Index₂ n n => polyCode (A z.1.1 (e z.1.1 z.1.2) (e z.1.1 z.2)))) :
    Poly src (fun x => polyCode (A x).det) := by
  have h := hn.determinant (M := fun x => (A x).submatrix (e x) (e x)) hm
  simpa only [Matrix.det_submatrix_equiv_self] using h

end OCT.Stack
