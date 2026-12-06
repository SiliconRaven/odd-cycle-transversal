import OCT.TapeLookup

/-! Lift list operations to records whose types and encodings vary with the input. -/
namespace OCT.Stack

variable {X : Type} {src : X → Bits} {A B : X → Type} {n : X → ℕ}

abbrev Record (l : (x : X) → List (A x)) := (x : X) × {a : A x // a ∈ l x}

theorem Poly.flattenWords {f : (x : X) → Fin (n x) → List Bits}
    (count : Poly src (fun x => unary (n x)))
    (chunk : Poly (indexed src) (fun z : Index n => words (f z.1 z.2))) :
    Poly src (fun x => words ((List.ofFn (f x)).flatten)) := by
  have app (l : List (List Bits)) : words l.flatten = (l.map words).flatten := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa [app, List.map_ofFn, Function.comp_def] using
    count.flatten (f := fun x i => words (f x i)) chunk

variable {l : (x : X) → List (A x)} {enc : (x : X) → A x → Bits} {out : (x : X) → B x → Bits}

theorem Poly.getRecord {i : (x : X) → Fin (l x).length}
    (hl : Poly src (fun x => words ((l x).map (enc x)))) (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => enc x ((l x).get (i x))) := by
  apply (hl.getWord hi).congr (fun _ => rfl)
  intro x
  simp [List.getD_eq_getElem?_getD, (i x).isLt]

theorem Poly.flatMapRecords {f : (x : X) → A x → List Bits}
    (hl : Poly src (fun x => words ((l x).map (enc x))))
    (body : Poly (fun z : Record l => pack (src z.1) (enc z.1 z.2.val))
      (fun z => words (f z.1 z.2.val))) :
    Poly src (fun x => words ((l x).flatMap (f x))) := by
  let n := fun x => (l x).length
  let proj := fun z : Index n => z.1
  let ix := fun z : Index n => (⟨z.1, ⟨(l z.1).get z.2, List.get_mem _ _⟩⟩ : Record l)
  have h := Poly.refl (indexed (n := n) src)
  have item := (h.left.trans (hl.reindex proj)).getRecord (i := fun z => z.2) h.right
  have chunk := (h.left.pair item).trans (body.reindex ix)
  have count : Poly src (fun x => unary (n x)) := by simpa [n] using hl.lenWords
  apply (count.flattenWords (f := fun x i => f x ((l x).get i)) chunk).congr (fun _ => rfl)
  intro x
  change words (List.ofFn ((f x) ∘ (l x).get)).flatten = words ((l x).map (f x)).flatten
  rw [← List.map_ofFn, List.ofFn_get]

theorem Poly.mapRecords {f : (x : X) → A x → Bits}
    (hl : Poly src (fun x => words ((l x).map (enc x))))
    (body : Poly (fun z : Record l => pack (src z.1) (enc z.1 z.2.val))
      (fun z => f z.1 z.2.val)) :
    Poly src (fun x => words ((l x).map (f x))) := by
  have one := body.pair (Poly.constant _ [])
  apply (hl.flatMapRecords (f := fun x a => [f x a]) one).congr (fun _ => rfl)
  intro x
  congr 1
  induction l x with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Poly.filterRecords {p : (x : X) → A x → Bool}
    (hl : Poly src (fun x => words ((l x).map (enc x))))
    (body : Poly (fun z : Record l => pack (src z.1) (enc z.1 z.2.val))
      (fun z => [p z.1 z.2.val])) :
    Poly src (fun x => words (((l x).filter (p x)).map (enc x))) := by
  let input := fun z : Record l => pack (src z.1) (enc z.1 z.2.val)
  let f := fun x a => if p x a then [enc x a] else []
  have emit : Poly input (fun z => words (f z.1 z.2.val)) := by
    have empty := Poly.constant input []
    have one := (Poly.refl input).right.pair empty
    apply (body.ite one empty).congr (fun _ => rfl)
    intro z
    simp only [f]
    split <;> rfl
  apply (hl.flatMapRecords (f := f) emit).congr (fun _ => rfl)
  intro x
  congr 1
  induction l x with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih]
    cases e : p x a <;> simp [f, e]

end OCT.Stack
