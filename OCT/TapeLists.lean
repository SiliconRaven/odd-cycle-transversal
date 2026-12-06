import OCT.TapeMatrix
import Mathlib.Data.List.Dedup

/-! Encoded lists of words. Concatenating records adds their lengths. -/
namespace OCT.Stack


def words : List Bits → Bits
  | [] => []
  | a :: l => pack a (words l)

@[simp] theorem words_append (l r : List Bits) :
    words (l ++ r) = words l ++ words r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [words, ih, pack, List.append_assoc]

theorem length_le_words (l : List Bits) : l.length ≤ (words l).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih => simp only [List.length_cons, words, pack_length]; omega

theorem words_drop_le (l : List Bits) (n : ℕ) : (words (l.drop n)).length ≤ (words l).length := by
  have h := congrArg (fun xs => (words xs).length) (List.take_append_drop n l)
  rw [words_append, List.length_append] at h
  omega

private theorem words_head (l : List Bits) :
    (words l).head?.isSome = !l.isEmpty := by
  cases l with
  | nil => rfl
  | cons a l => cases a <;> simp [words]

variable {X : Type} {src a b : X → Bits} {l : X → List Bits} {i : X → ℕ}

theorem Poly.consWord (ha : Poly src a) (hl : Poly src (fun x => words (l x))) :
    Poly src (fun x => words (a x :: l x)) := ha.pair hl

theorem Poly.appendWords {r : X → List Bits} (hl : Poly src (fun x => words (l x)))
    (hr : Poly src (fun x => words (r x))) :
    Poly src (fun x => words (l x ++ r x)) := by
  simpa only [words_append] using hl.append hr

private theorem unpackWords (hl : Poly src (fun x => words (l x))) :
    Poly src (fun x => pack ((l x).head?.getD []) (words (l x).tail)) := by
  apply (Poly.chooseWord Option.isSome hl hl (Poly.constant src (pack [] []))).congr (fun _ => rfl)
  intro x
  simp only [words_head]
  cases l x <;> rfl

theorem Poly.dropWords (hl : Poly src (fun x => words (l x)))
    (hi : Poly src (fun x => unary (i x))) :
    Poly src (fun x => words ((l x).drop (i x))) := by
  let F := fun x k => words ((l x).drop k)
  obtain ⟨d, hd⟩ := hl.size
  apply Poly.iterate (F := F) (d := d) (hi.pair hl)
  · have h := Poly.refl (fun z : LoopIndex i => F z.val.1 z.val.2)
    simpa only [F, List.tail_drop] using (unpackWords h).right
  · intro x k _
    exact (words_drop_le _ _).trans ((Nat.le_add_right _ 2).trans (hd x))

theorem Poly.getWord (hl : Poly src (fun x => words (l x))) (hi : Poly src (fun x => unary (i x))) :
    Poly src (fun x => (l x).getD (i x) []) := by
  simpa only [List.getD_eq_getElem?_getD, List.head?_drop] using (unpackWords (hl.dropWords hi)).left

theorem Poly.lenWords (hl : Poly src (fun x => words (l x))) :
    Poly src (fun x => unary (l x).length) := by
  let n := fun x => (words (l x)).length
  let F := fun x k => unary (min k (l x).length)
  let input := fun z : LoopIndex n => pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2)
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    have rest := (h.left.left.trans (hl.reindex (fun z : LoopIndex n => z.val.1))).dropWords h.left.right
    apply (Poly.chooseWord Option.isSome rest h.right.succ h.right).congr (fun _ => rfl)
    intro z
    simp only [words_head, F]
    split
    · rename_i e
      simp at e
      congr 1; omega
    · rename_i e
      simp at e
      congr 1; omega
  obtain ⟨d, hd⟩ := hl.size
  have size : ∀ x k, k < n x → (F x k).length ≤ ((src x).length+2)^d := by
    intro x k hk
    specialize hd x
    simp only [F, unary, List.length_replicate]
    dsimp [n] at hk hd
    omega
  have init : Poly src (fun x => F x 0) := by
    simpa [F, unary] using Poly.constant src []
  have h := Poly.ascend (F := F) hl.length init step size
  simpa only [F, n, min_eq_right (length_le_words _)] using h

/-- Steps can inspect the input, the encoded accumulator, and one element. -/
abbrev Element (l : X → List Bits) := {z : X × Bits // z.2 ∈ l z.1}

theorem Poly.foldWords {A : Type} {enc : A → Bits} {start : X → A} {step : X → A → Bits → A}
    (hl : Poly src (fun x => words (l x))) (init : Poly src (fun x => enc (start x)))
    (update : Poly (fun z : Element l × A => pack (pack (src z.1.val.1) z.1.val.2) (enc z.2))
      (fun z => enc (step z.1.val.1 z.2 z.1.val.2)))
    {d : ℕ} (size : ∀ x k, k < (l x).length →
      (enc (((l x).take k).foldl (step x) (start x))).length ≤ ((src x).length+2)^d) :
    Poly src (fun x => enc ((l x).foldl (step x) (start x))) := by
  let n := fun x => (l x).length
  let acc := fun x k => ((l x).take k).foldl (step x) (start x)
  let F := fun x k => enc (acc x k)
  let input := fun z : LoopIndex n => pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2)
  have advance : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    let index : LoopIndex n → Element l × A := fun z =>
      (⟨(z.val.1, (l z.val.1)[z.val.2]'z.property), List.getElem_mem _⟩, acc z.val.1 z.val.2)
    have elem := (h.left.left.trans (hl.reindex (fun z : LoopIndex n => z.val.1))).getWord h.left.right
    have inputs := (h.left.left.pair elem).pair h.right
    apply inputs.trans
    apply (update.reindex index).congr
    · intro z
      simp [index, F, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z.property]
    · intro z
      simp only [index, F, acc, List.take_succ_eq_append_getElem z.property, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
  have h := Poly.ascend (F := F) hl.lenWords init advance size
  simpa [F, acc, n] using h

theorem Poly.boolEq {p q : X → Bool}
    (hp : Poly src (fun x => [p x])) (hq : Poly src (fun x => [q x])) :
    Poly src (fun x => [p x == q x]) := by
  apply (hp.ite hq hq.not).congr (fun _ => rfl)
  intro x
  cases p x <;> cases q x <;> rfl

/-- Conjunction over a computed range, with a uniform test for the valid indices. -/
theorem Poly.allIndex {n : X → ℕ} {test : X → ℕ → Bool}
    (hn : Poly src (fun x => unary (n x)))
    (check : Poly (fun z : LoopIndex n => pack (src z.val.1) (unary z.val.2))
      (fun z => [test z.val.1 z.val.2])) :
    Poly src (fun x => [(List.range (n x)).all (test x)]) := by
  let F := fun x k => [(List.range k).all (test x)]
  apply Poly.ascend (F := F) (d := 0) hn (Poly.constant src [true])
  · have h := Poly.refl (fun z : LoopIndex n =>
        pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2))
    simpa [F, List.range_succ] using h.right.and (h.left.trans check)
  · intros; simp [F]

private theorem eqWord_spec (a b : Bits) :
    ((a.length == b.length) &&
      (List.range a.length).all (fun k => a.getD k false == b.getD k false)) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨eqLen, h⟩
    apply List.ext_getElem eqLen
    intro k ha hb
    simpa [List.getD_eq_getElem?_getD, ha, hb] using h k ha
  · rintro rfl
    simp

theorem Poly.eqWord (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => [a x == b x]) := by
  let n := fun x => (a x).length
  let test := fun x k => (a x).getD k false == (b x).getD k false
  let proj := fun z : LoopIndex n => z.val.1
  have h := Poly.refl (fun z : LoopIndex n => pack (src (proj z)) (unary z.val.2))
  have bitA := (h.left.trans (ha.reindex proj)).getD h.right
  have bitB := (h.left.trans (hb.reindex proj)).getD h.right
  have hbits := ha.length.allIndex (test := test) (bitA.boolEq bitB)
  simpa only [test, eqWord_spec] using (ha.length.beq hb.length).and hbits

private theorem memWord_spec (l : List Bits) (w : Bits) :
    (!(List.range l.length).all (fun k => !(l.getD k [] == w))) = decide (w ∈ l) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.all_eq_false, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, e⟩
    have h : l[k] = w := by simpa [List.getD_eq_getElem?_getD, hk] using e
    rw [← h]
    exact List.getElem_mem _
  · intro hw
    obtain ⟨k, hk, eq⟩ := List.getElem_of_mem hw
    exact ⟨k, hk, by simp [List.getD_eq_getElem?_getD, hk, eq]⟩

theorem Poly.memWord (ha : Poly src a) (hl : Poly src (fun x => words (l x))) :
    Poly src (fun x => [decide (a x ∈ l x)]) := by
  let n := fun x => (l x).length
  let test := fun x k => !((l x).getD k [] == a x)
  let proj := fun z : LoopIndex n => z.val.1
  have h := Poly.refl (fun z : LoopIndex n => pack (src (proj z)) (unary z.val.2))
  have item := (h.left.trans (hl.reindex proj)).getWord h.right
  have different := (item.eqWord (h.left.trans (ha.reindex proj))).not
  simpa only [test, memWord_spec] using (hl.lenWords.allIndex (test := test) different).not

theorem words_length_le (l : List Bits) (b : ℕ) (h : ∀ a ∈ l, a.length ≤ b) :
    (words l).length ≤ l.length * (2*b+1) := by
  induction l with
  | nil => simp [words]
  | cons a l ih =>
    have ha := h a (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [words, pack_length, List.length_cons, Nat.succ_mul l.length]; omega

private theorem words_eq_flatten (l : List Bits) :
    words l = (l.map (fun a => pack a [])).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [words, pack, ih, List.append_assoc]

theorem Poly.ofFnWords {n : X → ℕ} {f : (x : X) → Fin (n x) → Bits}
    (count : Poly src (fun x => unary (n x)))
    (word : Poly (indexed src) (fun z : Index n => f z.1 z.2)) :
    Poly src (fun x => words (List.ofFn (f x))) := by
  have record := word.pair (Poly.constant _ [])
  simpa [words_eq_flatten, List.map_ofFn, Function.comp_def] using
    count.flatten (f := fun x i => pack (f x i) []) record

/-- Emit a word per list entry, concatenating the results without separators. -/
theorem Poly.emitWords {f : X → Bits → Bits} (hl : Poly src (fun x => words (l x)))
    (emit : Poly (fun z : Element l => pack (src z.val.1) z.val.2)
      (fun z => f z.val.1 z.val.2)) :
    Poly src (fun x => (l x).flatMap (f x)) := by
  let n := fun x => (l x).length
  let g := fun (x : X) (i : Fin (n x)) => f x (l x)[i.val]
  let el := fun z : Index n => (⟨(z.1, (l z.1)[z.2.val]), List.getElem_mem _⟩ : Element l)
  have item : Poly (indexed src) (fun z : Index n => g z.1 z.2) := by
    have h := Poly.refl (indexed (n := n) src)
    have b := (h.left.trans (hl.reindex (fun z : Index n => z.1))).getWord h.right
    apply (h.left.pair b).trans
    apply (emit.reindex el).congr _ (fun _ => rfl)
    intro z
    simp [el, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z.2.isLt]
  apply (hl.lenWords.flatten (f := g) item).congr (fun _ => rfl)
  intro x
  change (List.ofFn (g x)).flatten = ((l x).map (f x)).flatten
  congr 1
  apply List.ext_getElem (by simp [n])
  intros
  simp [g]

theorem Poly.flatMapWords {f : X → Bits → List Bits} (hl : Poly src (fun x => words (l x)))
    (emit : Poly (fun z : Element l => pack (src z.val.1) z.val.2)
      (fun z => words (f z.val.1 z.val.2))) :
    Poly src (fun x => words ((l x).flatMap (f x))) := by
  apply (hl.emitWords (f := fun x b => words (f x b)) emit).congr (fun _ => rfl)
  intro x
  induction l x with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Poly.mapWords {f : X → Bits → Bits} (hl : Poly src (fun x => words (l x)))
    (mapOne : Poly (fun z : Element l => pack (src z.val.1) z.val.2)
      (fun z => f z.val.1 z.val.2)) :
    Poly src (fun x => words ((l x).map (f x))) := by
  have one := mapOne.pair (Poly.constant _ [])
  apply (hl.flatMapWords (f := fun x b => [f x b]) one).congr (fun _ => rfl)
  intro x
  congr 1
  induction l x with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Poly.filterWords {p : X → Bits → Bool} (hl : Poly src (fun x => words (l x)))
    (test : Poly (fun z : Element l => pack (src z.val.1) z.val.2)
      (fun z => [p z.val.1 z.val.2])) :
    Poly src (fun x => words ((l x).filter (p x))) := by
  let input := fun z : Element l => pack (src z.val.1) z.val.2
  let f := fun x b => if p x b then [b] else []
  have emit : Poly input (fun z => words (f z.val.1 z.val.2)) := by
    have empty := Poly.constant input []
    have one := (Poly.refl input).right.pair empty
    apply (test.ite one empty).congr (fun _ => rfl)
    intro z
    simp only [f]
    split <;> rfl
  apply (hl.flatMapWords (f := f) emit).congr (fun _ => rfl)
  intro x
  congr 1
  induction l x with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih]
    cases e : p x a <;> simp [f, e]

theorem words_sublist_le {l r : List Bits} (h : l.Sublist r) :
    (words l).length ≤ (words r).length := by
  induction h <;> simp_all [words]; omega

/-- Scanning backwards keeps the last occurrence, as in List.dedup. -/
theorem Poly.dedupWords (hl : Poly src (fun x => words (l x))) :
    Poly src (fun x => words (l x).dedup) := by
  let n := fun x => (l x).length
  let F := fun x k => words ((l x).drop k).dedup
  let input := fun z : LoopIndex n => pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 (z.val.2+1))
  have step : Poly input (fun z => F z.val.1 z.val.2) := by
    have h := Poly.refl input
    have item := (h.left.left.trans (hl.reindex (fun z : LoopIndex n => z.val.1))).getWord h.left.right
    have choose := (item.memWord h.right).ite h.right (item.consWord h.right)
    apply choose.congr (fun _ => rfl)
    intro z
    simp only [F, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z.property,
      Option.getD_some, List.drop_eq_getElem_cons z.property, List.dedup_cons, List.mem_dedup,
      decide_eq_true_eq]
    split <;> rfl
  obtain ⟨d, hd⟩ := hl.size
  have size : ∀ x k, k ≤ n x → (F x k).length ≤ ((src x).length+2)^d := by
    intro x k _
    exact (words_sublist_le (List.dedup_sublist _)).trans
      ((words_drop_le _ _).trans ((Nat.le_add_right _ 2).trans (hd x)))
  have init : Poly src (fun x => F x (n x)) := by
    simpa [F, n, words] using Poly.constant src []
  exact Poly.descend (F := F) hl.lenWords init step size

end OCT.Stack
