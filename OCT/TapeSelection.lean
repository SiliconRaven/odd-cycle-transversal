import OCT.Bareiss
import OCT.TapeDeterminant
import OCT.TapeRecords

/-! Column selection by recomputing bordered minors. Previously used rows
and columns give zero determinants, so each round scans the original
rectangle. Ties preserve its order. -/
namespace OCT.Stack
open Function

namespace Pivot

variable {E C H K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Zero denotes an ineligible entry. Positive ranks are minimized. -/
noncomputable def grade (p : Polynomial ℤ) : ℕ :=
  if p = 0 then 0 else p.natTrailingDegree + 1

def rank (f : E → ℕ) (b : Option E) := (b.map f).getD 0

def offer (f : E → ℕ) (a : E) (b : Option E) : Option E :=
  if f a = 0 then b else if rank f b = 0 ∨ f a ≤ rank f b then some a else b

def best (f : E → ℕ) (l : List E) := l.foldr (offer f) none

theorem best_mem {f : E → ℕ} {l : List E} {a : E} (h : best f l = some a) : a ∈ l := by
  induction l with
  | nil => simp [best] at h
  | cons b l ih =>
    change offer f b (best f l) = some a at h
    unfold offer at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    split at h
    · simp [Option.some.inj h]
    · exact List.mem_cons_of_mem _ (ih h)

private theorem best_filter (f : E → ℕ) (l : List E) (g : E → Bool)
    (h : ∀ a, g a = false → f a = 0) : best f (l.filter g) = best f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : g a
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, ih]
      change _ = offer f a (best f l)
      simp [offer, h a ha]
    · simpa [best, ha] using congrArg (offer f a) ih

private theorem best_arg (l : List E) (m : E → Polynomial ℤ)
    {v : Valuation K Γ} {φ : Polynomial ℤ →+* K}
    (inj : Injective φ) (hv : Bareiss.AtZero v φ) :
    best (fun e => grade (m e)) l =
      (l.argmax (fun e => v (φ (m e)))).filter (fun e => decide (m e ≠ 0)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change offer (fun e => grade (m e)) a (best (fun e => grade (m e)) l) = _
    rw [ih, List.argmax_cons]
    cases l.argmax (fun e => v (φ (m e))) with
    | none => by_cases ha : m a = 0 <;> simp [offer, rank, grade, ha, Option.filter]
    | some b =>
      by_cases ha : m a = 0
      · by_cases hb : m b = 0
        · simp [offer, grade, ha, hb, Option.filter]
        have pos : 0 < v (φ (m b)) := v.pos_iff.mpr (by simpa using inj.ne hb)
        simp [offer, grade, ha, hb, pos, Option.filter]
      by_cases hb : m b = 0
      · simp [offer, rank, grade, ha, hb, Option.filter]
      by_cases lt : (m b).natTrailingDegree < (m a).natTrailingDegree
      · simp [offer, rank, grade, ha, hb, (hv _ _ ha hb).mpr lt, not_le.mpr lt, Option.filter]
      · simp [offer, rank, grade, ha, hb, mt (hv _ _ ha hb).mp lt, le_of_not_gt lt, Option.filter]

variable (a : C → H → Polynomial ℤ)

noncomputable def score (xs : List (C × H)) (p : C × H) := grade (Minors.minor a (xs ++ [p]))

private theorem repeated {xs : List (C × H)} {p e : C × H} (hp : p ∈ xs)
    (same : e.1 = p.1 ∨ e.2 = p.2) : score a xs e = 0 := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hp
  let i : Fin (xs ++ [e]).length := ⟨k, by simp; omega⟩
  let j : Fin (xs ++ [e]).length := ⟨xs.length, by simp⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
  have hi : (xs ++ [e]).get i = p := by simp [i, hk, he]
  have hj : (xs ++ [e]).get j = e := by simp [j]
  have hz : Minors.minor a (xs ++ [e]) = 0 := by
    rcases same with h | h
    · apply Matrix.det_zero_of_row_eq hij
      funext u
      simp only [Minors.block, hi, hj, h]
    · apply Matrix.det_zero_of_column_eq hij
      intro u
      simp only [Minors.block, hi, hj, h]
  simp [score, hz, grade]

noncomputable def grow (l xs : List (C × H)) := xs ++ (best (score a xs) l).toList

variable [DecidableEq C] [DecidableEq H]
variable {v : Valuation K Γ} {φ : Polynomial ℤ →+* K}
variable {l₀ xs l : List (C × H)} {c : C → H → K}

private theorem best_reached (st : Minors.Reached v l₀ (fun i j => φ (a i j)) xs l c)
    (ys : List (C × H)) (h : xs ⊆ ys) : best (score a ys) l₀ = best (score a ys) l := by
  induction st with
  | init => rfl
  | @step xs l c p prev hp hn ih =>
    rw [ih (fun e he => h (by simp [he]))]
    symm
    apply best_filter
    intro e he
    apply repeated a (p := p) (h (by simp))
    simpa only [decide_eq_false_iff_not, not_and_or, not_not] using he

theorem iterate_eq (inj : Injective φ) (hv : Bareiss.AtZero v φ) (rect : Minors.Rectangle l₀)
    (st : Minors.Reached v l₀ (fun i j => φ (a i j)) xs l c) (n : ℕ) :
    (((grow a l₀)^[n] xs).map Prod.fst).toFinset =
      (xs.map Prod.fst).toFinset ∪ Selection.pivots v n l c := by
  induction n generalizing xs l c with
  | zero => simp [Selection.pivots]
  | succ n ih =>
    have bestEq : best (score a xs) l₀ =
        (l.argmax (fun e => v (c e.1 e.2))).filter
          (fun e => decide (Minors.minor a (xs ++ [e]) ≠ 0)) := by
      rw [best_reached a st xs (fun _ he => he)]
      unfold score
      rw [best_arg _ _ inj hv]
      simp_rw [Minors.map_minor]
      rw [st.argmax_eq rect]
    rw [Selection.pivots]
    cases hp : l.argmax (fun e => v (c e.1 e.2)) with
    | none =>
      have fixed : grow a l₀ xs = xs := by simp [grow, bestEq, hp]
      simp [iterate_fixed fixed]
    | some p =>
      have hmem : p ∈ l := List.argmax_mem (by rw [hp]; simp)
      have hz := st.zero_iff rect hmem
      rw [← Minors.map_minor, v.zero_iff, map_eq_zero_iff φ inj] at hz
      by_cases hn : v (c p.1 p.2) = 0
      · have fixed : grow a l₀ xs = xs := by simp [grow, bestEq, hp, hz.mpr hn, Option.filter]
        simp [hn, iterate_fixed fixed]
      have next : grow a l₀ xs = xs ++ [p] := by simp [grow, bestEq, hp, mt hz.mp hn, Option.filter]
      rw [iterate_succ_apply, next, ih (st.step hp hn)]
      simp [hn]

end Pivot

noncomputable def pivotList {C H : Type} (a : C → H → Polynomial ℤ) (l : List (C × H)) (n : ℕ) :=
  (Pivot.grow a l)^[n] []

theorem pivotList_eq {C H K Γ : Type} [DecidableEq C] [DecidableEq H]
    [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {φ : Polynomial ℤ →+* K} (inj : Injective φ) (hv : Bareiss.AtZero v φ)
    (a : C → H → Polynomial ℤ) {l : List (C × H)} (rect : Minors.Rectangle l) (n : ℕ) :
    ((pivotList a l n).map Prod.fst).toFinset = Selection.pivots v n l (fun i j => φ (a i j)) := by
  simpa [pivotList] using Pivot.iterate_eq a inj hv rect Minors.Reached.init n

namespace Pivot

/-- Record both the rank and the optional winning label. -/
def record {E : Type} (f : E → ℕ) (key : E → Bits) (b : Option E) :=
  pack (unary (rank f b)) (words (b.toList.map key))

variable {X : Type} {src : X → Bits} {E : X → Type} {l : (x : X) → List (E x)}
  {f : (x : X) → E x → ℕ} {key : (x : X) → E x → Bits}

private theorem offer_poly {a : (x : X) → E x} {b : (x : X) → Option (E x)}
    (ha : Poly src (fun x => record (f x) (key x) (some (a x))))
    (hb : Poly src (fun x => record (f x) (key x) (b x))) :
    Poly src (fun x => record (f x) (key x) (offer (f x) (a x) (b x))) := by
  let zero := Poly.constant src (unary 0)
  have wins := (hb.left.beq zero).or (ha.left.le hb.left)
  apply ((ha.left.beq zero).ite hb (wins.ite ha hb)).congr (fun _ => rfl)
  intro x
  change (if f x (a x) == 0 then _ else
    if rank (f x) (b x) == 0 || decide (f x (a x) ≤ rank (f x) (b x)) then _ else _) = _
  unfold offer
  by_cases h : f x (a x) = 0
  · simp [h]
  by_cases e : rank (f x) (b x) = 0 ∨ f x (a x) ≤ rank (f x) (b x) <;> simp [h, e]

private theorem best_poly
    (count : Poly src (fun x => unary (l x).length))
    (item : Poly (indexed src) (fun z : Index (fun x => (l x).length) =>
      record (f z.1) (key z.1) (some ((l z.1).get z.2)))) :
    Poly src (fun x => words ((best (f x) (l x)).toList.map (key x))) := by
  let n x := (l x).length
  let F x k := record (f x) (key x) (best (f x) ((l x).drop k))
  let ix (z : LoopIndex n) : Index n := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input (z : LoopIndex n) := pack (indexed src (ix z)) (F z.val.1 (z.val.2+1))
  have step : Poly input (fun z => F z.val.1 z.val.2) := by
    have h := Poly.refl input
    have hint := h.left.trans (item.reindex ix)
    apply (offer_poly hint h.right).congr (fun _ => rfl)
    intro z
    unfold F
    rw [List.drop_eq_getElem_cons z.property]
    rfl
  have init : Poly src (fun x => F x (n x)) := by
    simpa [F, n, best, record, rank, words] using Poly.constant src (pack (unary 0) [])
  obtain ⟨a, ha⟩ := ((Poly.refl src).pair count).size
  obtain ⟨b, hb⟩ := item.size
  have size (x : X) (k : ℕ) (_ : k ≤ n x) : (F x k).length ≤ ((src x).length+2)^(a*b) := by
    unfold F
    cases h : best (f x) ((l x).drop k) with
    | none =>
      simp only [record, rank, Option.map_none, Option.getD_none, unary,
        List.replicate_zero, Option.toList_none, List.map_nil, words, pack_length,
        List.length_nil]
      exact Nat.one_le_pow _ _ (by omega)
    | some e =>
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (List.mem_of_mem_drop (best_mem h))
      let z : Index n := ⟨x,⟨i,hi⟩⟩
      have lim : (indexed src z).length+2 ≤ ((src x).length+2)^a := by
        have bound := ha x
        simp only [indexed, z, pack_length, unary, List.length_replicate] at bound ⊢
        omega
      rw [pow_mul, ← eq]
      exact (Nat.le_add_right _ 2).trans ((hb z).trans (Nat.pow_le_pow_left lim b))
  have run := count.descend init step size
  exact run.right

end Pivot

namespace Pivot
variable {X : Type} {C H : X → Type}
  {l xs : (x : X) → List (C x × H x)} {a : (x : X) → C x → H x → Polynomial ℤ}
  {key : (x : X) → C x × H x → Bits} {src : X → Bits}

abbrev Query (l : (x : X) → List (C x × H x)) :=
  (x : X) × {p : C x × H x // p ∈ l x} × {q : C x × H x // q ∈ l x}

/-- An entry query takes an input followed by two encoded labels from
the rectangle. The first specifies a column, the second a row. -/
def Lookup (src : X → Bits) (l : (x : X) → List (C x × H x))
    (key : (x : X) → C x × H x → Bits) (a : (x : X) → C x → H x → Polynomial ℤ) :=
  Poly (fun z : Query l => pack (src z.1) (pack (key z.1 z.2.1.val) (key z.1 z.2.2.val)))
    (fun z => polyCode (a z.1 z.2.1.val.1 z.2.2.val.2))

theorem Lookup.lift {Y : Type} {input : Y → Bits} (entry : Lookup src l key a)
    (π : Y → X) (base : Poly input (fun y => src (π y))) :
    Lookup input (fun y => l (π y)) (fun y => key (π y)) (fun y => a (π y)) := by
  let proj := fun z : Query (fun y => l (π y)) => (⟨π z.1, z.2⟩ : Query l)
  let h := Poly.refl (fun z : Query (fun y => l (π y)) =>
    pack (input z.1) (pack (key (π z.1) z.2.1.val) (key (π z.1) z.2.2.val)))
  exact ((h.left.trans (base.reindex Sigma.fst)).pair h.right).trans (entry.reindex proj)

theorem Lookup.minor (entry : Lookup src l key a)
    (selected : Poly src (fun x => words ((xs x).map (key x)))) (sub : ∀ x, xs x ⊆ l x) :
    Poly src (fun x => polyCode (Minors.minor (a x) (xs x))) := by
  let n x := (xs x).length
  have count : Poly src (fun x => unary (n x)) := by
    simpa only [List.length_map] using selected.lenWords
  apply count.determinant (M := fun x => Minors.block (a x) (xs x))
  let π := fun z : Index₂ n n => z.1.1
  let q : Index₂ n n → Query l := fun z =>
    ⟨π z, ⟨(xs (π z)).get z.1.2, sub _ (List.get_mem _ _)⟩,
      ⟨(xs (π z)).get z.2, sub _ (List.get_mem _ _)⟩⟩
  have h := Poly.refl (fun z : Index₂ n n => indexed (indexed src) z)
  have hx := h.left.left.trans (selected.reindex π)
  have c := Poly.getRecord (i := fun z : Index₂ n n => z.1.2) hx h.left.right
  have r := Poly.getRecord (i := fun z : Index₂ n n => z.2) hx h.right
  exact (h.left.left.pair (c.pair r)).trans (entry.reindex q)

private theorem grade_poly {p : X → Polynomial ℤ}
    (hp : Poly src (fun x => polyCode (p x))) : Poly src (fun x => unary (grade (p x))) := by
  apply (hp.polZero.ite (Poly.constant src (unary 0)) hp.natTrailingDegree.succ).congr (fun _ => rfl)
  intro x
  by_cases h : p x = 0 <;> simp [grade, h]

theorem Lookup.grow (entry : Lookup src l key a)
    (candidates : Poly src (fun x => words ((l x).map (key x))))
    (selected : Poly src (fun x => words ((xs x).map (key x)))) (sub : ∀ x, xs x ⊆ l x) :
    Poly src (fun x => words ((Pivot.grow (a x) (l x) (xs x)).map (key x))) := by
  let n x := (l x).length
  have count : Poly src (fun x => unary (n x)) := by
    simpa only [List.length_map] using candidates.lenWords
  have item : Poly (indexed src) (fun z : Index n =>
      record (score (a z.1) (xs z.1)) (key z.1) (some ((l z.1).get z.2))) := by
    let π := fun z : Index n => z.1
    let p := fun z : Index n => (l z.1).get z.2
    let ys := fun z : Index n => xs z.1 ++ [p z]
    have one : Poly (indexed src) (fun z : Index n => words [key z.1 (p z)]) :=
      (Poly.getRecord (i := fun z : Index n => z.2) candidates.underIndex Poly.index).pair (Poly.constant _ [])
    have mat : Poly (indexed src) (fun z : Index n => words ((ys z).map (key z.1))) := by
      simpa only [ys, List.map_append, List.map_singleton] using selected.underIndex.appendWords one
    have det := (entry.lift π (Poly.refl (indexed src)).left).minor mat (by
      intro z
      exact List.append_subset.mpr ⟨sub z.1, by simp [p, π]⟩)
    exact (grade_poly det).pair one
  have win := best_poly (key := key) (f := fun x => score (a x) (xs x)) count item
  simpa only [Pivot.grow, List.map_append] using selected.appendWords win

end Pivot

section
variable {C H : Type} (a : C → H → Polynomial ℤ) (l : List (C × H))

theorem pivotList_succ (n : ℕ) :
    pivotList a l (n+1) = Pivot.grow a l (pivotList a l n) :=
  iterate_succ_apply' _ _ _

private theorem pivot_sublist (xs : List (C × H)) :
    (Pivot.best (Pivot.score a xs) l).toList.Sublist l := by
  cases h : Pivot.best (Pivot.score a xs) l with
  | none => simp
  | some p => simpa using Pivot.best_mem h

theorem pivotList_sub (n : ℕ) : pivotList a l n ⊆ l := by
  induction n with
  | zero => simp [pivotList]
  | succ n ih =>
    rw [pivotList_succ]
    exact List.append_subset.mpr ⟨ih, (pivot_sublist a l _).subset⟩

theorem pivotList_length (n : ℕ) : (pivotList a l n).length ≤ n := by
  induction n with
  | zero => simp [pivotList]
  | succ n ih =>
    rw [pivotList_succ, Pivot.grow, List.length_append]
    cases Pivot.best (Pivot.score a (pivotList a l n)) l <;> simp <;> omega

private theorem best_pos {E : Type} {f : E → ℕ} {seq : List E} {p : E}
    (h : Pivot.best f seq = some p) : f p ≠ 0 := by
  induction seq with
  | nil => simp [Pivot.best] at h
  | cons e seq ih =>
    change Pivot.offer f e (Pivot.best f seq) = some p at h
    unfold Pivot.offer at h
    split at h
    · exact ih h
    rename_i he
    split at h
    · exact Option.some.inj h ▸ he
    · exact ih h

theorem pivotList_nodup (n : ℕ) : ((pivotList a l n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [pivotList]
  | succ n ih =>
    rw [pivotList_succ, Pivot.grow, List.map_append, List.nodup_append_comm]
    cases hp : Pivot.best (Pivot.score a (pivotList a l n)) l with
    | none => simpa using ih
    | some p =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      rintro mem
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
      exact best_pos hp (Pivot.repeated a hq (Or.inl eq.symm))

private theorem pivotList_size (k : C × H → Bits) (n : ℕ) :
    (words ((pivotList a l n).map k)).length ≤ n * (words (l.map k)).length := by
  induction n with
  | zero => simp [pivotList, words]
  | succ n ih =>
    rw [pivotList_succ, Pivot.grow, List.map_append, words_append, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add ih (words_sublist_le ((pivot_sublist a l _).map k))

end

/-- Polynomial-time selection for any uniform enumeration and entry
lookup, with the iteration count given in unary. For a rectangle, taking
the row count as iteration count gives exactly the pivot columns of
valuation elimination (see `pivotList_eq`). -/
theorem Poly.pivotList {X : Type} {C H : X → Type} {src : X → Bits}
    {l : (x : X) → List (C x × H x)} {a : (x : X) → C x → H x → Polynomial ℤ}
    {key : (x : X) → C x × H x → Bits} {n : X → ℕ}
    (count : Poly src (fun x => unary (n x)))
    (candidates : Poly src (fun x => words ((l x).map (key x))))
    (entry : Pivot.Lookup src l key a) :
    Poly src (fun x => words ((Stack.pivotList (a x) (l x) (n x)).map (key x))) := by
  let F x i := words ((Stack.pivotList (a x) (l x) i).map (key x))
  let π := fun z : LoopIndex n => z.val.1
  let input := fun z : LoopIndex n => pack (pack (src (π z)) (unary z.val.2)) (F (π z) z.val.2)
  have advance : Poly input (fun z => F (π z) (z.val.2+1)) := by
    have h := Poly.refl input
    have run := (entry.lift π h.left.left).grow
      (h.left.left.trans (candidates.reindex π)) h.right (fun z => pivotList_sub _ _ _)
    simpa only [F, pivotList_succ] using run
  obtain ⟨b, hb⟩ := count.size
  obtain ⟨d, hd⟩ := candidates.size
  apply count.ascend (F := F) (d := b+d) (Poly.constant src []) advance
  intro x k hk
  rw [pow_add]
  have h := hb x
  simp only [unary, List.length_replicate] at h
  exact (pivotList_size _ _ _ _).trans
    (Nat.mul_le_mul (by omega) ((Nat.le_add_right _ 2).trans (hd x)))

end OCT.Stack
