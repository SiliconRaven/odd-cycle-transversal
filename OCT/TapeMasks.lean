import OCT.TapeRecords
import Mathlib.Data.Finset.Sort

/-! Sets over a numbered universe and families encoded as lists of masks. -/
namespace OCT.Stack

def mask {n : ℕ} (s : Finset (Fin n)) : Bits := List.ofFn fun i => decide (i ∈ s)

def family {n : ℕ} (l : List (Finset (Fin n))) : Bits := words (l.map mask)

@[simp] theorem length_mask {n} (s : Finset (Fin n)) : (mask s).length = n := by simp [mask]

theorem mask_injective {n : ℕ} : Function.Injective (@mask n) := by
  intro a b h
  ext i
  have := congrFun (List.ofFn_inj.mp h) i
  simpa using this

theorem length_family {n} (l : List (Finset (Fin n))) :
    (family l).length = l.length * (2*n+1) := by
  induction l with
  | nil => simp [family, words]
  | cons s l ih =>
    change (pack (mask s) (family l)).length = _
    rw [pack_length, length_mask, ih, List.length_cons, Nat.succ_mul l.length]
    omega

variable {X : Type} {src : X → Bits} {n : X → ℕ} {s t : (x : X) → Finset (Fin (n x))}
    {i : (x : X) → Fin (n x)} {l : (x : X) → List (Finset (Fin (n x)))}

theorem Poly.maskEmpty (hn : Poly src (fun x => unary (n x))) :
    Poly src (fun x => mask (∅ : Finset (Fin (n x)))) := by
  simpa [mask] using Poly.replicate false hn

theorem Poly.maskUniv (hn : Poly src (fun x => unary (n x))) :
    Poly src (fun x => mask (Finset.univ : Finset (Fin (n x)))) := by
  simpa [mask, unary] using hn

theorem Poly.maskWidth (hs : Poly src (fun x => mask (s x))) :
    Poly src (fun x => unary (n x)) := by
  simpa using hs.length

theorem Poly.maskMem (hs : Poly src (fun x => mask (s x)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => [decide (i x ∈ s x)]) := by
  apply (hs.getD hi).congr (fun _ => rfl)
  intro x
  simp [mask, List.getD_eq_getElem?_getD, (i x).isLt]

theorem Poly.maskInsert (hs : Poly src (fun x => mask (s x)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => mask (insert (i x) (s x))) := by
  apply hs.maskWidth.tabulate
  let proj := fun z : Index n => z.1
  have h := Poly.refl (indexed (n := n) src)
  have hit := h.right.beq (h.left.trans (hi.reindex proj))
  have member := (h.left.trans (hs.reindex proj)).maskMem (i := fun z => z.2) h.right
  apply (hit.or member).congr (fun _ => rfl)
  intro z
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
  simp [proj, Fin.ext_iff]

theorem Poly.maskDiff (hs : Poly src (fun x => mask (s x))) (ht : Poly src (fun x => mask (t x))) :
    Poly src (fun x => mask (s x \ t x)) := by
  apply hs.maskWidth.tabulate
  let proj := fun z : Index n => z.1
  have h := Poly.refl (indexed (n := n) src)
  have a := (h.left.trans (hs.reindex proj)).maskMem (i := fun z => z.2) h.right
  have b := (h.left.trans (ht.reindex proj)).maskMem (i := fun z => z.2) h.right
  apply (a.and b.not).congr (fun _ => rfl)
  intro z
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
  simp [proj]

theorem Poly.maskSubset (hs : Poly src (fun x => mask (s x))) (ht : Poly src (fun x => mask (t x))) :
    Poly src (fun x => [decide (s x ⊆ t x)]) := by
  apply ((hs.maskDiff ht).eqWord hs.maskWidth.maskEmpty).congr (fun _ => rfl)
  intro x
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
  simp [mask_injective.eq_iff, Finset.sdiff_eq_empty_iff_subset]

private theorem filter_sorted {n} (s : Finset (Fin n)) :
    (List.finRange n).filter (fun i => decide (i ∈ s)) = s.sort (· ≤ ·) := by
  apply List.SortedLT.eq_of_mem_iff _ s.sortedLT_sort (by simp)
  exact (List.sortedLT_finRange n).pairwise.filter _ |>.sortedLT

theorem Poly.maskList (hs : Poly src (fun x => mask (s x))) :
    Poly src (fun x => words (((s x).sort (· ≤ ·)).map (fun i => unary i.val))) := by
  let l := fun x => List.finRange (n x)
  have all : Poly src (fun x => words ((l x).map (fun i => unary i.val))) := by
    have h := Poly.refl (indexed (n := n) src)
    simpa [l, List.ofFn_eq_map] using hs.maskWidth.ofFnWords (f := fun _ i => unary i.val) h.right
  let proj := fun z : Record l => z.1
  have h := Poly.refl (fun z : Record l => pack (src z.1) (unary z.2.val.val))
  have test := (h.left.trans (hs.reindex proj)).maskMem (i := fun z => z.2.val) h.right
  simpa only [l, filter_sorted] using all.filterRecords (p := fun x i => decide (i ∈ s x)) test

theorem Poly.maskCard (hs : Poly src (fun x => mask (s x))) :
    Poly src (fun x => unary (s x).card) := by
  simpa using hs.maskList.lenWords

def extendFamily {n} (l : List (Finset (Fin n))) :=
  (l.flatMap fun J => ((Finset.univ \ J).sort (· ≤ ·)).map (fun i => insert i J)).dedup

theorem mem_extendFamily {n} (l : List (Finset (Fin n))) (Y : Finset (Fin n)) :
    Y ∈ extendFamily l ↔ ∃ J ∈ l, ∃ i ∉ J, insert i J = Y := by
  simp [extendFamily]

theorem Poly.extendFamily (hl : Poly src (fun x => family (l x))) :
    Poly src (fun x => family (extendFamily (l x))) := by
  let input := fun z : Record l => pack (src z.1) (mask z.2.val)
  let choices := fun z : Record l => (Finset.univ \ z.2.val).sort (· ≤ ·)
  let g := fun (x : X) (J : Finset (Fin (n x))) =>
    ((Finset.univ \ J).sort (· ≤ ·)).map (fun i => mask (insert i J))
  have chunk : Poly input (fun z => words (g z.1 z.2.val)) := by
    have h := (Poly.refl input).right
    have items := (h.maskWidth.maskUniv.maskDiff h).maskList
    apply Poly.mapRecords (l := choices) (enc := fun _ i => unary i.val)
      (f := fun z i => mask (insert i z.2.val)) items
    have h := Poly.refl (fun z : Record choices => pack (input z.1) (unary z.2.val.val))
    exact h.left.right.maskInsert (i := fun z => z.2.val) h.right
  have table := (hl.flatMapRecords (f := g) chunk).dedupWords
  simpa only [family, Stack.extendFamily, ← List.dedup_map_of_injective mask_injective,
    List.map_flatMap, List.map_map, Function.comp_def, g] using table

end OCT.Stack
