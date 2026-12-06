import OCT.TapeRecords
import Mathlib.Data.Sym.Card

/-! Enumerate monomials by one-label extension and removal of duplicates.
The size assumption is on the number of *distinct* monomials at each level. -/
namespace OCT.Stack

def multCounts {n : ℕ} (s : Multiset (Fin n)) : Bits :=
  words (List.ofFn (fun i => unary (s.count i)))

abbrev counts {n k : ℕ} (s : Sym (Fin n) k) : Bits := multCounts s.val

theorem counts_injective {n k : ℕ} : Function.Injective (@counts n k) := by
  intro a b e
  have h := List.ofFn_inj.mp (words_injective e)
  apply Sym.coe_injective
  apply Multiset.ext.mpr
  intro i
  simpa [unary] using congrArg List.length (congrFun h i)

theorem counts_length {n k : ℕ} (a : Sym (Fin n) k) :
    (counts a).length ≤ n * (2*k+1) := by
  let l := List.ofFn (fun i => unary (a.val.count i))
  have h : ∀ b ∈ l, b.length ≤ k := by
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simpa [unary, a.property] using Multiset.count_le_card i a.val
  simpa [counts, multCounts, l] using words_length_le l k h

def monomials (n : ℕ) : (k : ℕ) → List (Sym (Fin n) k)
  | 0 => [Sym.nil]
  | k+1 => (List.ofFn (fun i : Fin n => (monomials n k).map (Sym.cons i))).flatten.dedup

@[simp] theorem mem_monomials {n k} (a : Sym (Fin n) k) : a ∈ monomials n k := by
  induction k with
  | zero => simp [monomials, Sym.eq_nil_of_card_zero a]
  | succ k ih =>
    obtain ⟨i, b, rfl⟩ := Sym.exists_eq_cons_of_succ a
    simp only [monomials, List.mem_dedup, List.mem_flatten, List.mem_ofFn]
    exact ⟨_, ⟨i, rfl⟩, List.mem_map.mpr ⟨b, ih b, rfl⟩⟩

theorem nodup_monomials (n k) : (monomials n k).Nodup := by
  cases k <;> simp [monomials, List.nodup_dedup]

theorem length_monomials (n k) : (monomials n k).length = Fintype.card (Sym (Fin n) k) := by
  have h : (monomials n k).toFinset = Finset.univ := by ext; simp
  rw [← List.toFinset_card_of_nodup (nodup_monomials _ _), h, Finset.card_univ]

variable {X : Type} {src : X → Bits} {n k : X → ℕ}
    {s : (x : X) → Multiset (Fin (n x))} {i : (x : X) → Fin (n x)}

theorem Poly.readCount (hs : Poly src (fun x => multCounts (s x)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => unary ((s x).count (i x))) := by
  apply (hs.getWord hi).congr (fun _ => rfl)
  intro x
  simp [List.getD_eq_getElem?_getD, (i x).isLt]

theorem Poly.hasCounts (hs : Poly src (fun x => multCounts (s x)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => [decide (i x ∈ s x)]) := by
  simpa only [← Multiset.count_pos, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using
    (Poly.constant src (unary 1)).le (hs.readCount hi)

private def shift (up : Bool) (v : ℕ) := if up then v+1 else v-1

private theorem changeCounts (up : Bool)
    (hs : Poly src (fun x => multCounts (s x))) (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => words (List.ofFn (fun j =>
      unary (if j = i x then shift up ((s x).count j) else (s x).count j)))) := by
  have hn : Poly src (fun x => unary (n x)) := by simpa using hs.lenWords
  apply hn.ofFnWords
  let proj := fun z : Index n => z.1
  have h := Poly.refl (indexed (n := n) src)
  have old := (h.left.trans (hs.reindex proj)).readCount (i := fun z => z.2) h.right
  have test := h.right.beq (h.left.trans (hi.reindex proj))
  have change : Poly (indexed src) (fun z : Index n => unary (shift up ((s z.1).count z.2))) := by
    cases up
    · exact old.pred
    · exact old.succ
  apply (test.ite change old).congr (fun _ => rfl)
  intro z
  by_cases e : z.2.val = (i z.1).val <;> simp [proj, Fin.ext_iff, e]

theorem Poly.consCounts (hs : Poly src (fun x => multCounts (s x)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => multCounts (i x ::ₘ s x)) := by
  simpa [multCounts, shift, Multiset.count_cons, add_ite] using changeCounts true hs hi

theorem Poly.eraseCounts (hs : Poly src (fun x => multCounts (s x)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => multCounts ((s x).erase (i x))) := by
  apply (changeCounts false hs hi).congr (fun _ => rfl)
  intro x
  unfold multCounts
  congr 2
  funext j
  by_cases e : j = i x
  · simp [e, shift]
  · simp [e, Multiset.count_erase_of_ne e]

def monomialWords (n k : ℕ) : Bits := words ((monomials n k).map counts)

private theorem expand (hn : Poly src (fun x => unary (n x)))
    (prev : Poly src (fun x => monomialWords (n x) (k x))) :
    Poly src (fun x => monomialWords (n x) (k x + 1)) := by
  let l := fun z : Index n => monomials (n z.1) (k z.1)
  let f := fun x (i : Fin (n x)) => (monomials (n x) (k x)).map (fun a => counts (Sym.cons i a))
  have chunk : Poly (indexed src) (fun z : Index n => words (f z.1 z.2)) := by
    have h := Poly.refl (indexed (n := n) src)
    have prior := h.left.trans (prev.reindex (fun z : Index n => z.1))
    apply Poly.mapRecords (l := l) (enc := fun _ a => counts a)
      (f := fun z a => counts (Sym.cons z.2 a)) prior
    have h := Poly.refl (fun z : Record l => pack (indexed src z.1) (counts z.2.val))
    exact h.right.consCounts (i := fun z => z.1.2) h.left.right
  have table := (hn.flattenWords (f := f) chunk).dedupWords
  apply table.congr (fun _ => rfl)
  intro x
  simp only [monomialWords, monomials, ← List.dedup_map_of_injective counts_injective,
    List.map_flatten, List.map_ofFn, List.map_map, Function.comp_def, f]

theorem monomialWords_length (n k : ℕ) :
    (monomialWords n k).length ≤ Fintype.card (Sym (Fin n) k) * (2*(n*(2*k+1))+1) := by
  have h := words_length_le ((monomials n k).map counts) (n*(2*k+1)) (by
    rintro b hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    exact counts_length a)
  simpa [length_monomials, monomialWords] using h

theorem Poly.monomials (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x))) {d : ℕ}
    (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => monomialWords (n x) (k x)) := by
  let F := fun x j => monomialWords (n x) j
  have init : Poly src (fun x => F x 0) := by
    have zeros := hn.ofFnWords (f := fun _ _ => []) (Poly.constant _ [])
    apply (zeros.pair (Poly.constant src [])).congr (fun _ => rfl)
    intro x
    change pack (words (List.ofFn (fun _ : Fin (n x) => []))) [] =
      pack (multCounts (0 : Multiset (Fin (n x)))) []
    simp [multCounts, unary]
  obtain ⟨pn, hn'⟩ := hn.size
  obtain ⟨pk, hk'⟩ := hk.size
  apply Poly.ascend (F := F) (d := d + (1 + (pn + (1 + pk + 1)) + 1)) hk init
  · have h := Poly.refl (fun z : LoopIndex k =>
      pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2))
    exact expand (h.left.left.trans (hn.reindex (fun z : LoopIndex k => z.val.1))) h.right
  · intro x j hj
    let q := (src x).length+2
    have hq : 2 ≤ q := by dsimp [q]; omega
    have two : Resources.Within q 1 2 := Resources.Within.linear hq
    have nlim : Resources.Within q pn (n x) := by
      specialize hn' x; simp only [unary, List.length_replicate] at hn'
      unfold Resources.Within q; omega
    have jlim : Resources.Within q pk j := by
      specialize hk' x; simp only [unary, List.length_replicate] at hk'
      unfold Resources.Within q; omega
    have rows : Resources.Within q d (Fintype.card (Sym (Fin (n x)) j)) := card x j hj.le
    exact (monomialWords_length _ _).trans
      (rows.mul ((two.mul (nlim.mul ((two.mul jlim).succ hq))).succ hq))


end OCT.Stack
