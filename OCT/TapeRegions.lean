import OCT.TapeMasks
import OCT.TapeNat
import OCT.Regions

/-! A finite stack implementation of the frequency cover. Probe lists may
contain repetitions. The top level supplying the frequencies is duplicate free. -/
namespace OCT.Stack

def subsets {n} : List (Fin n) → List (Finset (Fin n))
  | [] => [∅]
  | a :: l => let prev := subsets l; prev ++ prev.map (insert a)

theorem length_subsets {n} (l : List (Fin n)) : (subsets l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [subsets, ih, pow_succ, mul_two]

theorem mem_subsets {n} (l : List (Fin n)) (s : Finset (Fin n)) :
    s ∈ subsets l ↔ s ⊆ l.toFinset := by
  induction l generalizing s with
  | nil => simp [subsets]
  | cons a l ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨J, h, rfl⟩)
      · exact h.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert a h
    · intro h
      by_cases ha : a ∈ s
      · right
        refine ⟨s.erase a, ?_, Finset.insert_erase ha⟩
        intro i hi
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (h mem)).resolve_left ne
      · left
        intro i hi
        exact (Finset.mem_insert.mp (h hi)).resolve_left (by rintro rfl; exact ha hi)

variable {X : Type} {src : X → Bits} {n m b B : X → ℕ}
  {s : (x : X) → Finset (Fin (n x))} {l : (x : X) → List (Finset (Fin (n x)))}

theorem Poly.subsets (hs : Poly src (fun x => mask (s x))) {d : ℕ}
    (budget : ∀ x, 2^(s x).card ≤ ((src x).length+2)^d) :
    Poly src (fun x => family (subsets ((s x).sort (· ≤ ·)))) := by
  let ls := fun x => (s x).sort (· ≤ ·)
  let count := fun x => (ls x).length
  let F := fun x k => family (Stack.subsets ((ls x).drop k))
  have hc : Poly src (fun x => unary (count x)) := by simpa [count, ls] using hs.maskCard
  have init : Poly src (fun x => F x (count x)) := by
    have h := hs.maskWidth.maskEmpty.pair (Poly.constant src [])
    simpa [F, count, Stack.subsets, family, words] using h
  let input := fun z : LoopIndex count => pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 (z.val.2+1))
  have step : Poly input (fun z => F z.val.1 z.val.2) := by
    let prev := fun z : LoopIndex count => Stack.subsets ((ls z.val.1).drop (z.val.2+1))
    let el := fun z : LoopIndex count => (ls z.val.1)[z.val.2]'z.property
    have h := Poly.refl input
    have list := h.left.left.trans (hs.maskList.reindex (fun z : LoopIndex count => z.val.1))
    have elem : Poly input (fun z => unary (el z).val) :=
      list.getRecord (i := fun z => ⟨z.val.2, z.property⟩) h.left.right
    have add : Poly input (fun z => words ((prev z).map (fun J => mask (insert (el z) J)))) := by
      apply Poly.mapRecords (l := prev) (enc := fun _ J => mask J)
        (f := fun z J => mask (insert (el z) J)) h.right
      have p := Poly.refl (fun z : Record prev => pack (input z.1) (mask z.2.val))
      exact p.right.maskInsert (p.left.trans (elem.reindex (fun z : Record prev => z.1)))
    apply (h.right.append add).congr (fun _ => rfl)
    intro z
    simp only [F, prev, el, family, List.drop_eq_getElem_cons z.property, Stack.subsets,
      List.map_append, List.map_map, Function.comp_def, words_append]
  obtain ⟨e, he⟩ := hs.size
  have size : ∀ x i, i ≤ count x → (F x i).length ≤ ((src x).length+2)^(d+(1+e+1)) := by
    intro x i _
    let q := (src x).length+2
    have hq : 2 ≤ q := by dsimp [q]; omega
    have a : Resources.Within q d (2^((ls x).drop i).length) :=
      (Nat.pow_le_pow_right (by decide) (by simp [ls])).trans (budget x)
    have w : Resources.Within q e (n x) := by
      specialize he x
      simp only [length_mask] at he
      unfold Resources.Within q; omega
    simp only [F, length_family, length_subsets]
    exact a.mul (((Resources.Within.linear hq).mul w).succ hq)
  exact Poly.descend (F := F) hc init step size

theorem Poly.weight (hl : Poly src (fun x => family (l x))) (nodup : ∀ x, (l x).Nodup)
    (hs : Poly src (fun x => mask (s x))) :
    Poly src (fun x => unary (Regions.weight (l x).toFinset (s x))) := by
  have h := Poly.refl (fun z : Record l => pack (src z.1) (mask z.2.val))
  have test := (h.left.trans (hs.reindex (fun z : Record l => z.1))).maskSubset h.right
  have found := hl.filterRecords (p := fun x J => decide (s x ⊆ J)) test
  apply found.lenWords.congr (fun _ => rfl)
  intro x
  let keep := (l x).filter (fun J => decide (s x ⊆ J))
  have same : keep.toFinset = (l x).toFinset.filter (s x ⊆ ·) := by ext; simp [keep]
  have len := List.toFinset_card_of_nodup ((nodup x).filter (fun J => decide (s x ⊆ J)))
  change keep.toFinset.card = keep.length at len
  rw [same] at len
  simpa [Regions.weight, keep] using congrArg unary len.symm

theorem Poly.frequencyRegion (hB : Poly src (fun x => unary (B x)))
    (hl : Poly src (fun x => family (l x))) (nodup : ∀ x, (l x).Nodup)
    (hs : Poly src (fun x => mask (s x))) :
    Poly src (fun x => mask (Regions.region (B x) (l x).toFinset (s x))) := by
  apply hs.maskWidth.tabulate
  let proj := fun z : Index n => z.1
  have h := Poly.refl (indexed (n := n) src)
  have sets := h.left.trans (hl.reindex proj)
  have probe := h.left.trans (hs.reindex proj)
  have lim := h.left.trans (hB.reindex proj)
  have a := sets.weight (fun z => nodup z.1) probe
  have c := sets.weight (fun z => nodup z.1) (probe.maskInsert (i := fun z => z.2) h.right)
  apply (a.le (lim.mul c)).congr (fun _ => rfl)
  intro z
  simp [proj, Regions.region]

def probeList {n} (l : List (Finset (Fin n))) :=
  l.flatMap fun Z => subsets (Z.sort (· ≤ ·))

theorem probeList_spec {n} (l : List (Finset (Fin n))) :
    (probeList l).toFinset = Regions.probes l.toFinset := by
  ext
  simp [probeList, mem_subsets, Regions.probes]

theorem Poly.probeList (hl : Poly src (fun x => family (l x))) {d : ℕ}
    (budget : ∀ x J, J ∈ l x → 2^J.card ≤ ((src x).length+2)^d) :
    Poly src (fun x => family (probeList (l x))) := by
  let input := fun z : Record l => pack (src z.1) (mask z.2.val)
  have h := Poly.refl input
  have chunk := h.right.subsets (d := d) (fun z =>
    (budget z.1 z.2.val z.2.property).trans (Nat.pow_le_pow_left (by simp [input]; omega) d))
  have out := hl.flatMapRecords (f := fun x (Z : Finset (Fin (n x))) => (Stack.subsets (Z.sort (· ≤ ·))).map mask) chunk
  simpa [family, Stack.probeList, List.map_flatMap] using out

theorem Poly.regionImages (hB : Poly src (fun x => unary (B x)))
    (hl : Poly src (fun x => family (l x))) (nodup : ∀ x, (l x).Nodup)
    {d : ℕ} (budget : ∀ x J, J ∈ l x → 2^J.card ≤ ((src x).length+2)^d) :
    Poly src (fun x => family ((Stack.probeList (l x)).map (Regions.region (B x) (l x).toFinset))) := by
  let probes := fun x => Stack.probeList (l x)
  let proj := fun z : Record probes => z.1
  have h := Poly.refl (fun z : Record probes => pack (src z.1) (mask z.2.val))
  have cells := (h.left.trans (hB.reindex proj)).frequencyRegion
    (h.left.trans (hl.reindex proj)) (fun z => nodup z.1) h.right
  have table := (hl.probeList budget).mapRecords
    (f := fun x J => mask (Regions.region (B x) (l x).toFinset J)) cells
  simpa [family, List.map_map, Function.comp_def] using table

def layers {n} (b : ℕ) (l : ℕ → List (Finset (Fin n))) : Bits :=
  words (List.ofFn fun i : Fin (b+1) => family (l i.val))

def regionList {n} (m b : ℕ) (l : ℕ → List (Finset (Fin n))) :=
  (List.ofFn fun i : Fin b => l i.val).flatten ++
    (probeList (l b)).map (Regions.region (Dimension.B m b) (l b).toFinset)

theorem regionList_spec {n} (m b : ℕ) (l : ℕ → List (Finset (Fin n))) :
    (regionList m b l).toFinset = Regions.build m b (fun k => (l k).toFinset) := by
  ext J
  simp [regionList, Regions.build, ← probeList_spec, Fin.exists_iff]

variable {L : (x : X) → ℕ → List (Finset (Fin (n x)))}

theorem Poly.layerAt (hl : Poly src (fun x => layers (b x) (L x)))
    {i : X → ℕ} (hi : Poly src (fun x => unary (i x))) (lim : ∀ x, i x ≤ b x) :
    Poly src (fun x => family (L x (i x))) := by
  apply (hl.getWord hi).congr (fun _ => rfl)
  intro x
  have less : i x < b x + 1 := Nat.lt_succ_of_le (lim x)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left less, Option.getD_some]

/-- The guard is on the number of subsets per top-level set.
Every set in the earlier levels is emitted directly. -/
theorem Poly.regionList (hm : Poly src (fun x => unary (m x))) (hb : Poly src (fun x => unary (b x)))
    (hl : Poly src (fun x => layers (b x) (L x))) (nodup : ∀ x, (L x (b x)).Nodup)
    (size : ∀ x J, J ∈ L x (b x) → J.card = b x)
    {d : ℕ} (budget : ∀ x, 2^(b x) ≤ ((src x).length+2)^d) :
    Poly src (fun x => family (regionList (m x) (b x) (L x))) := by
  have threshold : Poly src (fun x => unary (Dimension.B (m x) (b x))) := by
    have scale := Poly.constant src (unary 100)
    simpa [Dimension.B, pow_two] using ((scale.mul (hm.mul hm)).div (hb.mul hb)).succ
  have last := hl.layerAt hb (fun _ => le_rfl)
  have regions := threshold.regionImages last nodup (d := d) (by
    intro x J h; rw [size x J h]; exact budget x)
  have h := Poly.refl (indexed (n := b) src)
  have earlier := (h.left.trans (hl.reindex (fun z : Index b => z.1))).layerAt h.right
    (fun z => z.2.isLt.le)
  have init := hb.flattenWords (f := fun x i => (L x i.val).map mask) earlier
  simpa only [family, Stack.regionList, List.map_append, List.map_flatten, List.map_ofFn,
    Function.comp_def, words_append] using init.append regions

end OCT.Stack
