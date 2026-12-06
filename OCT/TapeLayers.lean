import OCT.TapeSelection
import OCT.TapeShadow
import OCT.TapeRegions
import OCT.Order

/-! The tape algorithm retains the columns selected by elimination in
candidate-list order. All small subsets of one separable set survive
simultaneously, regardless of which ties occur. -/
namespace OCT.Stack
noncomputable section

namespace Layer
abbrev Label (m n k : ℕ) := Finset (Fin m) × PortRow n k

def key {m n k : ℕ} (p : Label m n k) := pack (mask p.1) (rowKey p.2)

def entries {m : ℕ} (n k : ℕ) (s : List (Finset (Fin m))) : List (Label m n k) :=
  s.product (rowList n k)

@[simp] theorem mem_entries {m n k : ℕ} (s : List (Finset (Fin m))) (Y : Finset (Fin m))
    (r : PortRow n k) : (Y,r) ∈ entries n k s ↔ Y ∈ s := by simp [entries]

variable {m n : ℕ} (a b : Fin m → Fin n → Polynomial ℤ)

def select (k : ℕ) (s : List (Finset (Fin m))) :=
  (pivotList (Shadow.column a b k) (entries n k s) (Fintype.card (PortRow n k))).map Prod.fst

theorem select_spec (k : ℕ) (s : List (Finset (Fin m))) :
    (select a b k s).toFinset ⊆ s.toFinset ∧
      Selection.Generates atZero
        (Shadow.column (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ b u) k)
        Finset.univ s.toFinset (select a b k s).toFinset := by
  have rect : Minors.Rectangle (entries n k s) := by
    rintro ⟨Y,r⟩ hY ⟨_,t⟩ _
    simpa using hY
  have map : (fun Y r => toRatFunc (Shadow.column a b k Y r)) =
      Shadow.column (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ b u) k := by
    funext Y r
    exact Coefficients.map_coeff toRatFunc a b k _ r
  unfold select
  rw [pivotList_eq toRatFunc_injective atZero_compare_lt _ rect, map]
  obtain ⟨sub, _, gen⟩ := Selection.pivots_spec atZero (Fintype.card (PortRow n k))
    (entries n k s) (Shadow.column (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ b u) k)
    Finset.univ s.toFinset (by simp) rfl
  exact ⟨sub, gen⟩

end Layer

section
variable {m n : ℕ} (a b : Fin m → Fin n → Polynomial ℤ)

def layerList : ℕ → List (Finset (Fin m))
  | 0 => [∅]
  | k+1 => Layer.select a b (k+1) (extendFamily (layerList k))

theorem layerList_length (k : ℕ) : (layerList a b k).length ≤ Fintype.card (PortRow n k) := by
  cases k with
  | zero => simp [layerList, PortRow, Shadow.Row]
  | succ k =>
    rw [layerList, Layer.select, List.length_map]
    exact pivotList_length _ _ _

theorem layerList_nodup (k : ℕ) : (layerList a b k).Nodup := by
  cases k with
  | zero => simp [layerList]
  | succ k => exact pivotList_nodup _ _ _

private theorem extend_size {L : List (Finset (Fin m))} {k : ℕ}
    (h : ∀ Y ∈ L, Y.card = k) (Y : Finset (Fin m)) (hy : Y ∈ extendFamily L) :
    Y.card = k+1 := by
  obtain ⟨Z, hz, u, hu, rfl⟩ := (mem_extendFamily L Y).mp hy
  rw [Finset.card_insert_of_notMem hu, h Z hz]

theorem layerList_spec (k : ℕ) :
    (∀ Y ∈ layerList a b k, Y.card = k) ∧
      ∀ X : Finset (Fin m),
        Shadow.Separates atZero (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ b u) X →
        ∀ Y ⊆ X, Y.card = k → Y ∈ layerList a b k := by
  induction k with
  | zero => simp [layerList]
  | succ k ih =>
    let s := extendFamily (layerList a b k)
    obtain ⟨sub, gen⟩ := Layer.select_spec a b (k+1) s
    have sizes (Y : Finset (Fin m)) (hy : Y ∈ s.toFinset) : Y.card = k+1 :=
      extend_size ih.1 Y (List.mem_toFinset.mp hy)
    refine ⟨fun Y hy => sizes Y (sub (List.mem_toFinset.mpr hy)), ?_⟩
    intro X hs Y hY hj
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    have hZ := ih.2 X hs (Y.erase u) ((Finset.erase_subset _ _).trans hY)
      (by rw [Finset.card_erase_of_mem hu, hj]; omega)
    have hy : Y ∈ s.toFinset := List.mem_toFinset.mpr ((mem_extendFamily _ _).mpr
      ⟨Y.erase u, hZ, u, Finset.notMem_erase _ _, Finset.insert_erase hu⟩)
    obtain ⟨f, unit, rest⟩ := Shadow.isolated_column atZero _ _ X hs hY (k+1) hj
    exact List.mem_toFinset.mp (Selection.retained atZero sub gen hy f unit
      (fun Z hZ => rest Z (sizes Z hZ)))

end

variable {X : Type} {src : X → Bits} {m n k : X → ℕ}
  {a b : (x : X) → Fin (m x) → Fin (n x) → Polynomial ℤ}
  {s : (x : X) → List (Finset (Fin (m x)))}

namespace Layer

def Cells (src : X → Bits) (a : (x : X) → Fin (m x) → Fin (n x) → Polynomial ℤ) :=
  Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (a z.1.1 z.1.2 z.2))

theorem Cells.lift {Y : Type} {input : Y → Bits} (ha : Cells src a)
    (π : Y → X) (base : Poly input (fun y => src (π y))) :
    Cells input (fun y => a (π y)) := by
  let q := fun z : Index₂ (m ∘ π) (n ∘ π) => (⟨⟨π z.1.1, z.1.2⟩, z.2⟩ : Index₂ m n)
  have h := Poly.refl (fun z : Index₂ (m ∘ π) (n ∘ π) => indexed (indexed input) z)
  exact ((base.underIndex.underIndex.pair h.left.right).pair h.right).trans (ha.reindex q)

private theorem entries_poly (list : Poly src (fun x => family (s x)))
    (rows : Poly src (fun x => rowWords (n x) (k x))) :
    Poly src (fun x => words ((entries (n x) (k x) (s x)).map key)) := by
  let input := fun z : Record s => pack (src z.1) (mask z.2.val)
  let r := fun z : Record s => rowList (n z.1) (k z.1)
  have row := (Poly.refl input).left.trans (rows.reindex Sigma.fst)
  have h := Poly.refl (fun z : Record r => pack (input z.1) (rowKey z.2.val))
  have item := row.mapRecords (f := fun (z : Record s) u => key (z.2.val,u)) (h.left.right.pair h.right)
  have run := list.flatMapRecords
    (f := fun x Y => (rowList (n x) (k x)).map (fun u => key (Y,u))) item
  apply run.congr (fun _ => rfl)
  intro x
  simp [entries, List.product, List.map_flatMap, Function.comp_def]

private theorem select_poly
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x))) (ha : Cells src a) (hb : Cells src b)
    (list : Poly src (fun x => family (s x))) (sizes : ∀ x Y, Y ∈ s x → Y.card = k x)
    {d : ℕ} (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => family (select (a x) (b x) (k x) (s x))) := by
  let l := fun x => entries (n x) (k x) (s x)
  let column := fun x => Shadow.column (a x) (b x) (k x)
  have lookup : Pivot.Lookup src l (fun _ => key) column := by
    let π := fun z : Pivot.Query l => z.1
    let inp := fun z : Pivot.Query l => pack (src z.1) (pack (key z.2.1.val) (key z.2.2.val))
    have h := Poly.refl inp
    have col := h.right.left.left.maskList
    have row := h.right.right.right
    have hlen (z : Pivot.Query l) : (z.2.1.val.1.sort (· ≤ ·)).length = k (π z) := by
      rw [Finset.length_sort]
      exact sizes _ _ ((mem_entries _ _ _).mp z.2.1.property)
    have cap (z : Pivot.Query l) (j : ℕ) (hj : j ≤ k (π z)) :
        Fintype.card (Sym (Fin (n (π z))) j) ≤ ((inp z).length+2)^d := by
      refine (card _ _ hj).trans (Nat.pow_le_pow_left ?_ _)
      simp only [inp, π, pack_length]; omega
    exact Poly.shadowCoeff (h.left.trans (hm.reindex π)) (h.left.trans (hn.reindex π))
      (h.left.trans (hk.reindex π)) (ha.lift π h.left) (hb.lift π h.left) col hlen row cap
  have rows := hn.rowList hk card
  have len : Poly src (fun x => unary (Fintype.card (PortRow (n x) (k x)))) := by
    simpa only [List.length_map, length_rowList] using rows.lenWords
  let piv x := pivotList (column x) (l x) (Fintype.card (PortRow (n x) (k x)))
  have result := len.pivotList (entries_poly list rows) lookup
  have h := Poly.refl (fun z : Record piv => pack (src z.1) (key z.2.val))
  have out := result.mapRecords (f := fun _ e => mask e.1) h.right.left
  simpa only [select, family, List.map_map, Function.comp_def] using out

end Layer

/-- The row budget only has to hold at the levels used by the program.
It may, for example, follow from a preflight bound in the input. -/
theorem Poly.layerList
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x))) (ha : Layer.Cells src a) (hb : Layer.Cells src b)
    {d : ℕ} (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => family (Stack.layerList (a x) (b x) (k x))) := by
  let F x i := family (Stack.layerList (a x) (b x) i)
  let π := fun z : LoopIndex k => z.val.1
  let input := fun z : LoopIndex k => pack (pack (src (π z)) (unary z.val.2)) (F (π z) z.val.2)
  have init : Poly src (fun x => F x 0) := hm.maskEmpty.pair (Poly.constant src [])
  have advance : Poly input (fun z => F (π z) (z.val.2+1)) := by
    have h := Poly.refl input
    have base := h.left.left
    have cap (z : LoopIndex k) (j : ℕ) (hj : j ≤ z.val.2+1) :
        Fintype.card (Sym (Fin (n (π z))) j) ≤ ((input z).length+2)^d := by
      refine (card _ _ (hj.trans z.property)).trans (Nat.pow_le_pow_left ?_ _)
      simp only [input, π, pack_length]; omega
    exact Layer.select_poly (base.trans (hm.reindex π)) (base.trans (hn.reindex π))
      h.left.right.succ (ha.lift π base) (hb.lift π base) h.right.extendFamily
      (fun z => extend_size (layerList_spec _ _ _).1) cap
  obtain ⟨e, he⟩ := init.size
  apply hk.ascend (F := F) (d := d+d+e) init advance
  intro x i hi
  have width : 2*m x+1 ≤ ((src x).length+2)^e := by
    have h := he x
    simp only [F, length_family, Stack.layerList, List.length_singleton, one_mul] at h
    omega
  have bound : Fintype.card (PortRow (n x) i) ≤ ((src x).length+2)^(d+d) := by
    rw [pow_add]
    have h := card x i hi.le
    simpa only [PortRow, Shadow.Row, Fintype.card_prod] using Nat.mul_le_mul h h
  unfold F
  rw [length_family, pow_add]
  exact Nat.mul_le_mul ((layerList_length _ _ _).trans bound) width

/-- Materialize all levels from zero through k in the encoding used by
the region search. -/
theorem Poly.layerLists
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x))) (ha : Layer.Cells src a) (hb : Layer.Cells src b)
    {d : ℕ} (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => layers (k x) (Stack.layerList (a x) (b x))) := by
  let t := fun x => k x+1
  let π := fun z : Index t => z.1
  have base := (Poly.refl (indexed (n := t) src)).left
  have cap (z : Index t) (j : ℕ) (hj : j ≤ z.2.val) :
      Fintype.card (Sym (Fin (n (π z))) j) ≤ ((indexed src z).length+2)^d := by
    refine (card _ _ (hj.trans (Nat.le_of_lt_succ z.2.isLt))).trans (Nat.pow_le_pow_left ?_ _)
    simp only [indexed, pack_length]; omega
  apply hk.succ.ofFnWords (f := fun x i => family (Stack.layerList (a x) (b x) i.val))
  exact Poly.layerList hm.underIndex hn.underIndex Poly.index (ha.lift π base) (hb.lift π base) cap

end
end OCT.Stack
