import OCT.TapeMonomials
import OCT.TapePolynomial
import OCT.Coefficients

/-! Enumerate pairs of monomials and evaluate an integer polynomial
coefficient update by bounded sums over the preceding row table. -/
namespace OCT.Stack

abbrev PortRow (n k : ℕ) := Shadow.Row (Fin n) (Fin n) k

def rowKey {n k : ℕ} (r : PortRow n k) := pack (counts r.1) (counts r.2)

theorem rowKey_injective {n k : ℕ} : Function.Injective (@rowKey n k) := by
  intro r t h
  exact Prod.ext (counts_injective (pack_inj h).1) (counts_injective (pack_inj h).2)

def rowList (n k : ℕ) : List (PortRow n k) := (monomials n k).product (monomials n k)

@[simp] theorem mem_rowList {n k} (r : PortRow n k) : r ∈ rowList n k := by
  cases r
  simp [rowList]

theorem nodup_rowList (n k : ℕ) : (rowList n k).Nodup :=
  (nodup_monomials n k).product (nodup_monomials n k)

private noncomputable def rowEquiv (n k : ℕ) : Fin (rowList n k).length ≃ PortRow n k :=
  Equiv.ofBijective _ ⟨(nodup_rowList n k).injective_get, fun r => List.mem_iff_get.mp (mem_rowList r)⟩

theorem length_rowList (n k : ℕ) : (rowList n k).length = Fintype.card (PortRow n k) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (rowEquiv n k)

noncomputable section

variable {X : Type} {src : X → Bits} {n k : X → ℕ}

def rowWords (n k : ℕ) := words ((rowList n k).map rowKey)

theorem Poly.rowList (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x))) {d : ℕ}
    (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => rowWords (n x) (k x)) := by
  let l := fun x => Stack.monomials (n x) (k x)
  let input := fun z : Record l => pack (src z.1) (counts z.2.val)
  let l' := fun z : Record l => l z.1
  have hl := hn.monomials hk card
  have hh := (Poly.refl input).left.trans (hl.reindex (fun z : Record l => z.1))
  let input' := fun z : Record l' => pack (input z.1) (counts z.2.val)
  have h := Poly.refl input'
  have item := hh.mapRecords (f := fun z a => pack (counts z.2.val) (counts a)) (h.left.right.pair h.right)
  have go := hl.flatMapRecords
    (f := fun x a => (l x).map (fun b => pack (counts a) (counts b))) item
  apply go.congr (fun _ => rfl)
  intro x
  simp [rowWords, Stack.rowList, List.product, List.map_flatMap, l, rowKey, Function.comp_def]

def rowTable {n k : ℕ} (f : PortRow n k → Polynomial ℤ) :=
  words ((rowList n k).map (fun r => polyCode (f r)))

private theorem get_idx {A : Type} (key v : A → Bits) (hinj : Function.Injective key)
    (l : List A) (r : A) (hr : r ∈ l) :
    (l.map v).getD ((l.map key).idxOf (key r)) [] = v r := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    by_cases e : a = r
    · simp [e]
    · have g : key a ≠ key r := fun h => e (hinj h)
      have ha : r ∈ l := (List.mem_cons.mp hr).resolve_left (Ne.symm e)
      simpa [List.idxOf_cons, g] using ih ha

theorem Poly.readRow {f : (x : X) → PortRow (n x) (k x) → Polynomial ℤ}
    {r : (x : X) → PortRow (n x) (k x)}
    (hf : Poly src (fun x => rowTable (f x))) (hl : Poly src (fun x => rowWords (n x) (k x)))
    (hr : Poly src (fun x => rowKey (r x))) : Poly src (fun x => polyCode (f x (r x))) :=
  (hf.getWord (hl.idxOfWord hr)).congr (fun _ => rfl) (fun x =>
    get_idx rowKey _ rowKey_injective _ _ (mem_rowList (r x)))

abbrev RowInput (n k : X → ℕ) := (x : X) × PortRow (n x) (k x)
def rowInput (src : X → Bits) (z : RowInput n k) := pack (src z.1) (rowKey z.2)

theorem Poly.tabulateRow {f : (x : X) → PortRow (n x) (k x) → Polynomial ℤ}
    (hl : Poly src (fun x => rowWords (n x) (k x)))
    (term : Poly (rowInput src) (fun z : RowInput n k => polyCode (f z.1 z.2))) :
    Poly src (fun x => rowTable (f x)) := by
  exact hl.mapRecords (f := fun x r => polyCode (f x r))
    (term.reindex (fun z : Record (fun x => Stack.rowList (n x) (k x)) => ⟨z.1,z.2.val⟩))

theorem Poly.sumRow {f : (x : X) → PortRow (n x) (k x) → Polynomial ℤ}
    (hl : Poly src (fun x => rowWords (n x) (k x)))
    (term : Poly (rowInput src) (fun z : RowInput n k => polyCode (f z.1 z.2))) :
    Poly src (fun x => polyCode (∑ r, f x r)) := by
  let d := fun x => (Stack.rowList (n x) (k x)).length
  have hd : Poly src (fun x => unary (d x)) := by simpa using hl.lenWords
  let read (z : Index d) : RowInput n k := ⟨z.1, rowEquiv _ _ z.2⟩
  have key := hl.underIndex.getRecord (i := fun z : Index d => z.2) Poly.index
  have e := ((Poly.refl (indexed (n := d) src)).left.pair key).trans (term.reindex read)
  have s := hd.polSum (f := fun x i => f x (rowEquiv _ _ i)) e
  simpa only [Equiv.sum_comp] using s

theorem Poly.rowStep {a b : (x : X) → Fin (n x) → Polynomial ℤ}
    {v : (x : X) → PortRow (n x) (k x) → Polynomial ℤ}
    {r : (x : X) → PortRow (n x) (k x + 1)}
    (hn : Poly src (fun x => unary (n x)))
    (ha : Poly (indexed src) (fun z : Index n => polyCode (a z.1 z.2)))
    (hb : Poly (indexed src) (fun z : Index n => polyCode (b z.1 z.2)))
    (hv : Poly src (fun x => rowTable (v x)))
    (hl : Poly src (fun x => rowWords (n x) (k x)))
    (hr : Poly src (fun x => rowKey (r x))) :
    Poly src (fun x => polyCode (Shadow.step (a x) (b x) (v x) (r x))) := by
  let Y := Index₂ n n
  let proj := fun z : Y => z.1.1
  let Z := RowInput (n ∘ proj) (k ∘ proj)
  let inp : Z → Bits := rowInput (indexed (indexed src))
  let root := fun z : Z => z.1.1.1
  let term (z : Y) (u : PortRow (n z.1.1) (k z.1.1)) :=
    Coefficients.term (a z.1.1) (b z.1.1) (v z.1.1) (r z.1.1) (z.1.2,z.2,u)
  have part : Poly inp (fun z => polyCode (term z.1 z.2)) := by
    have h := Poly.refl inp
    have s := h.left.left.left
    have i := h.left.left.right
    have j := h.left.right
    have x := h.left.left.trans (ha.reindex (fun z : Z => z.1.1))
    have y := (s.pair j).trans (hb.reindex (fun z : Z => ⟨root z,z.1.2⟩))
    have c := (s.trans (hv.reindex root)).readRow (s.trans (hl.reindex root)) h.right
    have key := (h.right.left.consCounts i).pair (h.right.right.consCounts j)
    have test := (s.trans (hr.reindex root)).eqWord key
    apply (test.ite ((x.polMul y).polMul c) (Poly.constant inp (polyCode 0))).congr (fun _ => rfl)
    intro z
    change (if rowKey (r (root z)) == rowKey (Coefficients.destination (z.1.1.2,z.1.2,z.2))
      then _ else _) = _
    simp only [beq_iff_eq, rowKey_injective.eq_iff, term, Coefficients.term, root]
    split <;> rfl
  have prev := hl.underIndex.underIndex.sumRow (f := term) part
  have ys := hn.underIndex.polSum (f := fun z j => ∑ u, term ⟨z,j⟩ u) prev
  have xs := hn.polSum (f := fun x i => ∑ j, ∑ u, term ⟨⟨x,i⟩,j⟩ u) ys
  apply xs.congr (fun _ => rfl)
  intro x
  rw [Coefficients.step_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, term]

end
end OCT.Stack
