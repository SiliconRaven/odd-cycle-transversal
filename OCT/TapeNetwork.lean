import OCT.TapeClosure
import OCT.TapeNat
import OCT.TapeSimulate

namespace OCT.Stack
open Network

/-- All coordinates refer to the numbered interior and boundary used by
`Weights.vertices`. The interior size is the length of the base coloring. -/
structure Parts where
  m : ℕ
  n : ℕ
  base : Fin n → Bool
  outside : Fin n → Fin n → Bool
  cross : Fin m → Fin n → Bool

namespace Parts

def code (d : Parts) :=
  pack (unary d.m) (pack (List.ofFn d.base) (pack (matrix d.outside) (matrix d.cross)))

abbrev dim (d : Parts) := d.n + (d.m*2 + d.m*2)

def interior (d : Parts) (i : ℕ) := !decide (d.n ≤ i)
def sink (d : Parts) (i : ℕ) := decide (d.n+d.m*2 ≤ i)
def source (d : Parts) (i : ℕ) := !d.interior i && !d.sink i

private def port (d : Parts) (i : ℕ) := if d.sink i then i-(d.n+d.m*2) else i-d.n
private def pairBit (d : Parts) (i j : ℕ) :=
  let p := d.port i
  (matrix d.cross).getD (p/2*d.n+j) false &&
    ((List.ofFn d.base).getD j false == !(p/2*2 == p))

def edge (d : Parts) (i j : ℕ) :=
  (d.interior i && d.interior j &&
    ((matrix d.outside).getD (i*d.n+j) false || (matrix d.outside).getD (j*d.n+i) false)) ||
  (d.source i && d.interior j && d.pairBit i j) ||
  (d.interior i && d.sink j && d.pairBit j i)

section Numbering

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G)

abbrev interiorEnum := Weights.onList G.h hg.hnodup hg.htotal
abbrev boundaryEnum := Weights.onList G.w hg.wnodup hg.wtotal

def ofInstance : Parts where
  m := Fintype.card W
  n := Fintype.card H
  base := G.base ∘ interiorEnum G hg
  outside i j := decide (G.outside (interiorEnum G hg i) (interiorEnum G hg j))
  cross i j := decide (G.cross (boundaryEnum G hg i) (interiorEnum G hg j))

/-- Compression input with all three adjacency tables. -/
def fullCode [DecidableRel G.inside] : Bits :=
  pack (matrix fun i j => decide (G.inside (boundaryEnum G hg i) (boundaryEnum G hg j)))
    (ofInstance G hg).code

private abbrev idx (v : Vertex W H) := ((Weights.vertices G hg).symm v).val
private abbrev pn (p : Port W) := (finTwoEquiv.symm p.2).val + 2*((boundaryEnum G hg).symm p.1).val

omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem idx_in (v : H) : idx G hg (.inl v) = ((interiorEnum G hg).symm v).val := rfl
omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem idx_src (p : Port W) : idx G hg (src p) = Fintype.card H + pn G hg p := rfl
omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem idx_snk (p : Port W) :
    idx G hg (snk p) = Fintype.card H + (Fintype.card W*2 + pn G hg p) := rfl

omit [DecidableRel G.outside] [DecidableRel G.cross] in
private theorem pn_lt (p : Port W) : pn G hg p < Fintype.card W*2 := by
  unfold pn
  omega

@[local simp] private theorem classes_in (v : H) :
    (ofInstance G hg).interior (idx G hg (.inl v)) = true ∧
    (ofInstance G hg).source (idx G hg (.inl v)) = false ∧
    (ofInstance G hg).sink (idx G hg (.inl v)) = false := by
  have := ((interiorEnum G hg).symm v).isLt
  simp [source, interior, sink, idx_in, ofInstance, show ¬ Fintype.card H ≤ ((interiorEnum G hg).symm v).val by omega,
    show ¬ Fintype.card H + Fintype.card W * 2 ≤ ((interiorEnum G hg).symm v).val by omega]

@[local simp] private theorem classes_src (p : Port W) :
    (ofInstance G hg).interior (idx G hg (.inr (.inl p))) = false ∧
    (ofInstance G hg).source (idx G hg (.inr (.inl p))) = true ∧
    (ofInstance G hg).sink (idx G hg (.inr (.inl p))) = false := by
  have := pn_lt G hg p
  simp [source, interior, sink, idx_src, ofInstance]
  omega

@[local simp] private theorem classes_snk (p : Port W) :
    (ofInstance G hg).interior (idx G hg (.inr (.inr p))) = false ∧
    (ofInstance G hg).source (idx G hg (.inr (.inr p))) = false ∧
    (ofInstance G hg).sink (idx G hg (.inr (.inr p))) = true := by
  simp [source, interior, sink, idx_snk, ofInstance]

private theorem pairBit_eq (p : Port W) (v : H) (i : ℕ)
    (hi : (ofInstance G hg).port i = pn G hg p) :
    (ofInstance G hg).pairBit i (idx G hg (.inl v)) = decide (G.cross p.1 v ∧ G.base v = p.2) := by
  have half : pn G hg p / 2 = ((boundaryEnum G hg).symm p.1).val := by unfold pn; omega
  have color : (!(pn G hg p / 2 * 2 == pn G hg p)) = p.2 := by
    rw [half]
    rcases p with ⟨w, _|_⟩ <;> simp [pn, finTwoEquiv] <;> omega
  simp only [pairBit, hi]
  rw [color, half, idx_in]
  simp only [ofInstance, getD_matrix, getD_ofFn, Function.comp_apply, Equiv.apply_symm_apply]
  apply Bool.eq_iff_iff.mpr
  simp

theorem edge_eq (i j : Fin (Weights.dim W H)) :
    (ofInstance G hg).edge i.val j.val = Closure.read (Preprocess.adjacency G hg) i j := by
  obtain ⟨u,rfl⟩ := (Weights.vertices G hg).symm.surjective i
  obtain ⟨v,rfl⟩ := (Weights.vertices G hg).symm.surjective j
  simp only [Preprocess.adjacency, Closure.read_tabulate, Equiv.apply_symm_apply]
  change (ofInstance G hg).edge (idx G hg u) (idx G hg v) = _
  rcases u with u | (p | p) <;> rcases v with v | (q | q) <;>
    simp only [edge, classes_in, classes_src, classes_snk, Bool.false_and, Bool.true_and,
      Bool.or_false, Bool.false_or, original] <;> try rfl
  · simp only [idx_in, ofInstance, getD_matrix, Equiv.apply_symm_apply]
    change (decide (G.outside u v) || decide (G.outside v u)) = decide (G.outside u v ∨ G.outside v u)
    apply Bool.eq_iff_iff.mpr
    simp
  · apply pairBit_eq
    simp only [port, classes_snk, ↓reduceIte]
    simp [idx_snk, ofInstance]
    omega
  · apply pairBit_eq
    simp only [port, classes_src, Bool.false_eq_true, ↓reduceIte]
    simp [idx_src, ofInstance]

theorem source_eq (i : Fin (Weights.dim W H)) :
    (ofInstance G hg).source i.val = decide (i ∈ Preprocess.S G hg) := by
  obtain ⟨u,rfl⟩ := (Weights.vertices G hg).symm.surjective i
  change (ofInstance G hg).source (idx G hg u) = _
  rcases u with v | (p | p) <;> simp [Preprocess.S, Preprocess.source, Finset.mem_map]

theorem sink_eq (i : Fin (Weights.dim W H)) :
    (ofInstance G hg).sink i.val = decide (i ∈ Preprocess.T G hg) := by
  obtain ⟨u,rfl⟩ := (Weights.vertices G hg).symm.surjective i
  change (ofInstance G hg).sink (idx G hg u) = _
  rcases u with v | (p | p) <;> simp [Preprocess.T, Preprocess.sink, Finset.mem_map]

end Numbering
end Parts

variable {X : Type} {src : X → Bits} {d : X → Parts} {i j : X → ℕ}

private theorem poly_classes (h : Poly src (fun x => (d x).code))
    (k : Poly src (fun x => unary (i x))) :
    Poly src (fun x => [(d x).interior (i x)]) ∧
    Poly src (fun x => [(d x).source (i x)]) ∧
    Poly src (fun x => [(d x).sink (i x)]) ∧
    Poly src (fun x => unary ((d x).port (i x))) := by
  have n : Poly src (fun x => unary (d x).n) := by
    simpa only [List.length_ofFn] using h.right.left.length
  have off := n.add (h.left.mul (Poly.constant src (unary 2)))
  have hi := (n.le k).not
  have ht := off.le k
  refine ⟨hi, hi.not.and ht.not, ht, ?_⟩
  refine (ht.ite (k.sub off) (k.sub n)).congr (fun _ => rfl) ?_
  intro x
  unfold Parts.port Parts.sink
  split <;> rfl

private theorem poly_pairBit (h : Poly src (fun x => (d x).code))
    (p : Poly src (fun x => unary ((d x).port (i x))))
    (k : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [(d x).pairBit (i x) (j x)]) := by
  have n : Poly src (fun x => unary (d x).n) := by
    simpa only [List.length_ofFn] using h.right.left.length
  have two := Poly.constant src (unary 2)
  have ix := p.div two
  have c := ((ix.mul two).beq p).not
  have a := h.right.left.getD k
  have edge := h.right.right.right.getD ((ix.mul n).add k)
  refine (edge.and ((a.and c).or (a.not.and c.not))).congr (fun _ => rfl) ?_
  intro x
  have eq (u v : Bool) : (u && v || !u && !v) = (u == v) := by cases u <;> cases v <;> rfl
  rw [eq]
  rfl

private theorem poly_edge (h : Poly src (fun x => (d x).code))
    (ki : Poly src (fun x => unary (i x))) (kj : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [(d x).edge (i x) (j x)]) := by
  have n : Poly src (fun x => unary (d x).n) := by
    simpa only [List.length_ofFn] using h.right.left.length
  obtain ⟨ih, isrc, _, ip⟩ := poly_classes h ki
  obtain ⟨jh, _, jt, jp⟩ := poly_classes h kj
  have m := h.right.right.left
  have uu := (m.getD ((ki.mul n).add kj)).or (m.getD ((kj.mul n).add ki))
  exact (((ih.and jh).and uu).or ((isrc.and jh).and (poly_pairBit h ip kj))).or
    ((ih.and jt).and (poly_pairBit h jp ki))

theorem Poly.network (h : Poly src (fun x => (d x).code)) :
    Poly src (fun x => unary (d x).dim) ∧
    Poly src (fun x => List.ofFn fun i : Fin (d x).dim => (d x).source i.val) ∧
    Poly src (fun x => List.ofFn fun i : Fin (d x).dim => (d x).sink i.val) ∧
    Poly src (fun x => Stack.matrix fun i j : Fin (d x).dim => (d x).edge i.val j.val) := by
  have n : Poly src (fun x => unary (d x).n) := by
    simpa only [List.length_ofFn] using h.right.left.length
  have ports := h.left.mul (Poly.constant src (unary 2))
  have size : Poly src (fun x => unary (d x).dim) := n.add (ports.add ports)
  let N := fun x => (d x).dim
  have cls := poly_classes (d := fun z : Index N => d z.1) h.underIndex Poly.index
  refine ⟨size, size.tabulate cls.2.1, size.tabulate cls.2.2.1, size.matrix size ?_⟩
  exact poly_edge (d := fun z : Index₂ N N => d z.1.1)
    h.underIndex.underIndex Poly.index.underIndex Poly.index

/-- Serialize the rows and terminal masks using the external machine's
length-delimited format. -/
theorem Poly.coverInput {n : X → ℕ} {E : (x : X) → Closure.Table (n x)}
    {S T : (x : X) → Finset (Fin (n x))}
    (size : Poly src (fun x => unary (n x)))
    (edges : Poly src (fun x => Stack.matrix (Closure.read (E x))))
    (s : Poly src (fun x => OracleMachine.mask (S x)))
    (t : Poly src (fun x => OracleMachine.mask (T x))) :
    Poly src (fun x => OracleMachine.coverInput (n x) (E x) (S x) (T x)) := by
  have head : Poly src (fun x => OracleMachine.unary (n x)) :=
    size.append (Poly.constant src [false])
  have row : Poly (indexed src) (fun z : Index n => List.ofFn (Closure.read (E z.1) z.2)) := by
    apply size.underIndex.tabulate
    exact edges.underIndex.underIndex.getCell size.underIndex.underIndex Poly.index.underIndex Poly.index
  have rs := size.flatten (f := fun x i => OracleMachine.unary (n x) ++ List.ofFn (Closure.read (E x) i))
    (head.underIndex.append row)
  refine (head.append ((head.append rs).append ((head.append s).append (head.append t)))).congr
    (fun _ => rfl) ?_
  intro x
  simp [OracleMachine.coverInput, OracleMachine.seq, OracleMachine.mask, OracleMachine.bits,
    OracleMachine.rows, List.flatMap_def, List.map_ofFn, Function.comp_def]

/-- On valid inputs the emitted set equals the one selected by the
time-limited procedure, including the full terminal universe. -/
private theorem cover_run {P : OracleMachine.Program} {c a n : ℕ}
    (hc : OracleMachine.CoverBound P c a) (E : Closure.Table n) (S T : Finset (Fin n))
    (hl : Preprocess.Loopless E) (hd : Disjoint S T) :
    let code := OracleMachine.coverInput n E S T
    let s := OracleMachine.start P code
    let Z := TimedCover.procedure (OracleMachine.cover P) a n E S T
    S ∪ T ⊆ Z ∧ ∃ k ≤ (code.length+2)^a, ∃ b, Clock.First (OracleMachine.motor P) s k b ∧
      ((OracleMachine.step P)^[k] s).emitted = (OracleMachine.mask Z).reverse := by
  obtain ⟨k,b,Z,h⟩ := hc n E S T
  obtain ⟨first,out,hk,hit,_⟩ := h hl hd
  have h' := OracleMachine.cover_first P n k _ _ _ first out
  have eq : TimedCover.procedure (OracleMachine.cover P) a n E S T = Z := by
    change Clock.First (OracleMachine.cover P).toMotor ((OracleMachine.cover P).init n E S T) k ⟨n,Z⟩ at h'
    simp [TimedCover.procedure, TimedCover.execute, Clock.simulate_first _ h', hk]
  dsimp only
  rw [eq]
  refine ⟨hit, k, hk.trans (Nat.pow_le_pow_left ?_ _), b, first, out⟩
  simp only [OracleMachine.coverInput, OracleMachine.unary, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

section Instance

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Enumerates (G x))

private theorem numbered (h : Poly src (fun x => (Parts.ofInstance (G x) (hg x)).code)) :
    Poly src (fun x => unary (Weights.dim (W x) (H x))) ∧
    Poly src (fun x => OracleMachine.mask (Preprocess.S (G x) (hg x))) ∧
    Poly src (fun x => OracleMachine.mask (Preprocess.T (G x) (hg x))) ∧
    Poly src (fun x => matrix (Closure.read (Preprocess.adjacency (G x) (hg x)))) := by
  obtain ⟨size,s,t,e⟩ := h.network
  refine ⟨size, s.congr (fun _ => rfl) ?_, t.congr (fun _ => rfl) ?_, e.congr (fun _ => rfl) ?_⟩
  · intro x
    exact congrArg List.ofFn (funext (Parts.source_eq (G x) (hg x)))
  · intro x
    exact congrArg List.ofFn (funext (Parts.sink_eq (G x) (hg x)))
  · intro x
    exact congrArg matrix (funext fun i => funext (Parts.edge_eq (G x) (hg x) i))

/-- Taking the interior of a cover leaves all ports retained. -/
private theorem omitted_output (p : Preprocess.Procedure) (x : X)
    (hit : Preprocess.S (G x) (hg x) ∪ Preprocess.T (G x) (hg x) ⊆ Preprocess.output (G x) (hg x) p)
    (i : Fin (Weights.dim (W x) (H x))) :
    (!decide (i ∈ Preprocess.output (G x) (hg x) p)) =
      Weights.omitted (Preprocess.wrap p _ _ (G x) (hg x)) (Weights.vertices (G x) (hg x) i) := by
  obtain ⟨v,rfl⟩ := (Weights.vertices (G x) (hg x)).symm.surjective i
  simp only [Equiv.apply_symm_apply]
  rcases v with v | (q | q)
  · simp [Weights.omitted, Preprocess.wrap]
  · have := hit (Finset.mem_union_left _ (show Preprocess.source (G x) (hg x) q ∈ _ from
      Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩))
    simp [Weights.omitted]
    exact this
  · have := hit (Finset.mem_union_right _ (show Preprocess.sink (G x) (hg x) q ∈ _ from
      Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩))
    simp [Weights.omitted]
    exact this

theorem Poly.torsoOfMask (p : Preprocess.Procedure)
    (h : Poly src (fun x => (Parts.ofInstance (G x) (hg x)).code))
    (hit : ∀ x, Preprocess.S (G x) (hg x) ∪ Preprocess.T (G x) (hg x) ⊆ Preprocess.output (G x) (hg x) p)
    (mask : Poly src (fun x => OracleMachine.mask (Preprocess.output (G x) (hg x) p))) :
    Poly src (fun x => Stack.matrix (Closure.read
      (Weights.torsoTable (G x) (hg x) (Preprocess.wrap p _ _ (G x) (hg x))))) := by
  obtain ⟨size, _, _, edges⟩ := numbered G hg h
  let a x := Weights.omitted (Preprocess.wrap p _ _ (G x) (hg x)) ∘ Weights.vertices (G x) (hg x)
  have keep : Poly src (fun x => List.ofFn (a x)) := by
    apply size.tabulate
    refine (mask.underIndex.getBit Poly.index).not.congr (fun _ => rfl) ?_
    exact fun z => congrArg (fun b => [b]) (omitted_output G hg p z.1 (hit z.1) z.2)
  have e : Poly src (fun x => Stack.matrix fun i j =>
      decide (original (G x) (Weights.vertices (G x) (hg x) i) (Weights.vertices (G x) (hg x) j))) := by
    refine edges.congr (fun _ => rfl) ?_
    intro x
    congr 1
    funext i j
    simp [Preprocess.adjacency]
  exact (keep.pair e).trans Poly.closure

/-- Build the cut-cover input, simulate its certified machine and materialize
the entire torso. The cover bits are retained for subsequent table indexing. -/
theorem Poly.preprocess {P : OracleMachine.Program} {c a : ℕ} (hc : OracleMachine.CoverBound P c a)
    (h : Poly src (fun x => (Parts.ofInstance (G x) (hg x)).code)) :
    let p := TimedCover.procedure (OracleMachine.cover P) a
    Poly src (fun x => pack (OracleMachine.mask (Preprocess.output (G x) (hg x) p))
      (Stack.matrix (Closure.read (Weights.torsoTable (G x) (hg x) (Preprocess.wrap p _ _ (G x) (hg x)))))) := by
  let p := TimedCover.procedure (OracleMachine.cover P) a
  obtain ⟨size,s,t,e⟩ := numbered G hg h
  have run x := cover_run hc _ _ _ (Preprocess.loopless (G x) (hg x)) (Preprocess.disjoint (G x) (hg x))
  have mask : Poly src (fun x => OracleMachine.mask (Preprocess.output (G x) (hg x) p)) :=
    (size.coverInput e s t).trans (Poly.of_machine P a fun x => (run x).2)
  exact mask.pair (Poly.torsoOfMask G hg p h (fun x => (run x).1) mask)

end Instance
end OCT.Stack
