import OCT.TapeRegion
import OCT.TapeTrial
import OCT.TapeSubset
import OCT.TapeAny

/-! Both sides of a compression step use the increasing order of each
part in the original numbered vertex type. -/
namespace OCT.Tape.Call

open Stack

private abbrev ord {n : ℕ} (s : Finset (Fin n)) := Weights.onOrdered ↥s
private def vertex {n : ℕ} (s : Finset (Fin n)) (i : Fin (Fintype.card ↥s)) := (ord s i).val
private def indices {n : ℕ} (s : Finset (Fin n)) := words (List.ofFn fun i => unary (vertex s i).val)

variable {X : Type} {src : X → Bits} {n : X → ℕ} {s t : (x : X) → Finset (Fin (n x))}

private theorem indices_poly (h : Poly src (fun x => List.ofFn (fun i => decide (i ∈ s x)))) :
    Poly src (fun x => indices (s x)) := by
  apply h.subindices
  · intro x i j hij
    exact onOrdered_strictMono ↥(s x) hij
  · intro x v
    simp only [decide_eq_true_eq]
    constructor
    · intro hv
      exact ⟨(ord (s x)).symm ⟨v,hv⟩, by simp [vertex]⟩
    · rintro ⟨i, rfl⟩
      exact (ord (s x) i).property

private theorem count_poly (h : Poly src (fun x => indices (s x))) :
    Poly src (fun x => unary (Fintype.card ↥(s x))) := by
  simpa only [List.length_ofFn] using h.lenWords

private theorem submatrix_poly {m : (x : X) → Fin (n x) → Fin (n x) → Bool}
    (hn : Poly src (fun x => unary (n x))) (hm : Poly src (fun x => matrix (m x)))
    (hs : Poly src (fun x => indices (s x))) (ht : Poly src (fun x => indices (t x))) :
    Poly src (fun x => matrix fun i j => m x (vertex (s x) i) (vertex (t x) j)) := by
  apply (count_poly hs).matrix (count_poly ht)
  exact hm.underIndex.underIndex.getCell hn.underIndex.underIndex
    (hs.underIndex.underIndex.getIndex Poly.index.underIndex)
    (ht.underIndex.underIndex.getIndex Poly.index)

private def liftBit {k : ℕ} (a : Finset (Fin k)) (f : ↥a → Bool) (v : Fin k) : Bool :=
  if h : v ∈ a then f ⟨v,h⟩ else false

private theorem lift_iff {k : ℕ} (a : Finset (Fin k)) (f : ↥a → Bool) (v : Fin k) :
    liftBit a f v = true ↔ ∃ i, ((vertex a i).val == v.val && f (ord a i)) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, ← Fin.ext_iff]
  constructor
  · unfold liftBit
    split
    · rename_i h
      intro hv
      exact ⟨(ord a).symm ⟨v,h⟩, by simp [vertex], by simpa using hv⟩
    · simp
  · rintro ⟨i, rfl, h⟩
    simpa [liftBit, vertex, (ord a i).property] using h

private theorem lift_poly {u : (x : X) → Fin (n x)} {f : (x : X) → ↥(s x) → Bool}
    (hs : Poly src (fun x => indices (s x))) (hf : Poly src (fun x => List.ofFn (f x ∘ ord (s x))))
    (hu : Poly src (fun x => unary (u x).val)) :
    Poly src (fun x => [liftBit (s x) (f x) (u x)]) := by
  let pred := fun x i => (vertex (s x) i).val == (u x).val && f x (ord (s x) i)
  have h := (count_poly hs).anyFin (p := pred)
    (((hs.underIndex.getIndex Poly.index).beq hu.underIndex).and (hf.underIndex.getBit Poly.index))
  simpa only [pred, ← lift_iff, Bool.decide_eq_true] using h

private theorem wIndices : Poly code (fun p => indices p.seed.1) :=
  indices_poly (Poly.refl code).right.right.left

private theorem hIndices : Poly code (fun p => indices (p.S \ p.seed.1)) := by
  apply indices_poly
  let h := Poly.refl code
  have hn : Poly code (fun p => unary p.x.n) := h.left.left.left
  have hs : Poly code (fun p => mask p.S) := h.right.left
  have hw : Poly code (fun p => mask p.seed.1) := h.right.right.left
  apply hn.tabulate
  have hs' := hs.underIndex.getBit (Poly.index (n := fun p : Call => p.x.n))
  have hw' := hw.underIndex.getBit (Poly.index (n := fun p : Call => p.x.n))
  simpa [Finset.mem_sdiff] using hs'.and hw'.not

/-- Materialize both induced graphs, their cross edges and the base coloring. -/
theorem fullCode_poly : Poly code (fun p => Parts.fullCode p.G p.hg) := by
  have h := Poly.refl code
  have hn : Poly code (fun p => unary p.x.n) := h.left.left.left
  have hm : Poly code (fun p => matrix fun i j => decide (p.x.graph.graph.Adj i j)) := by
    refine h.left.left.right.congr (fun _ => rfl) ?_
    intro p
    congr 1
  have hb : Poly code (fun p => List.ofFn p.seed.2) := h.right.right.right
  have base : Poly code (fun p => List.ofFn fun i => p.seed.2 (vertex (p.S \ p.seed.1) i)) := by
    apply (count_poly hIndices).tabulate
    exact hb.underIndex.getBit (hIndices.underIndex.getIndex Poly.index)
  exact (submatrix_poly hn hm wIndices wIndices).pair ((count_poly wIndices).pair
    (base.pair ((submatrix_poly hn hm hIndices hIndices).pair (submatrix_poly hn hm wIndices hIndices))))

private theorem join_eq (p : Call) (w : p.W → Bool) (h : p.H → Bool) (u : Vertex p.x) :
    decide (u ∈ p.S.filter (fun v => Iterative.join p.S p.seed.1 w h v = true)) =
      (liftBit p.seed.1 w u || liftBit (p.S \ p.seed.1) h u) := by
  by_cases e : u ∈ p.seed.1
  · simp [Iterative.join, liftBit, e, p.valid.1 e]
  · by_cases f : u ∈ p.S <;> simp [Iterative.join, liftBit, e, f]

variable {call : X → Call}

private theorem w_enum (p : Call) : Parts.boundaryEnum p.G p.hg = ord p.seed.1 := by
  apply Equiv.ext
  intro i; rfl
private theorem h_enum (p : Call) : Parts.interiorEnum p.G p.hg = ord (p.S \ p.seed.1) := by
  apply Equiv.ext
  intro i; rfl

private theorem join_poly {w : (x : X) → (call x).W → Bool} {h : (x : X) → (call x).H → Bool}
    (hc : Poly src (fun x => (call x).code))
    (hw : Poly src (fun x => List.ofFn (w x ∘ Parts.boundaryEnum (call x).G (call x).hg)))
    (hh : Poly src (fun x => List.ofFn (h x ∘ Parts.interiorEnum (call x).G (call x).hg))) :
    Poly src (fun x => mask ((call x).S.filter (fun v =>
      Iterative.join (call x).S (call x).seed.1 (w x) (h x) v = true))) := by
  have hn : Poly src (fun x => unary (call x).x.n) := hc.left.left.left
  have wIdx := hc.trans (wIndices.reindex call)
  have hIdx := hc.trans (hIndices.reindex call)
  apply hn.tabulate
  have j := Poly.index (src := src) (n := fun x => (call x).x.n)
  simp only [w_enum] at hw
  simp only [h_enum] at hh
  have wBit := lift_poly wIdx.underIndex hw.underIndex j
  have hBit := lift_poly hIdx.underIndex hh.underIndex j
  simpa only [join_eq] using wBit.or hBit

private theorem assemble_poly {a : (x : X) → Iterative.Assignment (call x).W (call x).H}
    (hc : Poly src (fun x => (call x).code))
    (ha : Poly src (fun x => Parts.assignmentCode (call x).G (call x).hg (a x))) :
    Poly src (fun x => cert (x := (call x).x)
      (Iterative.assemble (call x).S (call x).seed.1 (a x))) := by
  have delete := join_poly hc ha.left ha.right.right.left
  have color := join_poly hc ha.right.left ha.right.right.right
  exact delete.pair color

/-- Reconstruct original vertex labels only for positive answers.
The encodings of timeout and infeasibility already agree. -/
theorem reply_poly {r : (x : X) → Option (Option (Iterative.Assignment (call x).W (call x).H))}
    (hc : Poly src (fun x => (call x).code))
    (hr : Poly src (fun x => Parts.resultCode (call x).G (call x).hg (r x))) :
    Poly src (fun x => reply (x := (call x).x)
      ((r x).map (Option.map (Iterative.assemble (call x).S (call x).seed.1)))) := by
  let yes := fun x => (r x).join.isSome = true
  have test : Poly src (fun x => [decide (yes x)]) := by
    apply (Poly.classify (fun v => v.getD false) hr).congr (fun _ => rfl)
    intro x
    unfold yes
    rcases r x with _ | (_ | a) <;> rfl
  apply test.branch
  · let val := fun z : {x // yes x} => z.val
    let a := fun z : {x // yes x} => (r z.val).join.get z.property
    have e (z : {x // yes x}) : r z.val = some (some (a z)) := by
      have eq : (r z.val).join = some (a z) := (Option.some_get _).symm
      rcases h : r z.val with _ | (_ | b) <;> simp [h] at eq
      exact congrArg (fun t => some (some t)) eq
    have hr' := hr.reindex val
    simp only [val, e, Parts.resultCode] at hr'
    have out := assemble_poly (hc.reindex val) hr'.tail
    apply ((Poly.constant _ [true]).cons out).congr (fun _ => rfl)
    intro z
    rw [e]
    rfl
  · apply (hr.reindex Subtype.val).congr (fun _ => rfl)
    intro z
    have h := z.property
    unfold yes at h
    rcases e : r z.val with _ | (_ | a) <;> simp [e, Parts.resultCode, reply] at *

end OCT.Tape.Call
