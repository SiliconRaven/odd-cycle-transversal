import OCT.TapeAdaptive
import OCT.TapeAny
import OCT.TapeEdgeModel

namespace OCT.Tape.EdgeModel
open Stack

variable {X : Type} {src : X → Bits} {n k : X → ℕ} {G : (x : X) → GraphInput (n x)}
variable {a b : (x : X) → Fin (n x)} {i j : (x : X) → Fin (order (n x) (k x))}

private theorem priv_poly (hn : Poly src (fun x => unary (n x))) (hk : Poly src (fun x => unary (k x)))
    (ha : Poly src (fun x => unary (a x).val)) (hb : Poly src (fun x => unary (b x).val)) :
    Poly src (fun x => unary (priv (k x) (a x) (b x)).val) :=
  (hn.mul hk.succ).add (hb.add (hn.mul ha))

private theorem copy_poly (hk : Poly src (fun x => unary (k x)))
    (ha : Poly src (fun x => unary (a x).val)) (hj : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => [decide (∃ l, j x = copy (k x) (a x) l)]) := by
  let count := fun x => k x+1
  let test := fun x (l : Fin (count x)) => (j x).val == (copy (k x) (a x) l).val
  have idx := Poly.index (src := src) (n := count)
  have cell := hj.underIndex.beq (idx.add ((hk.succ.mul ha).underIndex))
  have all := hk.succ.anyFin (p := test) cell
  simpa only [test, beq_iff_eq, ← Fin.ext_iff] using all

private theorem arc_poly (hn : Poly src (fun x => unary (n x))) (hk : Poly src (fun x => unary (k x)))
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => [decide (arc (G x) (k x) (i x) (j x))]) := by
  let test := fun x (u v : Fin (n x)) => Closure.read (G x).edges u v &&
    ((i x).val == (priv (k x) u v).val &&
      ((j x).val == (priv (k x) v u).val || decide (∃ l, j x = copy (k x) u l)))
  let n' := fun z : Index n => n z.1
  have row := (Poly.index (src := src) (n := n)).underIndex (n := n')
  have col := Poly.index (src := indexed src) (n := n')
  have dim := hn.underIndex (n := n) |>.underIndex (n := n')
  have budget := hk.underIndex (n := n) |>.underIndex (n := n')
  have ih := hi.underIndex (n := n) |>.underIndex (n := n')
  have jh := hj.underIndex (n := n) |>.underIndex (n := n')
  have adj := hg.underIndex.underIndex.getCell dim row col
  have cell := adj.and ((ih.beq (priv_poly dim budget row col)).and
    ((jh.beq (priv_poly dim budget col row)).or (copy_poly budget row jh)))
  have mid := hn.underIndex.anyFin (p := fun z : Index n => test z.1 z.2) cell
  have all := hn.anyFin (p := fun x u => decide (∃ v, test x u v = true)) mid
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ← Fin.ext_iff, decide_eq_true_eq] at all
  exact all

theorem gadget_poly (hn : Poly src (fun x => unary (n x))) (hk : Poly src (fun x => unary (k x)))
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges))) :
    Poly src (fun x => input (gadget (G x) (k x)) (k x)) := by
  let m := fun x => order (n x) (k x)
  have count : Poly src (fun x => unary (m x)) := (hn.mul hk.succ).add (hn.mul hn)
  let m' := fun z : Index m => m z.1
  have row := (Poly.index (src := src) (n := m)).underIndex (n := m')
  have col := Poly.index (src := indexed src) (n := m')
  have dim := hn.underIndex (n := m) |>.underIndex (n := m')
  have budget := hk.underIndex (n := m) |>.underIndex (n := m')
  have adj := hg.underIndex (n := m) |>.underIndex (n := m')
  let f := fun x => Closure.read (gadget (G x) (k x)).edges
  have cell : Poly (indexed (indexed src)) (fun z : Index₂ m m => [f z.1.1 z.1.2 z.2]) := by
    apply ((arc_poly dim budget adj row col).or (arc_poly dim budget adj col row)).congr (fun _ => rfl)
    intro z
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, f, gadget, GraphInput.ofGraph, Closure.read_tabulate]
    rfl
  exact (count.pair (count.matrix (f := f) count cell)).pair hk.intNatCast

/-- The first packed component of a positive vertex certificate contains
one bit per gadget vertex, at offsets 2, 4, 6, ... of the emitted stream. -/
private theorem packed_bit (a b : Bits) (i : ℕ) (hi : i < a.length) :
    (true :: pack a b).getD (2*i+2) false = a.getD i false := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x a ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [pack, Nat.mul_succ] using ih i (by simpa using hi)

def decode {m : ℕ} (x : GraphInput m) (budget : ℕ) (w : Bits) :=
  if w.getD 0 false then true :: matrix (fun u v =>
    Closure.read x.edges u v && (w.getD (2*(priv budget u v).val+2) false ||
      w.getD (2*(priv budget v u).val+2) false))
  else [false]

theorem decode_poly {w : X → Bits}
    (hn : Poly src (fun x => unary (n x))) (hk : Poly src (fun x => unary (k x)))
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges))) (hw : Poly src w) :
    Poly src (fun x => decode (G x) (k x) (w x)) := by
  let f := fun x u v => Closure.read (G x).edges u v &&
    ((w x).getD (2*(priv (k x) u v).val+2) false || (w x).getD (2*(priv (k x) v u).val+2) false)
  let n' := fun z : Index n => n z.1
  have row := (Poly.index (src := src) (n := n)).underIndex (n := n')
  have col := Poly.index (src := indexed src) (n := n')
  have dim := hn.underIndex (n := n) |>.underIndex (n := n')
  have budget := hk.underIndex (n := n) |>.underIndex (n := n')
  have bits := hw.underIndex (n := n) |>.underIndex (n := n')
  have adj := hg.underIndex.underIndex.getCell dim row col
  have two := Poly.constant (indexed (n := n') (indexed (n := n) src)) (unary 2)
  have left := bits.getD (two.mul (priv_poly dim budget row col)).succ.succ
  have right := bits.getD (two.mul (priv_poly dim budget col row)).succ.succ
  have h := hn.matrix (f := f) hn (adj.and (left.or right))
  exact (hw.getD (Poly.constant src (unary 0))).ite ((Poly.constant src [true]).cons h)
    (Poly.constant src [false])

theorem decode_valid {m : ℕ} (x : GraphInput m) (budget : ℕ) (w : Bits)
    (h : ValidOutput (gadget x budget) budget w) : EdgeValidOutput x budget (decode x budget w) := by
  rcases h with ⟨rfl, no⟩ | ⟨a, ok, rfl⟩
  · exact .inl ⟨rfl, fun ⟨D,hD⟩ => no (forward x hD)⟩
  · obtain ⟨hk,hb⟩ := backward x ok
    refine .inr ⟨damage x a.1,hk,hb,?_⟩
    have bit (v : Fin (order m budget)) :
        (true :: pack (mask a.1) (List.ofFn a.2)).getD (2*v.val+2) false = decide (v ∈ a.1) := by
      rw [packed_bit _ _ _ (by simp [mask, v.isLt]), mask, getD_ofFn]
    unfold decode edgeMask
    rw [ite_eq_left (show (true :: _).getD 0 false = true from rfl)]
    congr 2
    funext u v
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, bit, decide_eq_true_eq, damage_mem]
    rfl

end OCT.Tape.EdgeModel
