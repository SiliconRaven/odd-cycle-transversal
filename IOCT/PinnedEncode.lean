import IOCT.Encode
import IOCT.PinnedGraph

/-! Polynomial bit-stack construction with permanently numbered terminals.
Division by the base graph order recovers the copy index. The remainder
is the vertex number used by the selector edge test. -/
namespace IOCT.PinnedEncode

open OCT OCT.Stack Selector
open Encode (Test Sizes)

def order (r h : ℕ) := (budget r h + 1) * Encode.order r h

def number (r h : ℕ) : Pinned.Point r h ≃ Fin (order r h) :=
  (Equiv.prodCongr (Equiv.refl _) (Encode.number r h)).trans finProdFinEquiv

theorem source_val (r h : ℕ) : (number r h (Pinned.source r h)).val = 0 := rfl

theorem sink_val (r h : ℕ) : (number r h (Pinned.sink r h)).val = 1 := rfl

theorem order_bound {r n : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    order r (Nat.clog 2 n) + 2 ≤ (n+2)^10 := by
  let h := Nat.clog 2 n
  have hb : budget r h + 1 ≤ Encode.order r h := by unfold Encode.order; omega
  have ho := Encode.order_bound hn hr
  calc
    _ ≤ (Encode.order r h + 2) * (Encode.order r h + 2) := by
      change (budget r h + 1) * Encode.order r h + 2 ≤ _
      nlinarith only [Nat.mul_le_mul_right (Encode.order r h) hb]
    _ ≤ (n+2)^5 * (n+2)^5 := Nat.mul_le_mul ho ho
    _ = _ := (pow_add _ 5 5).symm

section
variable {r h : ℕ} (C : Conflict r h) [∀ i x j y, Decidable (C i x j y)]

private instance : DecidableRel (Pinned.graph C).Adj := by
  intro p q
  unfold Pinned.graph Pinned.enabled Pinned.step
  infer_instance

def gadget : GraphInput (order r h) :=
  GraphInput.ofGraph ((Pinned.graph C).comap (number r h).symm)

theorem gadget_graph : (gadget C).graph = (Pinned.graph C).comap (number r h).symm :=
  GraphInput.ofGraph_eq _

end

variable {X : Type} {src : X → Bits} {n r h : X → ℕ}

private theorem vertex_eq {a b : (x : X) → Vtx (r x) (h x)}
    (ha : Poly src (fun x => unary (Encode.number _ _ (a x)).val))
    (hb : Poly src (fun x => unary (Encode.number _ _ (b x)).val)) :
    Test src (fun x => a x = b x) :=
  (Test.eqFin ha hb).congr (fun _ => Equiv.apply_eq_iff_eq _)

private theorem base_index (size : Sizes src r h) {a : (x : X) → Fin (order (r x) (h x))}
    (ha : Poly src (fun x => unary (a x).val)) :
    Poly src (fun x => unary (Encode.number _ _ ((number _ _).symm (a x)).2).val) := by
  apply (ha.umod size.order).congr (fun _ => rfl)
  intro x
  let i : Fin (Encode.order (r x) (h x)) := Fin.modNat (a x)
  change unary i.val = unary (Encode.number _ _ ((Encode.number _ _).symm i)).val
  rw [Equiv.apply_symm_apply]

private theorem cell_test (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x)
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hn : Poly src (fun x => unary (n x))) (size : Sizes src r (fun x => Nat.clog 2 (n x)))
    {a b : (x : X) → Fin (order (r x) (Nat.clog 2 (n x)))}
    (ha : Poly src (fun x => unary (a x).val)) (hb : Poly src (fun x => unary (b x).val)) :
    Poly src (fun x => [Closure.read (gadget (Clique.clash (G x).graph (hp x))).edges (a x) (b x)]) := by
  let C := fun x => Clique.clash (r := r x) (G x).graph (hp x)
  let depth := fun x => Nat.clog 2 (n x)
  let known := fun (u : (x : X) → Vtx (r x) (depth x)) =>
    Poly src (fun x => unary (Encode.number _ _ (u x)).val)
  have z : known (fun _ => .z) := Poly.constant src (unary 0)
  have lo : known (fun _ => .t false) := Poly.constant src (unary 1)
  have hi : known (fun _ => .t true) := Poly.constant src (unary 2)
  have enabled (i : (x : X) → Fin (order (r x) (depth x)))
      (idx : Poly src (fun x => unary (i x).val)) :
      Test src (fun x => Pinned.enabled (C x) ((number _ _).symm (i x))) := by
    have block := (idx.div size.order).beq (Poly.constant src (unary 0))
    have first : Test src (fun x => ((number _ _).symm (i x)).1.val = 0) :=
      ⟨_, block, fun _ => beq_iff_eq⟩
    exact first.either (Encode.vertex_edge G hp hg hn size z (base_index size idx))
  have step (u v : (x : X) → Vtx (r x) (depth x)) (hu : known u) (hv : known v) :
      Test src (fun x => Pinned.step (C x) (u x) (v x)) := by
    have atZ := vertex_eq hu z
    have root := Encode.vertex_edge G hp hg hn size lo hv
    have arc := Encode.vertex_edge G hp hg hn size hu hv
    exact (atZ.both (root.both (vertex_eq hv hi).neg)).either
      (atZ.neg.both ((vertex_eq hu lo).neg.both arc))
  have left := base_index size ha
  have right := base_index size hb
  apply Test.read
  simp only [gadget_graph]
  exact (enabled a ha).both ((enabled b hb).both
    ((step _ _ left right).either (step _ _ right left)))

theorem gadget_poly (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x) (hr : ∀ x, r x ≤ n x) :
    Poly (fun x => Tape.input (G x) (r x))
      (fun x => Tape.input (gadget (Clique.clash (r := r x) (G x).graph (hp x)))
        (budget (r x) (Nat.clog 2 (n x)))) := by
  let inp := fun x => Tape.input (G x) (r x)
  let m := fun x => order (r x) (Nat.clog 2 (n x))
  have idp := Poly.refl inp
  have hn : Poly inp (fun x => unary (n x)) := idp.left.left
  have hg : Poly inp (fun x => matrix (Closure.read (G x).edges)) := idp.left.right
  have sizes := Encode.input_sizes G hp hr
  have count : Poly inp (fun x => unary (m x)) := sizes.budget.succ.mul sizes.order
  let f := fun z : Index₂ m m => z.1.1
  let table := fun x => Closure.read (gadget (Clique.clash (r := r x) (G x).graph (hp x))).edges
  have cell : Poly (indexed (indexed inp)) (fun z : Index₂ m m => [table (f z) z.1.2 z.2]) :=
    cell_test (fun z => G (f z)) (fun z => hp (f z)) hg.underIndex.underIndex
      hn.underIndex.underIndex (sizes.pull f idp.underIndex.underIndex) Poly.index.underIndex Poly.index
  exact (count.pair (count.matrix (f := table) count cell)).pair sizes.budget.intNatCast

end IOCT.PinnedEncode
