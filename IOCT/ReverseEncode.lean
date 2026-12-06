import IOCT.Encode
import IOCT.PinnedBarrier
import IOCT.ReversePad
import Mathlib.Logic.Equiv.Bool
import OCT.TapeMasks

/-! Polynomial bit-stack construction of the padded bipartite instance.
The input includes the deletion mask and an ordinary outside coloring.
Only the proof of equivalence uses correctness of the coloring. -/
namespace IOCT.ReverseEncode

open OCT OCT.Stack
open Encode (Test join)
open Reverse (Room budget)
open ReversePad (Tag Pad endpoint)

private def pair {A B : Type} {m n : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin n) : A × B ≃ Fin (m*n) :=
  (Equiv.prodCongr a b).trans finProdFinEquiv

private def option {A : Type} {m : ℕ} (e : A ≃ Fin m) : Option A ≃ Fin (m+1) :=
  e.optionCongr.trans (finSuccEquiv m).symm

private def room : Room ≃ Fin 16 :=
  let bit := finTwoEquiv.symm
  let four := (Equiv.sigmaEquivProd _ _).trans (pair bit bit)
  let six := (Equiv.sigmaEquivProd _ _).trans (pair bit (option bit))
  Room.proxyTypeEquiv.symm.trans (join bit (join six (join four four)))

private def anchors : Bool × Bool ≃ Fin 4 :=
  pair finTwoEquiv.symm (Equiv.boolNot.trans finTwoEquiv.symm)

def order (n K : ℕ) := (K+1) * (4+n*17)

def number (n K : ℕ) : Pad n K ≃ Fin (order n K) :=
  pair (Equiv.refl _) (join anchors (pair (Equiv.refl _) (option room)))

def source (n K : ℕ) := number n K (endpoint n K true)
def sink (n K : ℕ) := number n K (endpoint n K false)

theorem source_val (n K : ℕ) : (source n K).val = 0 := rfl
theorem sink_val (n K : ℕ) : (sink n K).val = 1 := rfl

theorem order_le {n : ℕ} (W : Finset (Fin n)) (k : ℕ) :
    order n (budget W k) ≤ (k+5*n+1)*(4+n*17) := by
  unfold order budget
  gcongr
  simpa using Finset.card_le_univ W

theorem order_bound {n k : ℕ} (W : Finset (Fin n)) (small : k ≤ n) :
    order n (budget W k) + 2 ≤ (n+2)^8 := by
  calc
    _ ≤ (k+5*n+1)*(4+n*17)+2 := Nat.add_le_add_right (order_le W k) 2
    _ ≤ (6*n+1)*(4+n*17)+2 := by gcongr; omega
    _ ≤ _ := by
      nlinarith only [Nat.zero_le (n^3), Nat.zero_le (n^4), Nat.zero_le (n^5),
        Nat.zero_le (n^6), Nat.zero_le (n^7), Nat.zero_le (n^8)]

section
variable {n : ℕ} (x : GraphInput n) (W : Finset (Fin n)) (p : Fin n → Bool) (k : ℕ)

def gadget : GraphInput (order n (budget W k)) :=
  GraphInput.ofGraph ((ReversePad.graph x.graph W p (budget W k)).comap (number n _).symm)

theorem gadget_graph :
    (gadget x W p k).graph = (ReversePad.graph x.graph W p (budget W k)).comap (number n _).symm :=
  GraphInput.ofGraph_eq _

theorem bipartite : (gadget x W p k).graph.IsBipartite := by
  rw [gadget_graph]
  exact Pinned.bipartite_comap _ _ (ReversePad.bipartite _ _ _ _)

theorem encoded_iff (ok : ∀ u v, x.graph.Adj u v → u ∉ W → v ∉ W → p u ≠ p v) :
    Pinned.Feasible (gadget x W p k).graph (source n _) (sink n _) (budget W k) ↔
      IOCT.Feasible x.graph k := by
  rw [gadget_graph]
  exact (Pinned.feasible_comap _ (number n _).symm _ _ _).trans
    (ReversePad.reduction x.graph W p ok k).symm

end

variable {X : Type} {src : X → Bits} {n K k : X → ℕ}

/-- The set of rooms and the set of anchors are fixed, independent of
the graph. Finite disjunction therefore suffices for their enumeration. -/
private theorem anyFixed {A : Type} [Fintype A] {p : X → A → Prop}
    (test : ∀ a, Test src (fun x => p x a)) : Test src (fun x => ∃ a, p x a) := by
  classical
  have aux (S : Finset A) : Test src (fun x => ∃ a ∈ S, p x a) := by
    induction S using Finset.induction_on with
    | empty => simpa using Test.const (src := src) False
    | insert a S _ ih => simpa using (test a).either ih
  simpa using aux Finset.univ

private inductive Built (src : X → Bits) (n : X → ℕ) : ((x : X) → Tag (n x)) → Prop
  | anchor (a : Bool × Bool) : Built src n (fun _ => .inl a)
  | vertex {v : (x : X) → Fin (n x)} (hv : Poly src (fun x => unary (v x).val))
      (u : Option Room) : Built src n (fun x => .inr (v x,u))

private theorem Built.pull {v : (x : X) → Tag (n x)} (hv : Built src n v)
    {Y : Type} {s : Y → Bits} (f : Y → X) (back : Poly s (fun y => src (f y))) :
    Built s (n ∘ f) (fun y => v (f y)) := by
  cases hv with
  | anchor a => exact .anchor a
  | vertex h t => exact .vertex (back.trans (h.reindex f)) t

private theorem Built.index {v : (x : X) → Tag (n x)} (hv : Built src n v)
    {i : (x : X) → Fin (K x+1)}
    (hn : Poly src (fun x => unary (n x))) (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => unary (number (n x) (K x) (i x, v x)).val) := by
  have four := Poly.constant src (unary 4)
  have slots := Poly.constant src (unary 17)
  have offset := (four.add (hn.mul slots)).mul hi
  cases hv with
  | anchor a => exact (Poly.constant src (unary (anchors a).val)).add offset
  | vertex h t =>
    have tag := Poly.constant src (unary (option room t).val)
    exact (four.add (tag.add (slots.mul h))).add offset

private theorem exists_tag {n : ℕ} (p : Tag n → Prop) :
    (∃ u, p u) ↔ (∃ a, p (.inl a)) ∨ ∃ i v, p (.inr (i,v)) := by
  constructor
  · rintro ⟨a|⟨i,v⟩,h⟩
    · exact .inl ⟨a,h⟩
    · exact .inr ⟨i,v,h⟩
  · rintro (⟨_,h⟩ | ⟨_,_,h⟩) <;> exact ⟨_,h⟩

/-- A preimage sweep reduces predicates at numbered vertices to predicates
with a fixed tag and unary indices. -/
private theorem at_index {a : (x : X) → Fin (order (n x) (K x))}
    {p : (x : X) → Pad (n x) (K x) → Prop}
    (hn : Poly src (fun x => unary (n x))) (hK : Poly src (fun x => unary (K x)))
    (ha : Poly src (fun x => unary (a x).val))
    (test : ∀ {Y : Type} {s : Y → Bits} (f : Y → X) (v : (y : Y) → Pad (n (f y)) (K (f y))),
      Poly s (fun y => src (f y)) → Poly s (fun y => unary (v y).1.val) →
      Built s (n ∘ f) (fun y => (v y).2) → Test s (fun y => p (f y) (v y))) :
    Test src (fun x => p x ((number _ _).symm (a x))) := by
  let m := fun x => K x+1
  let q := fun x (v : Pad (n x) (K x)) => number _ _ v = a x ∧ p x v
  have run : Test src (fun x => ∃ v, q x v) := by
    simp only [Prod.exists, exists_tag]
    apply Test.anyFin hK.succ
    apply Test.either
    · apply anyFixed
      intro b
      apply anyFixed
      intro c
      let u := (b,c)
      let f := fun z : Index m => z.1
      let v := fun z : Index m => ((z.2, Sum.inl u) : Pad (n z.1) (K z.1))
      have hv : Built (indexed src) (n ∘ f) (fun z => (v z).2) := .anchor u
      exact (Test.eqFin (hv.index hn.underIndex Poly.index) ha.underIndex).both
        (test f v (Poly.refl src).underIndex Poly.index hv)
    · apply Test.anyFin hn.underIndex
      apply anyFixed
      intro u
      let f := fun z : Index₂ m n => z.1.1
      let v := fun z : Index₂ m n => ((z.1.2, Sum.inr (z.2,u)) : Pad (n (f z)) (K (f z)))
      have hv : Built (indexed (indexed src)) (n ∘ f) (fun z => (v z).2) := .vertex Poly.index u
      exact (Test.eqFin (hv.index hn.underIndex.underIndex Poly.index.underIndex)
        ha.underIndex.underIndex).both
        (test f v (Poly.refl src).underIndex.underIndex Poly.index.underIndex hv)
  exact run.congr (fun _ => by simp only [q, ← Equiv.eq_symm_apply, exists_eq_left])

private theorem enabled_test {W : (x : X) → Finset (Fin (n x))}
    (hw : Poly src (fun x => Tape.mask (W x)))
    {i : (x : X) → Fin (K x+1)} {v : (x : X) → Tag (n x)}
    (hi : Poly src (fun x => unary (i x).val)) (hv : Built src n v) :
    Test src (fun x => ReversePad.enabled (W x) (i x, v x)) := by
  have first : Test src (fun x => (i x).val = 0) :=
    ⟨_, hi.beq (Poly.constant src (unary 0)), fun _ => beq_iff_eq⟩
  cases hv with
  | anchor a => exact first.either (Test.const _)
  | @vertex u hu t =>
    have mem : Test src (fun x => u x ∈ W x) :=
      ⟨_, hw.getBit hu, fun _ => by simp⟩
    cases t with
    | none => exact mem.neg.both first
    | some _ => exact mem.both (first.either (Test.const _))

private theorem side_poly {p : (x : X) → Fin (n x) → Bool}
    (hp : Poly src (fun x => List.ofFn (p x))) {v : (x : X) → Tag (n x)} (hv : Built src n v) :
    Poly src (fun x => [ReversePad.side (p x) (v x)]) := by
  cases hv with
  | anchor a => exact Poly.constant src [a.1]
  | vertex hu t =>
    cases t with
    | none => exact hp.getBit hu
    | some u => exact Poly.constant src [u.side]

private theorem wire_test {G : (x : X) → GraphInput (n x)}
    (hn : Poly src (fun x => unary (n x))) (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    {u v : (x : X) → Tag (n x)} (hu : Built src n u) (hv : Built src n v) :
    Test src (fun x => ReversePad.wire (G x).graph (u x) (v x)) := by
  cases hu <;> cases hv
  case anchor.anchor a b => exact Test.const _
  case anchor.vertex => exact Test.const False
  case vertex.anchor t a => cases t <;> exact Test.const _
  case vertex.vertex i hi t j hj s =>
    have adj : Test src (fun x => (G x).graph.Adj (i x) (j x)) :=
      ⟨_, hg.getCell hn hi hj, fun _ => Iff.rfl⟩
    cases t <;> exact ((Test.eqFin hi hj).both (Test.const _)).either (adj.both (Test.const _))

private theorem bits_ne {a b : X → Bool} (ha : Poly src (fun x => [a x]))
    (hb : Poly src (fun x => [b x])) : Test src (fun x => a x ≠ b x) := by
  exact ⟨_, (ha.and hb.not).or (ha.not.and hb), fun x => by
    dsimp
    cases a x <;> cases b x <;> simp⟩

private theorem cell_test (G : (x : X) → GraphInput (n x)) (W : (x : X) → Finset (Fin (n x)))
    (p : (x : X) → Fin (n x) → Bool) (k : X → ℕ)
    (hn : Poly src (fun x => unary (n x))) (hK : Poly src (fun x => unary (budget (W x) (k x))))
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hw : Poly src (fun x => Tape.mask (W x))) (hp : Poly src (fun x => List.ofFn (p x)))
    {a b : (x : X) → Fin (order (n x) (budget (W x) (k x)))}
    (ha : Poly src (fun x => unary (a x).val)) (hb : Poly src (fun x => unary (b x).val)) :
    Poly src (fun x => [Closure.read (gadget (G x) (W x) (p x) (k x)).edges (a x) (b x)]) := by
  let g := fun x => ReversePad.graph (G x).graph (W x) (p x) (budget (W x) (k x))
  apply Test.read
  simp only [gadget_graph]
  apply at_index (p := fun x u => (g x).Adj u ((number _ _).symm (b x))) hn hK ha
  intro Y s f u back hi hu
  apply at_index (p := fun y v => (g (f y)).Adj (u y) v)
    (back.trans (hn.reindex f)) (back.trans (hK.reindex f)) (back.trans (hb.reindex f))
  intro Z t l v prev hj hv
  have left := hu.pull l prev
  have input := prev.trans (back.reindex l)
  have count := input.trans (hn.reindex (f ∘ l))
  have table := input.trans (hg.reindex (f ∘ l))
  have deleted := input.trans (hw.reindex (f ∘ l))
  have color := input.trans (hp.reindex (f ∘ l))
  have eu := enabled_test deleted (prev.trans (hi.reindex l)) left
  have ev := enabled_test deleted hj hv
  have sides := bits_ne (side_poly color left) (side_poly color hv)
  have wire := (wire_test count table left hv).either (wire_test count table hv left)
  exact eu.both (ev.both (sides.both wire))

theorem gadget_poly (G : (x : X) → GraphInput (n x)) (W : (x : X) → Finset (Fin (n x)))
    (p : (x : X) → Fin (n x) → Bool) (hk : ∀ x, k x ≤ n x) :
    Poly (fun x => pack (Tape.input (G x) (k x)) (pack (Tape.mask (W x)) (List.ofFn (p x))))
      (fun x => Tape.input (gadget (G x) (W x) (p x) (k x)) (budget (W x) (k x))) := by
  let inp := fun x => pack (Tape.input (G x) (k x)) (pack (Tape.mask (W x)) (List.ofFn (p x)))
  let m := fun x => order (n x) (budget (W x) (k x))
  have idp := Poly.refl inp
  have hn : Poly inp (fun x => unary (n x)) := idp.left.left.left
  have hg : Poly inp (fun x => matrix (Closure.read (G x).edges)) := idp.left.left.right
  have hw : Poly inp (fun x => Tape.mask (W x)) := idp.right.left
  have hp : Poly inp (fun x => List.ofFn (p x)) := idp.right.right
  have hK : Poly inp (fun x => unary (budget (W x) (k x))) :=
    (idp.left.trans (Encode.unary_budget G hk)).add ((Poly.constant inp (unary 5)).mul hw.maskCard)
  have count : Poly inp (fun x => unary (m x)) :=
    hK.succ.mul ((Poly.constant inp (unary 4)).add (hn.mul (Poly.constant inp (unary 17))))
  let f := fun z : Index₂ m m => z.1.1
  let table := fun x => Closure.read (gadget (G x) (W x) (p x) (k x)).edges
  have cell : Poly (indexed (indexed inp)) (fun z : Index₂ m m => [table (f z) z.1.2 z.2]) :=
    cell_test (fun z => G (f z)) (fun z => W (f z)) (fun z => p (f z)) (k ∘ f)
      hn.underIndex.underIndex hK.underIndex.underIndex hg.underIndex.underIndex hw.underIndex.underIndex
      hp.underIndex.underIndex Poly.index.underIndex Poly.index
  exact (count.pair (count.matrix (f := table) count cell)).pair hK.intNatCast

end IOCT.ReverseEncode
