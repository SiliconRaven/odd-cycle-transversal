import IOCT.ForwardGraph
import IOCT.Encode

/-! Polynomial bit-stack encoding of the fixed-terminal reduction. -/
namespace IOCT.Forward
open OCT OCT.Stack
open Encode (Test)

def order (n : ℕ) := 2 + ((n+2)*2 + (n+n))

private abbrev Blocks (n : ℕ) := Bool ⊕ (Fin (n+2) × Bool) ⊕ Fin n ⊕ Fin n

private def blocks (n : ℕ) : Site n ≃ Blocks n where
  toFun
    | .z => .inl false
    | .bridge => .inl true
    | .pad a b => .inr (.inl (a,b))
    | .old u => .inr (.inr (.inl u))
    | .ref u => .inr (.inr (.inr u))
  invFun
    | .inl false => .z
    | .inl true => .bridge
    | .inr (.inl (a,b)) => .pad a b
    | .inr (.inr (.inl u)) => .old u
    | .inr (.inr (.inr u)) => .ref u
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (_|_) | ⟨a,b⟩ | u | u <;> rfl

private def join {A B : Type} {m n : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin n) : A ⊕ B ≃ Fin (m+n) :=
  (Equiv.sumCongr a b).trans finSumFinEquiv

def number (n : ℕ) : Site n ≃ Fin (order n) :=
  (blocks n).trans (join finTwoEquiv.symm (join
    ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv) finSumFinEquiv))

section
variable {n : ℕ} (G : GraphInput n) (s t : Fin n)

private instance : DecidableRel (edge G.graph s t) := fun u v => by
  cases u <;> cases v <;> unfold edge <;> infer_instance

private instance : DecidableRel (graph G.graph s t).Adj :=
  fun u v => inferInstanceAs (Decidable (edge G.graph s t u v ∨ edge G.graph s t v u))

def gadget : GraphInput (order n) := GraphInput.ofGraph ((graph G.graph s t).comap (number n).symm)

theorem gadget_graph : (gadget G s t).graph = (graph G.graph s t).comap (number n).symm :=
  GraphInput.ofGraph_eq _

private theorem edge_iff (u v : Site n) :
    edge G.graph s t u v ↔
      (u = .z ∧ (v = .bridge ∨ v = .old s ∨ v = .old t ∨ ∃ i, v = .ref i)) ∨
      (u = .bridge ∧ (v = .old t ∨ v = .ref t)) ∨
      (u = .old s ∧ v = .ref s) ∨
      (∃ a, (v = .pad a false ∧ (u = .z ∨ u = .pad a true)) ∨
            (v = .pad a true ∧ (u = .z ∨ u = .pad a false))) ∨
      ∃ i j, G.graph.Adj i j ∧ ((u = .old i ∧ v = .old j) ∨ (u = .ref i ∧ v = .ref j)) := by
  cases u <;> cases v <;> simp [edge] <;> grind

end

variable {X : Type} {src : X → Bits} {n k : X → ℕ}

private theorem anyFin {p : (x : X) → Fin (n x) → Prop}
    (hn : Poly src (fun x => unary (n x)))
    (hp : Test (indexed src) (fun z : Index n => p z.1 z.2)) :
    Test src (fun x => ∃ i, p x i) := by
  obtain ⟨b,hb,ok⟩ := hp
  refine ⟨_, hn.anyFin (p := fun x i => b ⟨x,i⟩) hb, fun x => ?_⟩
  simp only [decide_eq_true_eq, ok]

private def Known (src : X → Bits) (a : (x : X) → Site (n x)) :=
  Poly src (fun x => unary (number _ (a x)).val)

private theorem Known.eq {a b : (x : X) → Site (n x)}
    (ha : Known src a) (hb : Known src b) : Test src (fun x => a x = b x) :=
  (Test.eqFin ha hb).congr (fun _ => Equiv.apply_eq_iff_eq _)

private theorem Known.idx {m : X → ℕ} {a : (x : X) → Site (n x)} (ha : Known src a) :
    Known (indexed src) (fun z : Index m => a z.1) :=
  Poly.underIndex ha

private theorem Known.old {i : (x : X) → Fin (n x)}
    (hn : Poly src (fun x => unary (n x))) (hi : Poly src (fun x => unary (i x).val)) :
    Known src (fun x => Site.old (i x)) :=
  (Poly.constant src (unary 2)).add ((hn.succ.succ.mul (Poly.constant src (unary 2))).add hi)

private theorem Known.ref {i : (x : X) → Fin (n x)}
    (hn : Poly src (fun x => unary (n x))) (hi : Poly src (fun x => unary (i x).val)) :
    Known src (fun x => Site.ref (i x)) :=
  (Poly.constant src (unary 2)).add ((hn.succ.succ.mul (Poly.constant src (unary 2))).add (hn.add hi))

private theorem edge_test (G : (x : X) → GraphInput (n x)) (s t : (x : X) → Fin (n x))
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hn : Poly src (fun x => unary (n x)))
    (hs : Poly src (fun x => unary (s x).val)) (ht : Poly src (fun x => unary (t x).val))
    {u v : (x : X) → Site (n x)} (hu : Known src u) (hv : Known src v) :
    Test src (fun x => edge (G x).graph (s x) (t x) (u x) (v x)) := by
  have z : Known src (fun x => Site.z (n := n x)) := Poly.constant src (unary 0)
  have bridge : Known src (fun x => Site.bridge (n := n x)) := Poly.constant src (unary 1)
  simp only [edge_iff]
  apply Test.either
  · apply (hu.eq z).both
    apply (hv.eq bridge).either
    apply (hv.eq (Known.old hn hs)).either
    apply (hv.eq (Known.old hn ht)).either
    exact anyFin hn (hv.idx.eq (Known.ref hn.underIndex Poly.index))
  apply Test.either ((hu.eq bridge).both ((hv.eq (Known.old hn ht)).either (hv.eq (Known.ref hn ht))))
  apply Test.either ((hu.eq (Known.old hn hs)).both (hv.eq (Known.ref hn hs)))
  apply Test.either
  · apply anyFin hn.succ.succ
    have pad (b : Bool) : Known (indexed src) (fun y : Index (fun x => n x + 2) =>
        Site.pad y.2 b) := by
      have two := Poly.constant (indexed (n := fun x => n x + 2) src) (unary 2)
      exact two.add ((Poly.constant _ (unary (finTwoEquiv.symm b).val)).add (two.mul Poly.index))
    exact ((hv.idx.eq (pad false)).both ((hu.idx.eq z.idx).either (hu.idx.eq (pad true)))).either
      ((hv.idx.eq (pad true)).both ((hu.idx.eq z.idx).either (hu.idx.eq (pad false))))
  · apply anyFin hn
    apply anyFin hn.underIndex
    apply Test.both
    · exact ⟨_, hg.underIndex.underIndex.getCell hn.underIndex.underIndex
        Poly.index.underIndex Poly.index, fun _ => Iff.rfl⟩
    apply Test.either
    · exact (hu.idx.idx.eq (Known.old hn.underIndex.underIndex Poly.index.underIndex)).both
        (hv.idx.idx.eq (Known.old hn.underIndex.underIndex Poly.index))
    · exact (hu.idx.idx.eq (Known.ref hn.underIndex.underIndex Poly.index.underIndex)).both
        (hv.idx.idx.eq (Known.ref hn.underIndex.underIndex Poly.index))

/-- Construct the new adjacency matrix and increment the capped binary budget.
The stack program uses only the order, input matrix and budget. -/
theorem gadget_poly (G : (x : X) → GraphInput (n x)) (s t : (x : X) → Fin (n x))
    (hs : ∀ x, (s x).val = 0) (ht : ∀ x, (t x).val = 1) :
    Poly (fun x => Tape.input (G x) (k x))
      (fun x => Tape.input (gadget (G x) (s x) (t x)) (min (k x) (n x) + 1)) := by
  let inp := fun x => Tape.input (G x) (k x)
  have idp := Poly.refl inp
  have hn : Poly inp (fun x => unary (n x)) := idp.left.left
  have hg : Poly inp (fun x => matrix (Closure.read (G x).edges)) := idp.left.right
  have ha : Poly inp (fun x => unary (s x).val) := by simp only [hs]; exact Poly.constant _ _
  have hb : Poly inp (fun x => unary (t x).val) := by simp only [ht]; exact Poly.constant _ _
  let m := fun x => order (n x)
  have two := Poly.constant inp (unary 2)
  have hm : Poly inp (fun x => unary (m x)) := two.add ((hn.succ.succ.mul two).add (hn.add hn))
  let f := fun z : Index₂ m m => z.1.1
  let table := fun x => Closure.read (gadget (G x) (s x) (t x)).edges
  have cell : Poly (indexed (indexed inp)) (fun z : Index₂ m m => [table (f z) z.1.2 z.2]) := by
    let u := fun z : Index₂ m m => (number _).symm z.1.2
    let v := fun z : Index₂ m m => (number _).symm z.2
    have hu : Known (indexed (indexed inp)) u := by
      simp only [Known, u, Equiv.apply_symm_apply]
      exact Poly.index.underIndex
    have hv : Known (indexed (indexed inp)) v := by
      simp only [Known, v, Equiv.apply_symm_apply]
      exact Poly.index
    apply Test.read
    simp only [gadget_graph]
    exact (edge_test _ _ _ hg.underIndex.underIndex hn.underIndex.underIndex
      ha.underIndex.underIndex hb.underIndex.underIndex hu hv).either
      (edge_test _ _ _ hg.underIndex.underIndex hn.underIndex.underIndex
        ha.underIndex.underIndex hb.underIndex.underIndex hv hu)
  have cap : Poly inp (fun x => unary (min (k x) (n x))) := by
    refine hn.of_lt_test (fun _ => min_le_right _ _) ?_
    intro Y a g j pre idx
    have bin : Poly a (fun y => enc (k (g y) : ℤ)) := pre.right
    have top := (pre.trans (hn.reindex g)).intNatCast
    simpa [lt_min_iff, Bool.decide_and] using
      (idx.intNatCast.intLt bin).and (idx.intNatCast.intLt top)
  exact (hm.pair (hm.matrix (f := table) hm cell)).pair cap.succ.intNatCast

end IOCT.Forward
