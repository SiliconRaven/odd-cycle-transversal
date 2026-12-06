import IOCT.Basic
import IOCT.Selector
import OCT.TapeAdaptive
import OCT.TapeAny

/-! An explicit numbering and fixed polynomial bit-stack reduction for the binary selector. -/

namespace IOCT.Encode

open OCT OCT.Stack Selector

def order (r h : ℕ) :=
  1 + (2 + ((budget r h + 1)*2 + (r*((2*2^h-1)*2) + (r*((2^h-1)*2) + r*(2^h*2)))))

private abbrev Blocks (r h : ℕ) :=
  Fin 1 ⊕ Bool ⊕ (Fin (budget r h+1) × Bool) ⊕ (Fin r × Tree.Node h × Bool) ⊕
    (Fin r × Tree.Fork h × Bool) ⊕ (Fin r × Tree.Label h × Bool)

private def blocks (r h : ℕ) : Vtx r h ≃ Blocks r h where
  toFun
    | .z => .inl 0
    | .t b => .inr (.inl b)
    | .pad a b => .inr (.inr (.inl (a,b)))
    | .signal i x b => .inr (.inr (.inr (.inl (i,x,b))))
    | .middle i x b => .inr (.inr (.inr (.inr (.inl (i,x,b)))))
    | .flag i y b => .inr (.inr (.inr (.inr (.inr (i,y,b)))))
  invFun
    | .inl _ => .z
    | .inr (.inl b) => .t b
    | .inr (.inr (.inl (a,b))) => .pad a b
    | .inr (.inr (.inr (.inl (i,x,b)))) => .signal i x b
    | .inr (.inr (.inr (.inr (.inl (i,x,b))))) => .middle i x b
    | .inr (.inr (.inr (.inr (.inr (i,y,b))))) => .flag i y b
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with i | b | ⟨a,b⟩ | ⟨i,x,b⟩ | ⟨i,x,b⟩ | ⟨i,y,b⟩
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    all_goals rfl

private def pairBit (d : ℕ) : Fin d × Bool ≃ Fin (d*2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

private def triple (r d : ℕ) : Fin r × Fin d × Bool ≃ Fin (r*(d*2)) :=
  (Equiv.prodCongr (Equiv.refl _) (pairBit d)).trans finProdFinEquiv

def join {A B : Type} {m n : ℕ} (a : A ≃ Fin m) (b : B ≃ Fin n) : A ⊕ B ≃ Fin (m+n) :=
  (Equiv.sumCongr a b).trans finSumFinEquiv

def number (r h : ℕ) : Vtx r h ≃ Fin (order r h) :=
  (blocks r h).trans (join (Equiv.refl _) (join finTwoEquiv.symm (join (pairBit _)
    (join (triple _ _) (join (triple _ _) (triple _ _))))))

section
variable {r h : ℕ} (C : Conflict r h) [∀ i x j y, Decidable (C i x j y)]

instance : DecidableRel (Selector.edge C) := fun u v => by
  cases u <;> cases v <;> unfold Selector.edge <;> infer_instance

private instance : DecidableRel (Selector.graph C).Adj :=
  fun u v => inferInstanceAs (Decidable (Selector.edge C u v ∨ Selector.edge C v u))

def gadget : GraphInput (order r h) :=
  GraphInput.ofGraph ((Selector.graph C).comap (number r h).symm)

theorem gadget_graph : (gadget C).graph = (Selector.graph C).comap (number r h).symm :=
  GraphInput.ofGraph_eq _

end

variable {X : Type} {src : X → Bits} {r h n : X → ℕ}

structure Sizes (src : X → Bits) (r h : X → ℕ) : Prop where
  selectors : Poly src (fun x => unary (r x))
  depth : Poly src (fun x => unary (h x))
  labels : Poly src (fun x => unary (2^h x))

theorem Sizes.budget (s : Sizes src r h) :
    Poly src (fun x => unary (Selector.budget (r x) (h x))) :=
  (Poly.constant src (unary 1)).add (s.selectors.mul s.depth.succ.succ)

private theorem Sizes.nodes (s : Sizes src r h) :
    Poly src (fun x => unary (2*2^h x-1)) :=
  ((Poly.constant src (unary 2)).mul s.labels).sub (Poly.constant src (unary 1))

private theorem Sizes.forks (s : Sizes src r h) :
    Poly src (fun x => unary (2^h x-1)) :=
  s.labels.sub (Poly.constant src (unary 1))

theorem Sizes.order (s : Sizes src r h) :
    Poly src (fun x => unary (Encode.order (r x) (h x))) := by
  have two := Poly.constant src (unary 2)
  exact (Poly.constant src (unary 1)).add (two.add ((s.budget.succ.mul two).add
    ((s.selectors.mul (s.nodes.mul two)).add
      ((s.selectors.mul (s.forks.mul two)).add (s.selectors.mul (s.labels.mul two))))))

theorem Sizes.pull {Y : Type} {u : Y → Bits} (s : Sizes src r h)
    (f : Y → X) (hu : Poly u (fun y => src (f y))) : Sizes u (r ∘ f) (h ∘ f) :=
  ⟨hu.trans (s.selectors.reindex f), hu.trans (s.depth.reindex f), hu.trans (s.labels.reindex f)⟩

/-- A fixed kind of vertex whose coordinates are available to the stack program. -/
private inductive Built (src : X → Bits) (r h : X → ℕ) : ((x : X) → Vtx (r x) (h x)) → Prop
  | z : Built src r h (fun _ => .z)
  | t (b : Bool) : Built src r h (fun _ => .t b)
  | pad {a : (x : X) → Fin (budget (r x) (h x)+1)} (ha : Poly src (fun x => unary (a x).val))
      (b : Bool) : Built src r h (fun x => .pad (a x) b)
  | signal {i : (x : X) → Fin (r x)} {v : (x : X) → Tree.Node (h x)}
      (hi : Poly src (fun x => unary (i x).val)) (hv : Poly src (fun x => unary (v x).val))
      (b : Bool) : Built src r h (fun x => .signal (i x) (v x) b)
  | middle {i : (x : X) → Fin (r x)} {v : (x : X) → Tree.Fork (h x)}
      (hi : Poly src (fun x => unary (i x).val)) (hv : Poly src (fun x => unary (v x).val))
      (b : Bool) : Built src r h (fun x => .middle (i x) (v x) b)
  | flag {i : (x : X) → Fin (r x)} {v : (x : X) → Tree.Label (h x)}
      (hi : Poly src (fun x => unary (i x).val)) (hv : Poly src (fun x => unary (v x).val))
      (b : Bool) : Built src r h (fun x => .flag (i x) (v x) b)

private theorem Built.pull {Y : Type} {u : Y → Bits} {v : (x : X) → Vtx (r x) (h x)}
    (hv : Built src r h v) (f : Y → X) (hu : Poly u (fun y => src (f y))) :
    Built u (r ∘ f) (h ∘ f) (fun y => v (f y)) := by
  cases hv with
  | z => exact .z
  | t b => exact .t b
  | pad a b => exact .pad (hu.trans (a.reindex f)) b
  | signal i x b => exact .signal (hu.trans (i.reindex f)) (hu.trans (x.reindex f)) b
  | middle i x b => exact .middle (hu.trans (i.reindex f)) (hu.trans (x.reindex f)) b
  | flag i x b => exact .flag (hu.trans (i.reindex f)) (hu.trans (x.reindex f)) b

private theorem Built.index {v : (x : X) → Vtx (r x) (h x)} (hv : Built src r h v)
    (s : Sizes src r h) : Poly src (fun x => unary (number (r x) (h x) (v x)).val) := by
  have one := Poly.constant src (unary 1)
  have two := Poly.constant src (unary 2)
  have pads := s.budget.succ.mul two
  have nodes := s.nodes.mul two
  have forks := s.forks.mul two
  have labels := s.labels.mul two
  have bit := fun b : Bool => Poly.constant src (unary (finTwoEquiv.symm b).val)
  cases hv with
  | z => exact Poly.constant src (unary 0)
  | t b => exact one.add (bit b)
  | pad a b => exact one.add (two.add ((bit b).add (two.mul a)))
  | signal i v b =>
    have ix := ((bit b).add (two.mul v)).add (nodes.mul i)
    exact one.add (two.add (pads.add ix))
  | middle i v b =>
    have ix := ((bit b).add (two.mul v)).add (forks.mul i)
    exact one.add (two.add (pads.add ((s.selectors.mul nodes).add ix)))
  | flag i v b =>
    have ix := ((bit b).add (two.mul v)).add (labels.mul i)
    exact one.add (two.add (pads.add ((s.selectors.mul nodes).add ((s.selectors.mul forks).add ix))))

def Test (src : X → Bits) (p : X → Prop) :=
  ∃ b : X → Bool, Poly src (fun x => [b x]) ∧ ∀ x, b x = true ↔ p x

namespace Test

variable {p q : X → Prop}

theorem congr (hp : Test src p) (eq : ∀ x, p x ↔ q x) : Test src q := by
  obtain ⟨b, hb, ok⟩ := hp
  exact ⟨b, hb, fun x => (ok x).trans (eq x)⟩

theorem const (a : Prop) : Test src (fun _ => a) := by
  classical
  exact ⟨fun _ => decide a, Poly.constant _ _, by simp⟩

theorem both (hp : Test src p) (hq : Test src q) : Test src (fun x => p x ∧ q x) := by
  obtain ⟨b, hb, ok⟩ := hp
  obtain ⟨d, hd, valid⟩ := hq
  exact ⟨_, hb.and hd, fun x => by simp [ok, valid]⟩

theorem either (hp : Test src p) (hq : Test src q) : Test src (fun x => p x ∨ q x) := by
  obtain ⟨b, hb, ok⟩ := hp
  obtain ⟨d, hd, valid⟩ := hq
  exact ⟨_, hb.or hd, fun x => by simp [ok, valid]⟩

theorem neg (hp : Test src p) : Test src (fun x => ¬ p x) := by
  obtain ⟨b, hb, ok⟩ := hp
  exact ⟨_, hb.not, fun x => by simp [← ok]⟩

theorem eqFin {i j : (x : X) → Fin (n x)}
    (hi : Poly src (fun x => unary (i x).val)) (hj : Poly src (fun x => unary (j x).val)) :
    Test src (fun x => i x = j x) :=
  ⟨_, hi.beq hj, fun _ => by simp [Fin.ext_iff]⟩

private theorem anyBit {p : X → Bool → Prop} (hp : ∀ b, Test src (fun x => p x b)) :
    Test src (fun x => ∃ b, p x b) :=
  ((hp false).either (hp true)).congr (fun _ => by simp)

theorem anyFin {p : (x : X) → Fin (n x) → Prop} (hn : Poly src (fun x => unary (n x)))
    (hp : Test (indexed src) (fun z : Index n => p z.1 z.2)) :
    Test src (fun x => ∃ i, p x i) := by
  obtain ⟨b,hb,ok⟩ := hp
  refine ⟨_, hn.anyFin (p := fun x i => b ⟨x,i⟩) hb, fun x => ?_⟩
  simp only [decide_eq_true_eq, ok]

end Test

private theorem anyPort {p : (x : X) → Fin (r x) → Fin (n x) → Bool → Prop}
    (hr : Poly src (fun x => unary (r x))) (hn : Poly src (fun x => unary (n x)))
    (hp : ∀ {Y : Type} {s : Y → Bits} (f : Y → X)
      (i : (y : Y) → Fin (r (f y))) (v : (y : Y) → Fin (n (f y))) (b : Bool),
      Poly s (fun y => src (f y)) → Poly s (fun y => unary (i y).val) →
      Poly s (fun y => unary (v y).val) → Test s (fun y => p (f y) (i y) (v y) b)) :
    Test src (fun x => ∃ i v b, p x i v b) := by
  apply Test.anyFin hr
  apply Test.anyFin hn.underIndex
  apply Test.anyBit
  intro b
  exact hp (fun z : Index₂ r n => z.1.1) (fun z => z.1.2) (fun z => z.2) b
    (Poly.refl src).underIndex.underIndex Poly.index.underIndex Poly.index

private theorem exists_vertex {r h : ℕ} (p : Vtx r h → Prop) :
    (∃ v, p v) ↔ p .z ∨ (∃ b, p (.t b)) ∨ (∃ a b, p (.pad a b)) ∨
      (∃ i v b, p (.signal i v b)) ∨ (∃ i v b, p (.middle i v b)) ∨ (∃ i v b, p (.flag i v b)) := by
  constructor
  · rintro ⟨v, hv⟩
    cases v with
    | z => exact .inl hv
    | t b => exact .inr (.inl ⟨b,hv⟩)
    | pad a b => exact .inr (.inr (.inl ⟨a,b,hv⟩))
    | signal i v b => exact .inr (.inr (.inr (.inl ⟨i,v,b,hv⟩)))
    | middle i v b => exact .inr (.inr (.inr (.inr (.inl ⟨i,v,b,hv⟩))))
    | flag i v b => exact .inr (.inr (.inr (.inr (.inr ⟨i,v,b,hv⟩))))
  · rintro (hv | ⟨_,hv⟩ | ⟨_,_,hv⟩ | ⟨_,_,_,hv⟩ | ⟨_,_,_,hv⟩ | ⟨_,_,_,hv⟩) <;> exact ⟨_,hv⟩

/-- Sweep each coordinate block separately. The callback is only used on
vertices whose kind and side are fixed and whose remaining indices are unary. -/
private theorem anyVertex {p : (x : X) → Vtx (r x) (h x) → Prop} (size : Sizes src r h)
    (test : ∀ {Y : Type} {s : Y → Bits} (f : Y → X)
      (v : (y : Y) → Vtx (r (f y)) (h (f y))),
      Poly s (fun y => src (f y)) → Built s (r ∘ f) (h ∘ f) v →
      Test s (fun y => p (f y) (v y))) :
    Test src (fun x => ∃ v, p x v) := by
  simp only [exists_vertex]
  apply Test.either (test id _ (Poly.refl _) .z)
  apply Test.either (Test.anyBit (fun b => test id _ (Poly.refl _) (.t b)))
  apply Test.either
  · apply Test.anyFin size.budget.succ
    apply Test.anyBit
    intro b
    exact test (fun z : Index (fun x => budget (r x) (h x)+1) => z.1) _
      (Poly.refl src).underIndex (.pad Poly.index b)
  apply Test.either
  · apply anyPort size.selectors size.nodes
    intro Y s f i v b hu hi hv
    exact test f _ hu (.signal hi hv b)
  apply Test.either
  · apply anyPort size.selectors size.forks
    intro Y s f i v b hu hi hv
    exact test f _ hu (.middle hi hv b)
  · apply anyPort size.selectors size.labels
    intro Y s f i v b hu hi hv
    exact test f _ hu (.flag hi hv b)

private theorem edge_test {C : (x : X) → Conflict (r x) (h x)}
    (clash : ∀ (i j : (x : X) → Fin (r x)) (a b : (x : X) → Tree.Label (h x)),
      Poly src (fun x => unary (a x).val) → Poly src (fun x => unary (b x).val) →
      Test src (fun x => C x (i x) (a x) (j x) (b x)))
    (size : Sizes src r h) {u v : (x : X) → Vtx (r x) (h x)}
    (hu : Built src r h u) (hv : Built src r h v) :
    Test src (fun x => edge (C x) (u x) (v x)) := by
  cases hu <;> cases hv <;> simp only [Selector.edge] <;> try exact Test.const _
  case pad.pad a b _ a' b' => exact (Test.eqFin a a').both (Test.const _)
  case t.signal b _ _ i v d =>
    apply Test.both (Test.const _)
    apply Test.both _ (Test.const _)
    exact Test.eqFin v (Poly.constant src (unary 0))
  case signal.signal i u b _ _ j v d | middle.middle i u b _ _ j v d =>
    exact (Test.eqFin i j).both ((Test.eqFin u v).both (Test.const _))
  case middle.signal i u b _ _ j v d =>
    apply Test.both (Test.eqFin i j)
    apply Test.both (Test.const _)
    apply Test.either
    · exact Test.eqFin v u
    · exact Test.eqFin v (((Poly.constant src (unary 2)).mul u).succ.add
        (Poly.constant src (unary b.toNat)))
  case flag.signal i u b _ _ j v d =>
    apply Test.both (Test.eqFin i j)
    apply Test.both (Test.const _)
    exact Test.eqFin v (size.forks.add u)
  case flag.flag i u b _ _ j v d =>
    apply Test.both (Test.const _)
    apply Test.both (Test.const _)
    exact (Test.eqFin i j).neg.both (clash _ _ _ _ u v)

private theorem clash_test (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x)
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hn : Poly src (fun x => unary (n x)))
    (i j : (x : X) → Fin (r x)) (a b : (x : X) → Tree.Label (Nat.clog 2 (n x)))
    (ha : Poly src (fun x => unary (a x).val)) (hb : Poly src (fun x => unary (b x).val)) :
    Test src (fun x => Clique.clash (G x).graph (hp x) (i x) (a x) (j x) (b x)) := by
  have top := hn.sub (Poly.constant src (unary 1))
  have cell := hg.getCell (i := fun x => Clique.label (hp x) (a x))
    (j := fun x => Clique.label (hp x) (b x)) hn (top.umin ha) (top.umin hb)
  exact Test.neg ⟨_, cell, fun _ => Iff.rfl⟩

/-- Test an edge between vertices supplied by number. Sweeping preimages
requires the forward numbering only. -/
theorem vertex_edge (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x)
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hn : Poly src (fun x => unary (n x))) (size : Sizes src r (fun x => Nat.clog 2 (n x)))
    {a b : (x : X) → Vtx (r x) (Nat.clog 2 (n x))}
    (ha : Poly src (fun x => unary (number _ _ (a x)).val))
    (hb : Poly src (fun x => unary (number _ _ (b x)).val)) :
    Test src (fun x => edge (Clique.clash (G x).graph (hp x)) (a x) (b x)) := by
  let C := fun x => Clique.clash (r := r x) (G x).graph (hp x)
  let e := fun x => number (r x) (Nat.clog 2 (n x))
  have run : Test src (fun x => ∃ u v, e x u = e x (a x) ∧ e x v = e x (b x) ∧ edge (C x) u v) := by
    apply anyVertex size
    intro Y t f u hf hu
    apply anyVertex (size.pull f hf)
    intro Z s g v hz hv
    have back := hz.trans (hf.reindex g)
    have sizes := size.pull (f ∘ g) back
    have left := hu.pull g hz
    have conflict := clash_test (r := r ∘ f ∘ g) (fun z => G (f (g z))) (fun z => hp (f (g z)))
      (back.trans (hg.reindex (f ∘ g))) (back.trans (hn.reindex (f ∘ g)))
    apply Test.both (Test.eqFin (left.index sizes) (back.trans (ha.reindex (f ∘ g))))
    apply Test.both (Test.eqFin (hv.index sizes) (back.trans (hb.reindex (f ∘ g))))
    exact edge_test conflict sizes left hv
  apply run.congr
  intro x
  simp only [Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨u,v,rfl,rfl,hadj⟩
    exact hadj
  · exact fun hadj => ⟨_,_,rfl,rfl,hadj⟩

theorem Test.read {G : (x : X) → GraphInput (n x)} {i j : (x : X) → Fin (n x)}
    (test : Test src (fun x => (G x).graph.Adj (i x) (j x))) :
    Poly src (fun x => [Closure.read (G x).edges (i x) (j x)]) := by
  obtain ⟨bit,run,ok⟩ := test
  apply run.congr (fun _ => rfl)
  intro x
  exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (ok x))

private theorem cell_test (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x)
    (hg : Poly src (fun x => matrix (Closure.read (G x).edges)))
    (hn : Poly src (fun x => unary (n x))) (size : Sizes src r (fun x => Nat.clog 2 (n x)))
    {a b : (x : X) → Fin (order (r x) (Nat.clog 2 (n x)))}
    (ha : Poly src (fun x => unary (a x).val)) (hb : Poly src (fun x => unary (b x).val)) :
    Poly src (fun x => [Closure.read (gadget (Clique.clash (G x).graph (hp x))).edges (a x) (b x)]) := by
  let u := fun x => (number _ _).symm (a x)
  let v := fun x => (number _ _).symm (b x)
  have hu : Poly src (fun x => unary (number _ _ (u x)).val) := by simpa [u] using ha
  have hv : Poly src (fun x => unary (number _ _ (v x)).val) := by simpa [v] using hb
  apply Test.read
  simp only [gadget_graph]
  exact (vertex_edge G hp hg hn size hu hv).either (vertex_edge G hp hg hn size hv hu)

theorem width_le {n : ℕ} (hn : 0 < n) : 2^Nat.clog 2 n ≤ n+n := by
  cases e : Nat.clog 2 n with
  | zero => simpa using (show 1 ≤ n+n by omega)
  | succ h =>
    have hh := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (show h < Nat.clog 2 n by omega)
    rw [pow_succ]
    omega

theorem order_bound {r n : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    order r (Nat.clog 2 n) + 2 ≤ (n+2)^5 := by
  have hw := width_le hn
  have hd : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 1 + (2 + ((1 + n*(n+2) + 1)*2 + (n*((4*n)*2) + (n*((2*n)*2) + n*((2*n)*2))))) + 2 := by
      unfold order budget
      gcongr <;> omega
    _ ≤ _ := by nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^4), Nat.zero_le (n^5)]

theorem unary_budget (G : (x : X) → GraphInput (n x)) (hr : ∀ x, r x ≤ n x) :
    Poly (fun x => Tape.input (G x) (r x)) (fun x => unary (r x)) := by
  let inp := fun x => Tape.input (G x) (r x)
  have hn : Poly inp (fun x => unary (n x)) := (Poly.refl inp).left.left
  refine hn.of_lt_test hr ?_
  intro Y t f j pre idx
  have bin : Poly t (fun y => enc (r (f y) : ℤ)) := pre.right
  simpa using idx.intNatCast.intLt bin

theorem input_sizes (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x) (hr : ∀ x, r x ≤ n x) :
    Sizes (fun x => Tape.input (G x) (r x)) r (fun x => Nat.clog 2 (n x)) := by
  let inp := fun x => Tape.input (G x) (r x)
  let depth := fun x => Nat.clog 2 (n x)
  have hn : Poly inp (fun x => unary (n x)) := (Poly.refl inp).left.left
  have width : Poly inp (fun x => unary (2^depth x)) :=
    ((hn.add hn).powCap2 hn.clog2).congr (fun _ => rfl)
      (fun x => congrArg unary (min_eq_right (width_le (hp x))))
  exact ⟨unary_budget G hr, hn.clog2, width⟩

/-- The same bit-stack program works for all permitted orders, graphs and binary
budgets. The guard `r ≤ n` allows conversion to unary for the internal loops. -/
theorem gadget_poly (G : (x : X) → GraphInput (n x)) (hp : ∀ x, 0 < n x) (hr : ∀ x, r x ≤ n x) :
    Poly (fun x => Tape.input (G x) (r x))
      (fun x => Tape.input (gadget (Clique.clash (r := r x) (G x).graph (hp x)))
        (budget (r x) (Nat.clog 2 (n x)))) := by
  let inp := fun x => Tape.input (G x) (r x)
  let depth := fun x => Nat.clog 2 (n x)
  let m := fun x => order (r x) (depth x)
  have idp := Poly.refl inp
  have hn : Poly inp (fun x => unary (n x)) := idp.left.left
  have hg : Poly inp (fun x => matrix (Closure.read (G x).edges)) := idp.left.right
  have sizes := input_sizes G hp hr
  let f := fun z : Index₂ m m => z.1.1
  let table := fun x => Closure.read (gadget (Clique.clash (r := r x) (G x).graph (hp x))).edges
  have cell : Poly (indexed (indexed inp)) (fun z : Index₂ m m => [table (f z) z.1.2 z.2]) :=
    cell_test (fun z => G (f z)) (fun z => hp (f z)) hg.underIndex.underIndex
      hn.underIndex.underIndex (sizes.pull f idp.underIndex.underIndex) Poly.index.underIndex Poly.index
  exact (sizes.order.pair (sizes.order.matrix (f := table) sizes.order cell)).pair sizes.budget.intNatCast

end IOCT.Encode
