import IOCT.ReverseGadget
import IOCT.ReverseProtect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Reducing independent OCT with an ordinary transversal to a pinned separator

The two sides of the source graph outside W stay in place. Each vertex of W
becomes a block with a port on each side, both carrying the same color.
This lets every original edge cross the bipartition. The palette on each side
implements the forbidden ordinary colors, and cloning removes protection.
-/

namespace IOCT.Reverse

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Base (W : Finset V) := (Bool × Bool) ⊕ ({u // u ∉ W} ⊕ (↥W × Room))

variable {W : Finset V}

def anchor (q j : Bool) : Base W := .inl (q,j)
def block (w : ↥W) (u : Room) : Base W := .inr (.inr (w,u))

def contact (W : Finset V) (u : V) (q : Bool) : Base W :=
  if h : u ∈ W then block ⟨u,h⟩ (.port q) else .inr (.inl ⟨u,h⟩)

def side (p : V → Bool) : Base W → Bool
  | .inl (q,_) => q
  | .inr (.inl u) => p u
  | .inr (.inr (_,u)) => u.side

def rigid : Base W → Bool
  | .inl (q,_) => q
  | .inr (.inl _) => false
  | .inr (.inr (_,u)) => u.forbids == some none

def protect (W : Finset V) : Finset (Base W) :=
  Finset.univ.filter (fun u => rigid u = true)

def wire (G : SimpleGraph V) (x y : Base W) : Prop :=
  (∃ j, x = anchor true j ∧ y = anchor false (!j)) ∨
  (∃ w u j, u.forbids = some (some j) ∧ x = block w u ∧ y = anchor (!u.side) j) ∨
  (∃ w u v, Room.link u v ∧ x = block w u ∧ y = block w v) ∨
  (∃ u v q r, G.Adj u v ∧ x = contact W u q ∧ y = contact W v r)

def baseGraph (G : SimpleGraph V) (W : Finset V) (p : V → Bool) : SimpleGraph (Base W) where
  Adj x y := side p x ≠ side p y ∧ (wire G x y ∨ wire G y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def budget (W : Finset V) (k : ℕ) := k + 5 * W.card

abbrev Vertex (W : Finset V) (k : ℕ) := Pinned.Copies (protect W) (budget W k)

def graph (G : SimpleGraph V) (W : Finset V) (p : V → Bool) (k : ℕ) :
    SimpleGraph (Vertex W k) := Pinned.expand (baseGraph G W p) (protect W) (budget W k)

def term (W : Finset V) (k : ℕ) (j : Bool) : Vertex W k := .inl (anchor false j)

def paint (W : Finset V) (d : V → Color) : Base W → Color
  | .inl (_,j) => some j
  | .inr (.inl v) => d v
  | .inr (.inr (w,u)) => Room.paint (d w) u

omit [Fintype V] in
@[simp] theorem paint_contact (W : Finset V) (d : V → Color) (u : V) (q : Bool) :
    paint W d (contact W u q) = d u := by
  unfold contact
  split <;> rfl

private def weight (a : Color) := if a = none then 1 else 0

private theorem card_rare {X : Type} [Fintype X] (d : X → Color) :
    (rare d).card = ∑ v, weight (d v) := by
  simp [rare, weight]

theorem paint_card (W : Finset V) (d : V → Color) :
    (rare (paint W d)).card = (rare d).card + 5 * W.card := by
  have hw (j : Bool) : weight (some j) = 0 := rfl
  have hr (t : Color) : ∑ u, weight (Room.paint t u) = 5 + weight t := by
    rw [← card_rare, Room.paint_card]; rfl
  rw [card_rare, card_rare, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [paint, hw, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  simp only [hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_id]
  have h := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ W) (fun x => weight (d x))
  have h' : (∑ x : ↥W, weight (d x)) + (∑ x : {x // x ∉ W}, weight (d x)) = ∑ x, weight (d x) := by
    convert h using 2; congr
    exact Subsingleton.elim _ _
  omega

def Ready (G : SimpleGraph V) (W : Finset V) (p : V → Bool) (c : Base W → Color) : Prop :=
  Colored (baseGraph G W p) c ∧ c (anchor false true) = some true ∧
    c (anchor false false) = some false ∧ ∀ u ∈ protect W, c u ≠ none

variable {G : SimpleGraph V} {p : V → Bool} {d : V → Color} {c : Base W → Color}

theorem paint_ready (W : Finset V) (p : V → Bool) (hd : Colored G d) :
    Ready G W p (paint W d) := by
  have hw : ∀ x y, wire G x y → paint W d x ≠ paint W d y := by
    rintro x y (⟨j,rfl,rfl⟩ | ⟨w,u,j,hf,rfl,rfl⟩ | ⟨w,u,v,hl,rfl,rfl⟩ |
      ⟨u,v,q,r,e,rfl,rfl⟩)
    · cases j <;> simp [paint,anchor]
    · intro he
      exact (Room.paint_valid (d w)).1 u (hf.trans (congrArg some he.symm))
    · exact (Room.paint_valid (d w)).2 _ _ hl
    · simpa using hd _ _ e
  refine ⟨fun _ _ he => he.2.elim (hw _ _) (fun e => (hw _ _ e).symm), rfl, rfl, ?_⟩
  intro u hu
  have hh := (Finset.mem_filter.mp hu).2
  rcases u with ⟨q,j⟩ | (v | ⟨w,x⟩)
  · simp [paint]
  · cases hh
  · have hf : x.forbids = some none := by simpa [rigid] using hh
    intro he
    exact (Room.paint_valid (d w)).1 x (hf.trans (congrArg some he.symm))

private theorem ready_wire (hc : Ready G W p c) {x y : Base W}
    (hn : side p x ≠ side p y) (he : wire G x y) : c x ≠ c y :=
  hc.1 _ _ ⟨hn, Or.inl he⟩

private theorem ready_anchor (hc : Ready G W p c) (q j : Bool) :
    c (anchor q j) = some j := by
  have h₀ (j : Bool) : c (anchor false j) = some j := by
    cases j
    · exact hc.2.2.1
    · exact hc.2.1
  cases q
  · exact h₀ j
  · have hn := hc.2.2.2 (anchor true j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    have he : c (anchor true j) ≠ c (anchor false (!j)) :=
      ready_wire hc (by simp [side,anchor]) (Or.inl ⟨j,rfl,rfl⟩)
    rw [h₀] at he
    have unique : ∀ (j : Bool) (u : Color), u ≠ none → u ≠ some (!j) → u = some j := by decide
    exact unique _ _ hn he

private theorem ready_block (hc : Ready G W p c) (w : ↥W) :
    Room.Valid (fun u => c (block w u)) := by
  constructor
  · intro u eq
    cases ht : c (block w u) with
    | none =>
      have hf : u.forbids = some none := eq.trans (congrArg some ht)
      exact hc.2.2.2 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [rigid,block,hf]⟩) ht
    | some j =>
      have hf : u.forbids = some (some j) := eq.trans (congrArg some ht)
      have he : c (block w u) ≠ c (anchor (!u.side) j) :=
        ready_wire hc (by simp [side,block,anchor]) (Or.inr (Or.inl ⟨w,u,j,hf,rfl,rfl⟩))
      exact he (ht.trans (ready_anchor hc _ _).symm)
  · intro u v hl
    exact ready_wire hc (Room.link_cross u v hl) (Or.inr (Or.inr (Or.inl ⟨w,u,v,hl,rfl,rfl⟩)))

def read (c : Base W → Color) (v : V) := c (contact W v false)

theorem ready_eq_paint (hc : Ready G W p c) : c = paint W (read c) := by
  funext x
  rcases x with ⟨q,j⟩ | (v | ⟨w,u⟩)
  · exact ready_anchor hc q j
  · simp [paint,read,contact,v.property]
  · have ht := congrFun (Room.classify (ready_block hc w)) u
    simpa [paint,read,contact,block] using ht

def ProperOutside (G : SimpleGraph V) (W : Finset V) (p : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → u ∉ W → v ∉ W → p u ≠ p v

omit [Fintype V] in
private theorem crossing (h : ProperOutside G W p) {u v : V} (e : G.Adj u v) :
    ∃ q r, side p (contact W u q) ≠ side p (contact W v r) := by
  by_cases hu : u ∈ W
  · refine ⟨!(side p (contact W v false)), false, ?_⟩
    simp [contact,hu,side,block,Room.side]
  by_cases hv : v ∈ W
  · refine ⟨false, !(p u), ?_⟩
    simp [contact,hu,hv,side,block,Room.side]
  · exact ⟨false,false, by simpa [contact,hu,hv,side] using h _ _ e hu hv⟩

theorem read_colored (hp : ProperOutside G W p) (hc : Ready G W p c) : Colored G (read c) := by
  intro u v e
  obtain ⟨q,r,hn⟩ := crossing hp e
  have he := ready_wire hc hn (Or.inr (Or.inr (Or.inr ⟨u,v,q,r,e,rfl,rfl⟩)))
  rw [ready_eq_paint hc,paint_contact,paint_contact] at he
  exact he

theorem reduction (G : SimpleGraph V) (W : Finset V) (p : V → Bool)
    (hp : ProperOutside G W p) (k : ℕ) :
    Feasible G k ↔
      Pinned.Feasible (graph G W p k) (term W k true) (term W k false) (budget W k) := by
  unfold graph term
  rw [feasible_iff_color, Pinned.expand_iff_color (baseGraph G W p) (anchor false true)
    (anchor false false) (protect W) (budget W k) (side p)
    (fun _ _ he => he.1) rfl rfl]
  constructor
  · rintro ⟨d,hd,hk⟩
    obtain ⟨hc,hs,ht,hl⟩ := paint_ready W p hd
    refine ⟨paint W d,hc,hs,ht,hl,?_⟩
    rw [paint_card]
    exact Nat.add_le_add_right hk _
  · rintro ⟨c,hc,hs,ht,hl,hk⟩
    have h : Ready G W p c := ⟨hc,hs,ht,hl⟩
    refine ⟨read c,read_colored hp h,?_⟩
    rw [ready_eq_paint h,paint_card] at hk
    exact Nat.le_of_add_le_add_right hk

theorem bipartite (G : SimpleGraph V) (W : Finset V) (p : V → Bool) (k : ℕ) :
    (graph G W p k).IsBipartite := by
  let H := graph G W p k
  let b : H.Coloring Bool := SimpleGraph.Coloring.mk (side p ∘ Pinned.project)
    (fun e => e.1)
  exact ⟨H.recolorOfEquiv finTwoEquiv.symm b⟩

theorem terms_ne (W : Finset V) (k : ℕ) : term W k true ≠ term W k false := by
  simp [term,anchor]

theorem card_vertex (W : Finset V) (k : ℕ) :
    Fintype.card (Vertex W k) ≤ (4 + Fintype.card V + 16 * W.card) * (budget W k + 1) := by
  have hroom : Fintype.card Room = 16 := by decide
  have hout : Fintype.card {u // u ∉ W} ≤ Fintype.card V :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  have hb : Fintype.card (Base W) ≤ 4 + Fintype.card V + 16 * W.card := by
    simp only [Base,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,hroom]
    omega
  have hl := (Finset.card_le_univ (protect W)).trans hb
  unfold Vertex
  rw [Pinned.card_copies,Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hl) hb

omit [DecidableEq V] in
/-- An ordinary transversal supplies the side coloring needed by the reduction. -/
theorem properOutside_exists (G : SimpleGraph V) (W : Finset V)
    (hw : (G.induce {u | u ∉ W}).IsBipartite) : ∃ p, ProperOutside G W p := by
  have h : (G.induce {u | u ∈ (Finset.univ : Finset V) ∧ u ∉ W}).IsBipartite := by
    rw [show {u : V | u ∈ Finset.univ ∧ u ∉ W} = {u | u ∉ W} by ext; simp]
    exact hw
  obtain ⟨p,_,_,hp⟩ := (OCT.Iterative.valid_iff_bipartite W).mpr
    ⟨Finset.subset_univ _,le_rfl,h⟩
  exact ⟨p,fun u v e => hp u v e (Finset.mem_univ _) (Finset.mem_univ _)⟩

end IOCT.Reverse
