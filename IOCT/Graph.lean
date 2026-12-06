import IOCT.Basic
import IOCT.Selector

/-!
# Independent deletion sets in the selector graph

Triangles pin the anchor to the deletion color. Paired nondeleted ports
encode one Boolean per node relative to the two reference vertices.
A change forces a middle vertex into the deletion set, and an active
leaf forces both flags. These forced deletions suffice along any family
of paths with pairwise compatible labels.
-/
namespace IOCT.Selector

open Vtx

variable {r h : ℕ} {C : Conflict r h} {c : Vtx r h → Option Bool}

private theorem diff (hc : Colored (graph C) c) {u v : Vtx r h}
    (e : edge C u v) : c u ≠ c v := hc u v (Or.inl e)

private theorem triangle :
    ∀ a b d : Option Bool, a ≠ none → a ≠ b → a ≠ d → b ≠ d → b = none ∨ d = none := by
  decide

private theorem anchor (hc : Colored (graph C) c) (hk : (rare c).card ≤ budget r h) :
    c z = none := by
  by_contra hn
  have hp (a : Fin (budget r h + 1)) : ∃ b, c (pad a b) = none := by
    have e₀ : c z ≠ c (pad a false) := diff hc trivial
    have e₁ : c z ≠ c (pad a true) := diff hc trivial
    have e₂ : c (pad a false) ≠ c (pad a true) := diff hc ⟨rfl, by decide⟩
    rcases triangle _ _ _ hn e₀ e₁ e₂ with h₀ | h₁
    · exact ⟨false,h₀⟩
    · exact ⟨true,h₁⟩
  choose b hb using hp
  let m (a : Fin (budget r h + 1)) : ↥(rare c) :=
    ⟨pad a (b a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb a⟩⟩
  have inj : Function.Injective m := by
    intro a d e
    exact (pad.inj (congrArg Subtype.val e)).1
  have bound := Fintype.card_le_of_injective m inj
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  omega

private def flipped (c : Vtx r h → Option Bool) (i : Fin r) (x : Tree.Node h) : Bool :=
  decide (c (signal i x false) ≠ c (t false))

-- Two pairs of opposite ordinary colors agree (or disagree) on both sides.
private theorem opposed :
    ∀ a b d e : Option Bool, a ≠ none → b ≠ none → a ≠ b →
      d ≠ none → e ≠ none → d ≠ e → a ≠ d → b ≠ e := by
  decide

private theorem third :
    ∀ a b d : Option Bool, a ≠ b → a ≠ none → b ≠ none → d ≠ a → d ≠ b → d = none := by
  decide

section Decode

variable (hc : Colored (graph C) c) (hz : c z = none)
include hc hz

private theorem live (u : Vtx r h) (e : edge C z u) : c u ≠ none := by
  rw [← hz]
  exact (diff hc e).symm

private theorem pair_diff {p q : Bool → Vtx r h}
    (pl : ∀ b, edge C z (p b)) (pp : edge C (p false) (p true))
    (ql : ∀ b, edge C z (q b)) (qp : edge C (q false) (q true))
    (hn : c (p false) ≠ c (q false)) (b : Bool) : c (p b) ≠ c (q b) := by
  cases b
  · exact hn
  · exact opposed _ _ _ _ (live hc hz _ (pl false)) (live hc hz _ (pl true)) (diff hc pp)
      (live hc hz _ (ql false)) (live hc hz _ (ql true)) (diff hc qp) hn

private theorem force_middle (i : Fin r) (x : Tree.Fork h) (b : Bool)
    (hn : flipped c i (Tree.child x b) ≠ flipped c i (Tree.parent x)) :
    c (middle i x b) = none := by
  have hd : c (signal i (Tree.child x b) false) ≠ c (signal i (Tree.parent x) false) := by
    intro e
    exact hn (by simp only [flipped, e])
  have he := pair_diff hc hz (p := signal i (Tree.child x b)) (q := signal i (Tree.parent x))
    (fun _ => trivial) ⟨rfl,rfl,by decide⟩ (fun _ => trivial) ⟨rfl,rfl,by decide⟩ hd b
  exact third _ _ _ he (live hc hz _ trivial) (live hc hz _ trivial)
    (diff hc ⟨rfl,rfl,Or.inr rfl⟩) (diff hc ⟨rfl,rfl,Or.inl rfl⟩)

private theorem force_flag (i : Fin r) (x : Tree.Label h) (b : Bool)
    (ha : flipped c i (Tree.leaf x) = true) : c (flag i x b) = none := by
  have he := pair_diff hc hz (p := signal i (Tree.leaf x)) (q := t)
    (fun _ => trivial) ⟨rfl,rfl,by decide⟩ (fun _ => trivial) (by simp [edge])
    (of_decide_eq_true ha) b
  exact third _ _ _ he (live hc hz _ trivial) (live hc hz _ trivial)
    (diff hc ⟨rfl,rfl,rfl⟩) (diff hc rfl)

private theorem routed (i : Fin r) : Tree.Routed (flipped c i) := by
  constructor
  · have he : c (t false) ≠ c (signal i (Tree.root h) false) := diff hc ⟨rfl,rfl,rfl⟩
    exact decide_eq_true he.symm
  · intro x
    by_contra! hn
    have he : c (middle i x false) ≠ c (middle i x true) := diff hc ⟨rfl,rfl,by decide⟩
    exact he ((force_middle hc hz i x false (hn false)).trans
      (force_middle hc hz i x true (hn true)).symm)

private theorem decode : ∃ f, Consistent C f := by
  choose f hf using fun i => Tree.exists_active (routed hc hz i)
  refine ⟨f,fun i j hn hbad => ?_⟩
  have he : c (flag i (f i) false) ≠ c (flag j (f j) true) := diff hc ⟨rfl,rfl,hn,hbad⟩
  exact he ((force_flag hc hz _ _ false (hf i)).trans (force_flag hc hz _ _ true (hf j)).symm)

end Decode

private abbrev Signals (r h : ℕ) := Fin r → Tree.Node h → Bool

/-- One index per compulsory deletion, including the anchor. -/
private abbrev Sites (s : Signals r h) :=
  Option (Σ i : Fin r, ↥(Tree.changes (s i)) ⊕ (↥(Tree.active (s i)) × Bool))

private def vertex (s : Signals r h) : Sites s → Vtx r h
  | none => z
  | some ⟨i,.inl e⟩ => middle i e.val.1 e.val.2
  | some ⟨i,.inr (y,b)⟩ => flag i y.val b

private theorem vertex_injective (s : Signals r h) : Function.Injective (vertex s) := by
  rintro (_ | ⟨i,e | ⟨y,b⟩⟩) (_ | ⟨j,d | ⟨x,a⟩⟩) he <;> simp [vertex] at he
  · rfl
  · obtain ⟨rfl,hx,hb⟩ := he
    rw [show e = d from Subtype.ext (Prod.ext hx hb)]
  · obtain ⟨rfl,hx,rfl⟩ := he
    rw [show y = x from Subtype.ext hx]

private def marked (s : Signals r h) := Finset.univ.image (vertex s)

private theorem card_marked (s : Signals r h) : (marked s).card =
    1 + ∑ i : Fin r, ((Tree.changes (s i)).card + 2 * (Tree.active (s i)).card) := by
  rw [marked, Finset.card_image_of_injective _ (vertex_injective s)]
  simp only [Finset.card_univ, Sites, Fintype.card_option, Fintype.card_sigma,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Nat.add_comm, Nat.mul_comm]

private theorem marked_subset (hc : Colored (graph C) c) (hz : c z = none) :
    marked (flipped c) ⊆ rare c := by
  intro u hu
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases p with _ | ⟨i,e | ⟨y,b⟩⟩
  · exact hz
  · exact force_middle hc hz _ _ _ ((Tree.mem_changes _ _).mp e.property)
  · exact force_flag hc hz _ _ _ ((Tree.mem_active _ _).mp y.property)

/-- Every independent OCT has at least the stated budget, even with no conflicts. -/
theorem lower {D : Finset (Vtx r h)} (hD : Good (graph C) D) : budget r h ≤ D.card := by
  obtain ⟨c,hc,rfl⟩ := (good_iff_color _ _).mp hD
  by_cases hk : (rare c).card ≤ budget r h
  · have hz := anchor hc hk
    refine le_trans ?_ (Finset.card_le_card (marked_subset hc hz))
    rw [card_marked, budget]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Tree.cost_lower (routed hc hz i))
    simpa using Nat.add_le_add_left hh 1
  · exact Nat.le_of_lt (Nat.lt_of_not_ge hk)

private def mid (b p a : Bool) : Option Bool :=
  if a = p then some (!(b ^^ p)) else none

private def tag (b a : Bool) : Option Bool := if a then none else some (!b)

private def paint (s : Signals r h) : Vtx r h → Option Bool
  | z => none
  | t b | pad _ b => some b
  | signal i x b => some (b ^^ s i x)
  | middle i x b => mid b (s i (Tree.parent x)) (s i (Tree.child x b))
  | flag i x b => tag b (s i (Tree.leaf x))

private theorem siblings :
    ∀ b d p a a' : Bool, b ≠ d → (a = p ∨ a' = p) → mid b p a ≠ mid d p a' := by
  decide

private theorem tags :
    ∀ a a' : Bool, (a = true → a' = true → False) → tag false a ≠ tag true a' := by
  decide

private theorem paint_edge (s : Signals r h) (hr : ∀ i, Tree.Routed (s i))
    (ok : ∀ i x j y, i ≠ j → C i x j y → s i (Tree.leaf x) = true →
      s j (Tree.leaf y) = true → False) {u v : Vtx r h} (e : edge C u v) :
    paint s u ≠ paint s v := by
  cases u <;> cases v <;> simp only [edge] at e <;> simp only [paint]
  case z.t | z.pad | z.signal => simp
  case t.t => simpa using e
  case t.signal i x d =>
    obtain ⟨rfl,rfl,rfl⟩ := e
    simp [(hr i).1]
  case pad.pad => simpa using e.2
  case signal.signal =>
    obtain ⟨rfl,rfl,hbd⟩ := e
    exact (show ∀ b d p : Bool, b ≠ d → some (b ^^ p) ≠ some (d ^^ p) by decide)
      _ _ _ hbd
  case middle.middle i x b j y d =>
    obtain ⟨rfl,rfl,hbd⟩ := e
    obtain ⟨a,ha⟩ := (hr i).2 x
    apply siblings _ _ _ _ _ hbd
    have either : a = b ∨ a = d :=
      (show ∀ a b d : Bool, b ≠ d → a = b ∨ a = d by decide) _ _ _ hbd
    rcases either with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha
  case middle.signal =>
    obtain ⟨rfl,rfl,hx | hx⟩ := e <;> rw [hx]
    · exact (show ∀ b p a : Bool, mid b p a ≠ some (b ^^ p) by decide) _ _ _
    · exact (show ∀ b p a : Bool, mid b p a ≠ some (b ^^ a) by decide) _ _ _
  case flag.signal =>
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact (show ∀ b a : Bool, tag b a ≠ some (b ^^ a) by decide) _ _
  case flag.t =>
    subst_vars
    exact (show ∀ b a : Bool, tag b a ≠ some b by decide) _ _
  case flag.flag =>
    obtain ⟨rfl,rfl,hn,hbad⟩ := e
    exact tags _ _ (ok _ _ _ _ hn hbad)

private theorem rare_subset (s : Signals r h) : rare (paint s) ⊆ marked s := by
  intro u hu
  have hn := (Finset.mem_filter.mp hu).2
  apply Finset.mem_image.mpr
  cases u with
  | z => exact ⟨none, Finset.mem_univ _, rfl⟩
  | t _ | pad _ _ | signal _ _ _ => simp [paint] at hn
  | middle i x b =>
    have he : (x,b) ∈ Tree.changes (s i) := by simpa [paint, mid] using hn
    exact ⟨some ⟨i,.inl ⟨(x,b),he⟩⟩, Finset.mem_univ _, rfl⟩
  | flag i x b =>
    have he : x ∈ Tree.active (s i) := by simpa [paint, tag] using hn
    exact ⟨some ⟨i,.inr (⟨x,he⟩,b)⟩, Finset.mem_univ _, rfl⟩

/-- Every consistent choice is witnessed by a minimum independent deletion set. -/
theorem realize {f : Fin r → Tree.Label h} (hf : Consistent C f) :
    ∃ D, Good (graph C) D ∧ D.card = budget r h ∧ ∀ i, flag i (f i) false ∈ D := by
  let s := fun i => Tree.path (f i)
  have ok i x j y (hn : i ≠ j) (hbad : C i x j y)
      (hx : s i (Tree.leaf x) = true) (hy : s j (Tree.leaf y) = true) : False := by
    rw [(Tree.path_leaf _ _).mp hx, (Tree.path_leaf _ _).mp hy] at hbad
    exact hf i j hn hbad
  have hp : Colored (graph C) (paint s) := by
    rintro u v (e | e)
    · exact paint_edge s (fun i => Tree.path_routed (f i)) ok e
    · exact (paint_edge s (fun i => Tree.path_routed (f i)) ok e).symm
  have hD := good_rare hp
  refine ⟨rare (paint s), hD, le_antisymm ?_ (lower hD), ?_⟩
  · refine le_trans (Finset.card_le_card (rare_subset s)) ?_
    simp [card_marked, s, budget]
  · intro i
    simp [rare, paint, tag, s]

theorem feasible_graph (C : Conflict r h) :
    Feasible (graph C) (budget r h) ↔ ∃ f, Consistent C f := by
  constructor
  · intro hd
    obtain ⟨c,hc,hk⟩ := (feasible_iff_color _ _).mp hd
    exact decode hc (anchor hc hk)
  · rintro ⟨f,hf⟩
    obtain ⟨D,hD,hk,_⟩ := realize hf
    exact ⟨D,hk.le,hD⟩

/-- These two vertices need not be independent. -/
def remove (r h : ℕ) : Finset (Vtx r h) := {z,t false}

theorem card_remove (r h : ℕ) : (remove r h).card = 2 := by simp [remove]

private def plain : Vtx r h → Bool
  | z => false
  | t b | pad _ b | signal _ _ b => b
  | middle _ _ b | flag _ _ b => !b

private theorem plain_edge {u v : Vtx r h} (e : edge C u v) (hu : u ∉ remove r h) :
    plain u ≠ plain v := by
  cases u <;> cases v <;> simp [edge, remove, plain] at * <;> grind

theorem bipartite_remove (C : Conflict r h) :
    ((graph C).induce {v | v ∉ remove r h}).IsBipartite := by
  let D := remove r h
  have valid : OCT.Iterative.Valid (graph C) Finset.univ D.card (D,plain) := by
    refine ⟨Finset.subset_univ _,le_rfl,?_⟩
    rintro u v (e|e) _ _ hu hv
    · exact plain_edge e hu
    · exact (plain_edge e hv).symm
  have b := ((OCT.Iterative.valid_iff_bipartite D).mp ⟨_,valid⟩).2.2
  rw [show {v : Vtx r h | v ∈ Finset.univ ∧ v ∉ D} = {v | v ∉ D} by ext; simp] at b
  exact b

/-- With at least one selector the displayed ordinary transversal is minimum. -/
theorem ordinary_lower (hr : 0 < r) (D : Finset (Vtx r h))
    (bip : ((graph C).induce {v | v ∉ D}).IsBipartite) : 2 ≤ D.card := by
  by_contra! hn
  have hs := Finset.card_le_one.mp (show D.card ≤ 1 by omega)
  have ind : (graph C).IsIndepSet (↑D) := fun _ hu _ hv ne => (ne (hs _ hu _ hv)).elim
  have bd := lower (show Good (graph C) D from ⟨ind,bip⟩)
  have hm : 0 < r * (h + 2) := Nat.mul_pos hr (by omega)
  unfold budget at bd
  omega

end IOCT.Selector
