import OCT.Counter
import Compression
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.ProdSigma
import Mathlib.Logic.Relation

/-! Section 8. Three indicators per vertex in the deletion region, no variables
for its complement. Multiple reasons to forbid a color pair give one clause.
The lists in `Instance` enumerate the two parts of the original graph. -/

namespace OCT.CNF

variable {T H : Type}

section Components

variable (G : Instance T H) [DecidableEq H] [DecidableRel G.outside]

private def grow (s : Finset H) : Finset H :=
  s ∪ G.h.toFinset.filter (fun y => ∃ x ∈ s, G.outside x y ∨ G.outside y x)

def ball (v : H) : Nat → Finset H
  | 0 => {v}
  | i + 1 => grow G (ball v i)

/-- Repeated neighborhood expansion computes the undirected component. -/
def component (v : H) : Finset H := ball G v G.h.toFinset.card

private theorem ball_stable (allH : ∀ x, x ∈ G.h) (v : H) :
    grow G (component G v) = component G v := by
  have aux : ∀ n, grow G (ball G v n) = ball G v n ∨ n < (ball G v n).card := by
    intro n
    induction n with
    | zero => exact Or.inr (by simp [ball])
    | succ n ih =>
      by_cases e : grow G (ball G v n) = ball G v n
      · left
        simp [ball, e]
      · right
        have small := ih.resolve_left e
        have sub : ball G v n ⊆ ball G v (n+1) := Finset.subset_union_left
        have lt : (ball G v n).card < (ball G v (n+1)).card :=
          Nat.lt_of_not_ge fun h => e (Finset.eq_of_subset_of_card_le sub h).symm
        omega
  have bounded : component G v ⊆ G.h.toFinset := fun x _ => List.mem_toFinset.mpr (allH x)
  exact (aux _).resolve_right (Nat.not_lt_of_ge (Finset.card_le_card bounded))

theorem mem_component (allH : ∀ x, x ∈ G.h) (v z : H) :
    z ∈ component G v ↔ Relation.EqvGen G.outside v z := by
  have sound : ∀ n x, x ∈ ball G v n → Relation.EqvGen G.outside v x := by
    intro n
    induction n with
    | zero => simp [ball, Relation.EqvGen.refl]
    | succ n ih =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ih x hx
      obtain ⟨_, y, hy, e | e⟩ := Finset.mem_filter.mp hx
      · exact .trans _ _ _ (ih y hy) (.rel _ _ e)
      · exact .trans _ _ _ (ih y hy) (.symm _ _ (.rel _ _ e))
  have seed : ∀ n, v ∈ ball G v n := by
    intro n
    induction n with
    | zero => simp [ball]
    | succ n ih => exact Finset.mem_union_left _ ih
  have step (x y : H) (h : G.outside x y ∨ G.outside y x)
      (hx : x ∈ component G v) : y ∈ component G v := by
    rw [← ball_stable G allH v]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (allH y), x, hx, h⟩)
  have closed (x y : H) (e : Relation.EqvGen G.outside x y) :
      x ∈ component G v ↔ y ∈ component G v := by
    induction e with
    | refl => rfl
    | rel x y e => exact ⟨step x y (.inl e), step y x (.inr e)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  exact ⟨sound _ _, fun e => (closed _ _ e).mp (seed _)⟩

end Components

/-- A pair of retained incidences must prescribe the same flip. -/
def Compatible (G : Instance T H) (d c : T → Bool) : Prop :=
  ∀ u w v z, G.cross u v → G.cross w z → Relation.EqvGen G.outside v z →
    d u = false → d w = false → (c u == G.base v) = (c w == G.base z)

def Extends (G : Instance T H) (d c : T → Bool) : Prop :=
  ∃ t : H → Bool, proper G.outside (fun _ => false) t ∧
    ∀ u v, G.cross u v → d u = false → c u ≠ t v

section Extension
variable (G : Instance T H) [DecidableEq H] [DecidableRel G.outside] [DecidableRel G.cross]

/-- Flip a component only if some surviving incidence requests a flip. -/
def extension (d c : T → Bool) (v : H) : Bool :=
  let C := component G v
  G.base v ^^ G.w.any (fun u =>
    G.h.any (fun z => decide (G.cross u z ∧ z ∈ C ∧ d u = false ∧ (c u == G.base z) = true)))

theorem extension_valid (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h)
    (d c : T → Bool) (hc : Compatible G d c) :
    proper G.outside (fun _ => false) (extension G d c) ∧
      ∀ u v, G.cross u v → d u = false → c u ≠ extension G d c v := by
  classical
  let demand (v : H) := ∃ u z, G.cross u z ∧ Relation.EqvGen G.outside z v ∧
    d u = false ∧ (c u == G.base z) = true
  have formula (v : H) : extension G d c v = (G.base v ^^ decide (demand v)) := by
    have sym (z : H) : Relation.EqvGen G.outside v z ↔ Relation.EqvGen G.outside z v :=
      ⟨.symm _ _, .symm _ _⟩
    unfold extension
    dsimp only
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, allT, allH, mem_component G allH, sym, demand]
  have transport {v z : H} (e : Relation.EqvGen G.outside v z) : demand v → demand z := by
    rintro ⟨u, y, a, b, f, h⟩
    exact ⟨u, y, a, .trans _ _ _ b e, f, h⟩
  constructor
  · intro v z e _ _
    have eq : demand v = demand z :=
      propext ⟨transport (.rel _ _ e), transport (.symm _ _ (.rel _ _ e))⟩
    have recolor : ∀ a b f : Bool, a ≠ b → (a ^^ f) ≠ (b ^^ f) := by decide
    rw [formula, formula, eq]
    exact recolor _ _ _ (G.bipartite _ _ e)
  · intro u v e hd
    have flip : decide (demand v) = (c u == G.base v) := by
      cases h : c u == G.base v
      · apply decide_eq_false
        rintro ⟨w, z, ew, ez, dw, hw⟩
        rw [hc w u z v ew e ez dw hd, h] at hw
        contradiction
      · exact decide_eq_true ⟨u, v, e, .refl _, hd, h⟩
    have opposite : ∀ a b : Bool, a ≠ (b ^^ (a == b)) := by decide
    rw [formula, flip]
    exact opposite _ _

theorem compatible_iff_extends (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h)
    (d c : T → Bool) : Compatible G d c ↔ Extends G d c := by
  constructor
  · exact fun h => ⟨extension G d c, extension_valid G allT allH d c h⟩
  · rintro ⟨t, ht, he⟩ u w v z eu ew ez du dw
    have same : ∀ a b x y : Bool, a ≠ b → x ≠ y → (a ^^ x) = (b ^^ y) := by decide
    have required : ∀ a b x : Bool, a ≠ x → (a == b) = (b ^^ x) := by decide
    rw [required _ _ _ (he u v eu du), required _ _ _ (he w z ew dw)]
    clear eu ew
    induction ez with
    | refl => rfl
    | rel x y e => exact same _ _ _ _ (G.bipartite x y e) (ht x y e rfl rfl)
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b

end Extension

open Counter (Sat)

abbrev Var (T : Type) := T × Option Bool

private def one (u : T) : Counter.CNF (Var T) :=
  let d := (u, none)
  let r := (u, some false)
  let b := (u, some true)
  [[(d,true), (r,true), (b,true)], [(d,false), (r,false)],
    [(d,false), (b,false)], [(r,false), (b,false)]]

private def forbid (p : (T × Bool) × (T × Bool)) : List (Var T × Bool) :=
  [((p.1.1, some p.1.2), false), ((p.2.1, some p.2.2), false)]

def deleted (a : Var T → Bool) (u : T) := a (u, none)
def color (a : Var T → Bool) (u : T) := a (u, some true)

private theorem sat_one (u : T) (a : Var T → Bool) :
    Sat (one u) a ↔ ∀ i, a (u, some i) = true ↔ deleted a u = false ∧ color a u = i := by
  simp [Sat, one, deleted, color, Bool.forall_bool, or_and_right, exists_or]
  cases a (u, none) <;> cases a (u, some false) <;> cases a (u, some true) <;> decide

private theorem sat_forbid (u w : T) (i j : Bool) (a : Var T → Bool) :
    (∃ l ∈ forbid ((u,i),(w,j)), a l.1 = l.2) ↔
      ¬ (a (u,some i) = true ∧ a (w,some j) = true) := by
  simp [forbid, or_and_right, exists_or]
  cases a (u, some i) <;> cases a (w, some j) <;> decide

section Formula
variable (G : Instance T H) [DecidableEq H]
  [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]

/-- Test both kinds of conflicts, including incidences at the same terminal. -/
private def bad (p : (T × Bool) × (T × Bool)) : Bool :=
  let ((u,i),(w,j)) := p
  decide (G.inside u w ∧ i = j) ||
    G.h.any (fun v =>
      let C := component G v
      G.h.any (fun z => decide (G.cross u v ∧ G.cross w z ∧ z ∈ C ∧
        (i == G.base v) ≠ (j == G.base z))))

private theorem bad_iff (allH : ∀ v, v ∈ G.h) (u w : T) (i j : Bool) :
    bad G ((u,i),(w,j)) = true ↔ (G.inside u w ∧ i = j) ∨
      ∃ v z, G.cross u v ∧ G.cross w z ∧ Relation.EqvGen G.outside v z ∧
        (i == G.base v) ≠ (j == G.base z) := by
  simp [bad, List.any_eq_true, allH, mem_component G allH]

def pairs : List ((T × Bool) × (T × Bool)) :=
  let l := G.w ×ˢ [false, true]
  l ×ˢ l

def formula : Counter.CNF (Var T) :=
  G.w.flatMap one ++ ((pairs G).filter (bad G)).map forbid

private theorem sat_parts (allT : ∀ u, u ∈ G.w) (a : Var T → Bool) :
    Sat (formula G) a ↔ (∀ u, Sat (one u) a) ∧
      ∀ u w i j, bad G ((u,i),(w,j)) = true →
        ¬ (a (u,some i) = true ∧ a (w,some j) = true) := by
  have hp (u w : T) (i j : Bool) : ((u,i),(w,j)) ∈ pairs G := by
    simp only [pairs, List.mem_product, allT, true_and]
    cases i <;> cases j <;> simp
  constructor
  · intro hs
    constructor
    · intro u l h
      exact hs _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, allT u, h⟩))
    · intro u w i j h
      apply (sat_forbid _ _ _ _ a).mp
      exact hs _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨_, List.mem_filter.mpr ⟨hp u w i j, h⟩, rfl⟩))
  · rintro ⟨ho, hb⟩ l hl
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
      exact ho u _ h
    · obtain ⟨⟨⟨u,i⟩,⟨w,j⟩⟩, hp, rfl⟩ := List.mem_map.mp h
      exact (sat_forbid _ _ _ _ a).mpr (hb _ _ _ _ (List.mem_filter.mp hp).2)

theorem decode (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h)
    (a : Var T → Bool) (ha : Sat (formula G) a) :
    proper G.inside (deleted a) (color a) ∧ Extends G (deleted a) (color a) := by
  obtain ⟨ho, hb⟩ := (sat_parts G allT a).mp ha
  have retained (u : T) (hu : deleted a u = false) : a (u, some (color a u)) = true :=
    ((sat_one u a).mp (ho u) _).mpr ⟨hu,rfl⟩
  constructor
  · intro u w e du dw eq
    exact hb u w _ _ ((bad_iff G allH u w _ _).mpr (.inl ⟨e,eq⟩))
      ⟨retained u du, retained w dw⟩
  · apply (compatible_iff_extends G allT allH _ _).mp
    intro u w v z eu ew ez du dw
    by_contra ne
    exact hb u w _ _ ((bad_iff G allH u w _ _).mpr (.inr ⟨v,z,eu,ew,ez,ne⟩))
      ⟨retained u du, retained w dw⟩

theorem satisfiable_iff (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h) (d : T → Bool) :
    (∃ a, Sat (formula G) a ∧ deleted a = d) ↔
      ∃ c, proper G.inside d c ∧ Extends G d c := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨color a, decode G allT allH a ha⟩
  · rintro ⟨c, hi, he⟩
    let a : Var T → Bool
      | (u,none) => d u
      | (u,some i) => decide (d u = false ∧ c u = i)
    refine ⟨a, (sat_parts G allT a).mpr ⟨?_,?_⟩, rfl⟩
    · intro u
      apply (sat_one u a).mpr
      intro i
      simp only [deleted, color, a]
      cases d u <;> cases c u <;> cases i <;> decide
    · rintro u w i j hb ⟨hu, hw⟩
      obtain ⟨du, rfl⟩ := of_decide_eq_true hu
      obtain ⟨dw, rfl⟩ := of_decide_eq_true hw
      rcases (bad_iff G allH u w _ _).mp hb with ⟨e,eq⟩ | ⟨v,z,eu,ew,ez,ne⟩
      · exact hi u w e du dw eq
      · exact ne ((compatible_iff_extends G allT allH d c).mpr he u w v z eu ew ez du dw)

theorem formula_width : ∀ l ∈ formula G, l.length ≤ 3 := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨u, _, h⟩ := List.mem_flatMap.mp h
    simp only [one, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    simp [forbid]

theorem formula_length :
    (formula G).length ≤ 4 * G.w.length + (2 * G.w.length) ^ 2 := by
  have size (xs : List T) : (xs.flatMap one).length = 4 * xs.length := by
    induction xs with
    | nil => rfl
    | cons u xs ih => simp [List.flatMap_cons, ih, one, Nat.mul_succ]
  have bound := List.length_filter_le (bad G) (pairs G)
  simp only [formula, List.length_append, size, List.length_map]
  apply Nat.add_le_add_left
  simpa [pairs, List.length_product, pow_two, Nat.mul_comm] using bound

end Formula

theorem var_count [Fintype T] : Fintype.card (Var T) = 3 * Fintype.card T := by
  simp [Var, Fintype.card_prod, Fintype.card_option, Nat.mul_comm]

/-! Moving a region J of the original interior into the deletable part.
Only crossing edges require symmetrization because Instance permits directed
relations. No assumptions about looplessness or absence of ties are needed. -/

def Restricted (G : Instance T H) (J : Finset H) (k : Nat) : Prop :=
  ∃ (d c : T → Bool) (x t : H → Bool),
    cost G.w d + cost G.h x ≤ k ∧
    proper G.inside d c ∧ proper G.outside x t ∧
    (∀ u v, G.cross u v → d u = false → x v = false → c u ≠ t v) ∧
    (∀ v, v ∉ J → x v = false)

theorem Restricted.solves {G : Instance T H} {J : Finset H} {k : Nat}
    (h : Restricted G J k) : solves G k := by
  obtain ⟨d,c,x,t,b,i,o,e,_⟩ := h
  exact ⟨d,c,x,t,b,i,o,e⟩

private def select (p : H → Prop) [DecidablePred p] : List H → List (Subtype p)
  | [] => []
  | x :: xs => if h : p x then ⟨x,h⟩ :: select p xs else select p xs

private theorem mem_select (p : H → Prop) [DecidablePred p] (xs : List H) (x : Subtype p) :
    x ∈ select p xs ↔ x.val ∈ xs := by
  induction xs with
  | nil => simp [select]
  | cons y xs ih =>
    by_cases h : p y
    · simp [select, h, ih, Subtype.ext_iff]
    · have ne : x.val ≠ y := fun e => h (e ▸ x.property)
      simp [select, h, ih, ne]

section Region

variable (G : Instance T H) (J : Finset H) [DecidableEq H]

abbrev Region (T : Type) (J : Finset H) := T ⊕ {v // v ∈ J}

def region : Instance (Region T J) {v // v ∉ J} where
  w := G.w.map Sum.inl ++ (select (· ∈ J) G.h).map Sum.inr
  h := select (· ∉ J) G.h
  inside
    | .inl u, .inl w => G.inside u w
    | .inl u, .inr v => G.cross u v
    | .inr v, .inl u => G.cross u v
    | .inr v, .inr z => G.outside v z
  outside v z := G.outside v z
  cross
    | .inl u, v => G.cross u v
    | .inr z, v => G.outside z v ∨ G.outside v z
  base v := G.base v
  bipartite v z e := G.bipartite v z e

instance [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside] :
    DecidableRel (region G J).inside := by
  rintro (u|v) (w|z) <;> dsimp [region] <;> infer_instance

instance [DecidableRel G.outside] : DecidableRel (region G J).outside :=
  fun v z => inferInstanceAs (Decidable (G.outside v z))

instance [DecidableRel G.cross] [DecidableRel G.outside] :
    DecidableRel (region G J).cross := by
  rintro (u|v) z <;> dsimp [region] <;> infer_instance

theorem region_all (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h) :
    (∀ u, u ∈ (region G J).w) ∧ (∀ v, v ∈ (region G J).h) := by
  constructor
  · rintro (u|v)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, allT u, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨v, (mem_select _ _ _).mpr (allH _), rfl⟩)
  · exact fun v => (mem_select _ _ _).mpr (allH v)

theorem region_h_length : (region G J).h.length ≤ G.h.length := by
  have aux (xs : List H) : (select (· ∉ J) xs).length ≤ xs.length := by
    induction xs with
    | nil => exact le_refl _
    | cons x xs ih => by_cases h : x ∈ J <;> simp [select, h] <;> omega
  exact aux _

theorem region_length (allH : ∀ v, v ∈ G.h) (nd : G.h.Nodup) :
    (region G J).w.length = G.w.length + J.card := by
  have size (xs : List H) : (select (· ∈ J) xs).length =
      (xs.filter (fun x => decide (x ∈ J))).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : x ∈ J <;> simp [select, h, ih]
  let ys := G.h.filter (fun x => decide (x ∈ J))
  have eq : ys.toFinset = J := by ext; simp [ys, allH]
  have len : ys.length = J.card := by
    rw [← eq, List.toFinset_card_of_nodup (nd.filter _)]
  simp only [region, List.length_append, List.length_map, size]
  rw [← len]

/-- Read the deletion bits of promoted interior vertices. -/
def interior (d : Region T J → Bool) (v : H) : Bool :=
  if hv : v ∈ J then d (.inr ⟨v,hv⟩) else false

theorem region_cost (d : Region T J → Bool) :
    cost (region G J).w d = cost G.w (d ∘ Sum.inl) + cost G.h (interior J d) := by
  have eq (xs : List H) :
      cost (select (· ∈ J) xs) (d ∘ Sum.inr) = cost xs (interior J d) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x ∈ J <;> simp [cost, select, h, interior] at * <;> assumption
  rw [← eq]
  simp [region, cost, Function.comp_def]

def combined (c : Region T J → Bool) (f : {v // v ∉ J} → Bool) (v : H) :=
  if h : v ∈ J then c (.inr ⟨v,h⟩) else f ⟨v,h⟩

theorem region_decode (d c : Region T J → Bool) (f : {v // v ∉ J} → Bool)
    (hi : proper (region G J).inside d c)
    (ho : proper (region G J).outside (fun _ => false) f)
    (hc : ∀ u v, (region G J).cross u v → d u = false → c u ≠ f v) :
    proper G.inside (d ∘ Sum.inl) (c ∘ Sum.inl) ∧
    proper G.outside (interior J d) (combined J c f) ∧
    ∀ u v, G.cross u v → d (.inl u) = false → interior J d v = false →
      c (.inl u) ≠ combined J c f v := by
  refine ⟨fun u w e => hi (.inl u) (.inl w) e, ?_, ?_⟩
  · intro v z e hv hz
    by_cases a : v ∈ J <;> by_cases b : z ∈ J <;>
      simp only [interior, combined, a, b, dite_true, dite_false] at hv hz ⊢
    · exact hi (.inr ⟨v,a⟩) (.inr ⟨z,b⟩) e hv hz
    · exact hc (.inr ⟨v,a⟩) ⟨z,b⟩ (.inl e) hv
    · exact Ne.symm (hc (.inr ⟨z,b⟩) ⟨v,a⟩ (.inr e) hz)
    · exact ho ⟨v,a⟩ ⟨z,b⟩ e rfl rfl
  · intro u v e hu hv
    by_cases a : v ∈ J <;> simp only [interior, combined, a, dite_true, dite_false] at hv ⊢
    · exact hi (.inl u) (.inr ⟨v,a⟩) e hu hv
    · exact hc (.inl u) ⟨v,a⟩ e hu

theorem region_iff (k : Nat) : Restricted G J k ↔
    ∃ d c, cost (region G J).w d ≤ k ∧ proper (region G J).inside d c ∧
      Extends (region G J) d c := by
  constructor
  · rintro ⟨d,c,x,t,hb,hi,ho,hc,hx⟩
    let d' : Region T J → Bool := Sum.elim d (fun v => x v)
    let c' : Region T J → Bool := Sum.elim c (fun v => t v)
    refine ⟨d',c',?_,?_,fun v => t v,?_,?_⟩
    · have eq : interior J d' = x := by
        funext v
        by_cases h : v ∈ J
        · simp [interior, d', h]
        · simp [interior, h, hx v h]
      rw [region_cost, eq]
      exact hb
    · rintro (u|v) (w|z) e hu hw
      · exact hi u w e hu hw
      · exact hc u z e hu hw
      · exact Ne.symm (hc w v e hw hu)
      · exact ho v z e hu hw
    · exact fun v z e _ _ => ho v z e (hx _ v.property) (hx _ z.property)
    · rintro (u|v) z e h
      · exact hc u z e h (hx _ z.property)
      · rcases e with e | e
        · exact ho v z e h (hx _ z.property)
        · exact Ne.symm (ho z v e (hx _ z.property) h)
  · rintro ⟨d,c,hb,hi,he⟩
    rw [region_cost] at hb
    obtain ⟨f,ho,hc⟩ := he
    obtain ⟨hi,ho,hc⟩ := region_decode G J d c f hi ho hc
    exact ⟨d ∘ Sum.inl, c ∘ Sum.inl, interior J d, combined J c f, hb, hi, ho, hc,
      fun v h => dite_eq_right h⟩

end Region

section Budget
open Counter (Width3 rename)

variable (G : Instance T H)

abbrev BudgetVar := Var T ⊕ Fin (20 * G.w.length)

def labels : List (BudgetVar G) :=
  (G.w ×ˢ [none, some false, some true]).map Sum.inl ++
    (List.finRange (20 * G.w.length)).map Sum.inr

theorem labels_length : (labels G).length = 23 * G.w.length := by
  simp only [labels, List.length_append, List.length_map, List.length_product,
    List.length_finRange, List.length_cons, List.length_nil]
  omega

theorem labels_all (allT : ∀ u, u ∈ G.w) (x : BudgetVar G) : x ∈ labels G := by
  rcases x with ⟨u,i⟩ | z
  · apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨_, List.mem_product.mpr ⟨allT u, ?_⟩, rfl⟩
    rcases i with _ | (_|_) <;> simp
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨z, List.mem_finRange _, rfl⟩)

private def wire : T ⊕ Fin (20 * G.w.length) → BudgetVar G
  | .inl u => .inl (u, none)
  | .inr z => .inr z

theorem cost_filter (xs : List T) (d : T → Bool) : cost xs d = (xs.filter d).length := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    cases h : d u <;> simp [cost, h] at * <;> omega

variable [DecidableEq H] [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]

def budgeted (k : Nat) : Counter.CNF (BudgetVar G) :=
  rename Sum.inl (formula G) ++ rename (wire G) (Counter.formula G.w k)

theorem budgeted_width (k : Nat) : Width3 (budgeted G k) := by
  simp only [budgeted, Counter.width_append, Counter.width_rename]
  exact ⟨formula_width G, Counter.width_formula _ _⟩

theorem budgeted_length (k : Nat) :
    (budgeted G k).length ≤ 104 * G.w.length + (2 * G.w.length) ^ 2 := by
  have := formula_length G
  have := Counter.length_formula G.w k
  simp only [budgeted, List.length_append, Counter.length_rename]
  omega

theorem budget_decode (k : Nat) (a : BudgetVar G → Bool) (ha : Sat (budgeted G k) a) :
    Sat (formula G) (a ∘ Sum.inl) ∧ cost G.w (deleted (a ∘ Sum.inl)) ≤ k := by
  simp only [budgeted, Counter.sat_append, Counter.sat_rename] at ha
  refine ⟨ha.1, ?_⟩
  rw [cost_filter, ← Counter.sat_formula]
  have eq : a ∘ wire G = Sum.elim (deleted (a ∘ Sum.inl)) (a ∘ Sum.inr) := by
    funext i; cases i <;> rfl
  rw [eq] at ha
  exact ⟨_,ha.2⟩

theorem budgeted_iff (k : Nat) (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h) :
    (∃ a, Sat (budgeted G k) a) ↔
      ∃ d c, cost G.w d ≤ k ∧ proper G.inside d c ∧ Extends G d c := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨h,hb⟩ := budget_decode G k a ha
    exact ⟨_,_,hb,decode G allT allH _ h⟩
  · rintro ⟨d,c,hb,hi,he⟩
    obtain ⟨a,ha,rfl⟩ := (satisfiable_iff G allT allH d).mpr ⟨c,hi,he⟩
    rw [cost_filter, ← Counter.sat_formula] at hb
    obtain ⟨b,hb⟩ := hb
    refine ⟨Sum.elim a b, ?_⟩
    have eq : Sum.elim a b ∘ wire G = Sum.elim (deleted a) b := by
      funext i; cases i <;> rfl
    simp only [budgeted, Counter.sat_append, Counter.sat_rename, eq]
    exact ⟨ha,hb⟩

/-- The SAT instance on the original graph for one candidate region. -/
def compression (J : Finset H) (k : Nat) := budgeted (region G J) k

theorem restricted_iff (J : Finset H) (k : Nat) (allT : ∀ u, u ∈ G.w) (allH : ∀ v, v ∈ G.h) :
    Restricted G J k ↔ ∃ a, Sat (compression G J k) a := by
  obtain ⟨ht,hh⟩ := region_all G J allT allH
  exact (region_iff G J k).trans (budgeted_iff _ k ht hh).symm

theorem compression_bounds (J : Finset H) (k : Nat) (allT : ∀ u, u ∈ G.w)
    (allH : ∀ v, v ∈ G.h) (nd : G.h.Nodup) :
    let N := G.w.length + J.card
    Width3 (compression G J k) ∧ (compression G J k).length ≤ 104*N + (2*N)^2 ∧
      (labels (region G J)).length = 23*N ∧ (∀ x, x ∈ labels (region G J)) := by
  have e := region_length G J allH nd
  refine ⟨budgeted_width _ k, ?_, ?_, labels_all _ (region_all G J allT allH).1⟩
  · simpa only [compression, e] using budgeted_length (region G J) k
  · rw [labels_length, e]

abbrev Solution (T H : Type) := (T → Bool) × (T → Bool) × (H → Bool) × (H → Bool)

def Valid (k : Nat) (s : Solution T H) : Prop :=
  let (d,c,x,t) := s
  cost G.w d + cost G.h x ≤ k ∧ proper G.inside d c ∧ proper G.outside x t ∧
    ∀ u v, G.cross u v → d u = false → x v = false → c u ≠ t v

/-- Recover both the deletion set and a proper coloring on the original graph. -/
def recover (J : Finset H) (a : BudgetVar (region G J) → Bool) : Solution T H :=
  let d := deleted (a ∘ Sum.inl)
  let c := color (a ∘ Sum.inl)
  (d ∘ Sum.inl, c ∘ Sum.inl, interior J d, combined J c (extension (region G J) d c))

theorem recover_valid (J : Finset H) (k : Nat) (allT : ∀ u, u ∈ G.w)
    (allH : ∀ v, v ∈ G.h) (a : BudgetVar (region G J) → Bool)
    (ha : Sat (compression G J k) a) : Valid G k (recover G J a) := by
  obtain ⟨ht,hh⟩ := region_all G J allT allH
  obtain ⟨hs,hb⟩ := budget_decode _ k a ha
  obtain ⟨hi,he⟩ := decode _ ht hh _ hs
  have hc := (compatible_iff_extends _ ht hh _ _).mpr he
  obtain ⟨ho,hz⟩ := extension_valid _ ht hh _ _ hc
  rw [region_cost] at hb
  exact ⟨hb, region_decode G J _ _ _ hi ho hz⟩

end Budget

end OCT.CNF
