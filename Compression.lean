import Std

/-! One-step compression of an odd cycle transversal W. The vertex lists
count the budget. For a graph instance they enumerate W and its complement
H once each. All edges are specified as relations (including edges inside W).
-/
namespace OCT

variable {W H : Type}

def cost {V : Type} (xs : List V) (deleted : V → Bool) : Nat :=
  (xs.map fun x => if deleted x then 1 else 0).sum

def proper {V : Type} (edge : V → V → Prop) (del color : V → Bool) : Prop :=
  ∀ u v, edge u v → del u = false → del v = false → color u ≠ color v

structure Instance (W H : Type) where
  w : List W
  h : List H
  inside : W → W → Prop
  outside : H → H → Prop
  cross : W → H → Prop
  base : H → Bool
  bipartite : ∀ u v, outside u v → base u ≠ base v

def solves (G : Instance W H) (k : Nat) : Prop :=
  ∃ (d c : W → Bool) (x t : H → Bool),
    cost G.w d + cost G.h x ≤ k ∧
    proper G.inside d c ∧ proper G.outside x t ∧
    (∀ u v, G.cross u v → d u = false → x v = false → c u ≠ t v)

/- The surviving part of H is partitioned by flip; no edge may cross
the partition. A retained terminal has one port for each required flip bit.
Either port can be cut for unit cost. -/
def portCut (G : Instance W H) (k : Nat) : Prop :=
  ∃ (d c : W → Bool) (x flip : H → Bool) (cut : Bool → W → Bool),
    cost G.w d + cost G.w (cut false) + cost G.w (cut true) + cost G.h x ≤ k ∧
    proper G.inside d c ∧
    (∀ u v, G.outside u v → x u = false → x v = false → flip u = flip v) ∧
    (∀ u v, G.cross u v → d u = false → x v = false →
      cut (c u == G.base v) u = false → flip v = (c u == G.base v))

private theorem cost_none {V : Type} (xs : List V) : cost xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simpa [cost] using ih

private theorem cost_union {V : Type} (xs : List V) (a b : V → Bool) :
    cost xs (fun v => a v || b v) ≤ cost xs a + cost xs b := by
  induction xs with
  | nil => simp [cost]
  | cons v vs ih =>
    simp only [cost, List.map_cons, List.sum_cons] at *
    have point : ∀ x y : Bool,
        (if x || y then 1 else 0) ≤ (if x then 1 else 0) + (if y then 1 else 0) := by decide
    have h := point (a v) (b v)
    omega

private theorem same_flip : ∀ a b c d : Bool,
    a ≠ b → c ≠ d → (a ^^ c) = (b ^^ d) := by decide

private theorem required : ∀ a b c : Bool,
    a ≠ c → (b ^^ c) = (a == b) := by decide

private theorem recolor : ∀ a b f : Bool,
    a ≠ b → (a ^^ f) ≠ (b ^^ f) := by decide

private theorem opposite : ∀ a b : Bool, a ≠ (b ^^ (a == b)) := by decide

theorem solves_iff_portCut (G : Instance W H) (k : Nat) :
    solves G k ↔ portCut G k := by
  constructor
  · rintro ⟨d, c, x, t, budget, inside, outside, cross⟩
    refine ⟨d, c, x, fun v => G.base v ^^ t v, fun _ _ => false, ?_, inside, ?_, ?_⟩
    · simpa only [cost_none, Nat.add_zero] using budget
    · intro u v e hu hv
      exact same_flip _ _ _ _ (G.bipartite u v e) (outside u v e hu hv)
    · intro u v e hu hv _
      exact required _ _ _ (cross u v e hu hv)
  · rintro ⟨d, c, x, f, cut, budget, inside, outside, cross⟩
    let gone := fun u => (d u || cut false u) || cut true u
    have kept (u : W) (hu : gone u = false) :
        d u = false ∧ ∀ b, cut b u = false := by
      simp only [gone, Bool.or_eq_false_iff] at hu
      refine ⟨hu.1.1, ?_⟩
      intro b
      cases b
      · exact hu.1.2
      · exact hu.2
    refine ⟨gone, c, x, fun v => G.base v ^^ f v, ?_, ?_, ?_, ?_⟩
    · have h₁ := cost_union G.w d (cut false)
      have h₂ := cost_union G.w (fun u => d u || cut false u) (cut true)
      change cost G.w gone ≤ _ at h₂
      omega
    · intro u v e hu hv
      exact inside u v e (kept u hu).1 (kept v hv).1
    · intro u v e hu hv
      change (G.base u ^^ f u) ≠ (G.base v ^^ f v)
      rw [outside u v e hu hv]
      exact recolor _ _ _ (G.bipartite u v e)
    · intro u v e hu hv
      change c u ≠ (G.base v ^^ f v)
      rw [cross u v e (kept u hu).1 hv ((kept u hu).2 _)]
      exact opposite _ _

#print axioms solves_iff_portCut
end OCT
