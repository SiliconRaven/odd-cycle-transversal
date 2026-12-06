import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-!
# Routing in a binary selector

A signal on the complete binary heap is routed when the root is active and
at least one child of each fork copies its parent. A change along an edge
costs one and an active leaf costs two. Each added level increases the
minimum cost by one. The path to any prescribed label attains the minimum.
-/

namespace IOCT.Tree

abbrev Node (h : ℕ) := Fin (2 * 2^h - 1)
abbrev Fork (h : ℕ) := Fin (2^h - 1)
abbrev Label (h : ℕ) := Fin (2^h)

variable {h : ℕ}

private theorem width_pos (h : ℕ) : 0 < 2^h := Nat.two_pow_pos h

def root (h : ℕ) : Node h := ⟨0, by have := width_pos h; omega⟩
def parent (x : Fork h) : Node h := ⟨x.val, by have := x.isLt; omega⟩
def child (x : Fork h) (b : Bool) : Node h :=
  ⟨2 * x.val + 1 + b.toNat, by have := x.isLt; cases b <;> simp <;> omega⟩
def leaf (y : Label h) : Node h := ⟨2^h - 1 + y.val, by have := y.isLt; omega⟩

def Routed (s : Node h → Bool) : Prop :=
  s (root h) = true ∧ ∀ x : Fork h, ∃ b, s (child x b) = s (parent x)

def active (s : Node h → Bool) : Finset (Label h) :=
  Finset.univ.filter (fun y => s (leaf y) = true)

def changes (s : Node h → Bool) : Finset (Fork h × Bool) :=
  Finset.univ.filter (fun e => s (child e.1 e.2) ≠ s (parent e.1))

@[simp] theorem mem_active (s : Node h → Bool) (y : Label h) :
    y ∈ active s ↔ s (leaf y) = true := by simp [active]

@[simp] theorem mem_changes (s : Node h → Bool) (e : Fork h × Bool) :
    e ∈ changes s ↔ s (child e.1 e.2) ≠ s (parent e.1) := by simp [changes]

/- Adding a level preserves the indices of old nodes. Old leaves become
forks, with child labels obtained by appending a bit. -/

private theorem width_succ (h : ℕ) : 2^(h+1) = 2 * 2^h := by
  rw [Nat.pow_succ, Nat.mul_comm]

private def up (x : Node h) : Node (h+1) :=
  ⟨x.val, by have := x.isLt; rw [width_succ]; omega⟩

private def upFork (x : Fork h) : Fork (h+1) :=
  ⟨x.val, by have := x.isLt; rw [width_succ]; omega⟩

private def bottom (y : Label h) : Fork (h+1) :=
  ⟨(leaf y).val, by rw [width_succ]; exact (leaf y).isLt⟩

private theorem fork_cases (x : Fork (h+1)) :
    (∃ w, x = upFork w) ∨ (∃ y, x = bottom y) := by
  by_cases hx : x.val < 2^h - 1
  · exact Or.inl ⟨⟨x.val, hx⟩, rfl⟩
  · have hlt := x.isLt
    have hw := width_succ h
    refine Or.inr ⟨⟨x.val - (2^h - 1), by omega⟩, ?_⟩
    apply Fin.ext
    dsimp [bottom, leaf]
    omega

private def append (y : Label h) (b : Bool) : Label (h+1) :=
  ⟨2*y.val + b.toNat, by have := y.isLt; rw [width_succ]; cases b <;> simp; omega⟩

private def prev (y : Label (h+1)) : Label h :=
  ⟨y.val / 2, by have := y.isLt; have := width_succ h; omega⟩

private def bit (y : Label (h+1)) : Bool := decide (y.val % 2 = 1)

@[simp] private theorem prev_append (y : Label h) (b : Bool) : prev (append y b) = y := by
  apply Fin.ext
  cases b <;> simp [prev, append]; omega

@[simp] private theorem bit_append (y : Label h) (b : Bool) : bit (append y b) = b := by
  cases b <;> simp [bit, append]

@[simp] private theorem append_prev (y : Label (h+1)) : append (prev y) (bit y) = y := by
  apply Fin.ext
  by_cases hb : y.val % 2 = 1 <;> simp [append, prev, bit, hb] <;> omega

private theorem bottom_child (y : Label h) (b : Bool) :
    child (bottom y) b = leaf (append y b) := by
  apply Fin.ext
  dsimp [child, bottom, leaf, append]
  have := width_succ h
  have := width_pos h
  omega

private def trim (s : Node (h+1) → Bool) (x : Node h) : Bool := s (up x)

private theorem routed_trim {s : Node (h+1) → Bool} (hs : Routed s) : Routed (trim s) :=
  ⟨hs.1, fun x => hs.2 (upFork x)⟩

theorem exists_active {s : Node h → Bool} (hs : Routed s) : ∃ y, s (leaf y) = true := by
  induction h with
  | zero => exact ⟨⟨0, by decide⟩, hs.1⟩
  | succ h ih =>
    obtain ⟨y, hy⟩ := ih (routed_trim hs)
    obtain ⟨b, hb⟩ := hs.2 (bottom y)
    exact ⟨append y b, by rw [← bottom_child, hb]; exact hy⟩

/-- Activate precisely the path to the prescribed leaf. -/
def path : {h : ℕ} → Label h → Node h → Bool
  | 0, _, _ => true
  | h+1, y, x =>
    if hx : x.val < 2 * 2^h - 1 then path (prev y) ⟨x.val, hx⟩
    else decide (x = leaf y)

@[simp] private theorem path_up (y : Label (h+1)) (x : Node h) :
    path y (up x) = path (prev y) x := by
  have hx : (up x).val < 2 * 2^h - 1 := x.isLt
  rw [path, dite_eq_left hx]
  rfl

@[simp] theorem path_leaf (y z : Label h) : path y (leaf z) = true ↔ z = y := by
  cases h with
  | zero =>
    have : z = y := Fin.ext (by have := z.isLt; have := y.isLt; omega)
    simp [path, this]
  | succ h =>
    have hx : ¬ (leaf z).val < 2 * 2^h - 1 := by
      dsimp [leaf]
      have := width_succ h
      omega
    rw [path, dite_eq_right hx, decide_eq_true_eq]
    simp only [Fin.ext_iff, leaf, Nat.add_left_cancel_iff]

@[simp] theorem active_path (y : Label h) : active (path y) = {y} := by
  ext z
  simp

private theorem path_bottom (y : Label (h+1)) (z : Label h) :
    path y (parent (bottom z)) = true ↔ z = prev y := by
  change path y (up (leaf z)) = true ↔ _
  simp

private theorem path_child (y : Label (h+1)) (z : Label h) (b : Bool) :
    path y (child (bottom z) b) = true ↔ z = prev y ∧ b = bit y := by
  rw [bottom_child, path_leaf]
  constructor
  · intro eq
    subst y
    simp
  · rintro ⟨rfl, rfl⟩
    exact append_prev y

theorem path_routed (y : Label h) : Routed (path y) := by
  induction h with
  | zero => exact ⟨rfl, fun _ => ⟨false, rfl⟩⟩
  | succ h ih =>
    obtain ⟨hr, hc⟩ := ih (prev y)
    constructor
    · change path y (up (root h)) = true
      simpa using hr
    · intro x
      rcases fork_cases x with ⟨w, rfl⟩ | ⟨z, rfl⟩
      · obtain ⟨b, hb⟩ := hc w
        use b
        change path y (up (child w b)) = path y (up (parent w))
        simpa using hb
      · use bit y
        apply Bool.eq_iff_iff.mpr
        simp [path_child, path_bottom]

private def liftEdge : Fork h × Bool → Fork (h+1) × Bool := Prod.map upFork id
private def branch : Label h × Bool → Fork (h+1) × Bool := Prod.map bottom id
private def incoming (y : Label (h+1)) : Fork (h+1) × Bool := (bottom (prev y), bit y)

private theorem liftEdge_inj : Function.Injective (@liftEdge h) := by
  apply Function.Injective.prodMap _ Function.injective_id
  intro x y eq
  have := congrArg Fin.val eq
  exact Fin.ext this

private theorem branch_inj : Function.Injective (@branch h) := by
  apply Function.Injective.prodMap _ Function.injective_id
  intro x y eq
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

/-- At a new level, each branch of an old active leaf either changes signal
or reaches an active leaf. These branches are disjoint from all old edges. -/
private theorem level_bound (s : Node (h+1) → Bool) :
    (changes (trim s)).card + 2 * (active (trim s)).card ≤
      (changes s).card + (active s).card := by
  let old := (changes (trim s)).image liftEdge
  let new := (active (trim s) ×ˢ (Finset.univ : Finset Bool)).image branch
  have hd : Disjoint old new := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨⟨x,b⟩, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨y,c⟩, _, eq⟩ := Finset.mem_image.mp hf
    have hv := congrArg (fun e => e.1.val) eq
    change 2^h - 1 + y.val = x.val at hv
    have := x.isLt
    omega
  have sub : old ∪ new ⊆ changes s ∪ (active s).image incoming := by
    intro e he
    rcases Finset.mem_union.mp he with ho | hn
    · obtain ⟨⟨x,b⟩, hx, rfl⟩ := Finset.mem_image.mp ho
      exact Finset.mem_union_left _ ((mem_changes _ _).mpr ((mem_changes (trim s) (x,b)).mp hx))
    · obtain ⟨⟨y,b⟩, hy, rfl⟩ := Finset.mem_image.mp hn
      have hp : s (parent (bottom y)) = true :=
        (mem_active _ _).mp (Finset.mem_product.mp hy).1
      by_cases hc : s (child (bottom y) b) = true
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨append y b, (mem_active _ _).mpr ?_, ?_⟩
        · rwa [← bottom_child]
        · simp [incoming, branch]
      · apply Finset.mem_union_left
        exact (mem_changes _ _).mpr (fun eq => hc (eq.trans hp))
  have ho : old.card = (changes (trim s)).card :=
    Finset.card_image_of_injective _ liftEdge_inj
  have hn : new.card = (active (trim s)).card * 2 := by
    simp [new, Finset.card_image_of_injective _ branch_inj]
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint hd, ho, hn] at this
  have hi : ((active s).image incoming).card ≤ (active s).card := Finset.card_image_le
  omega

theorem cost_lower {s : Node h → Bool} (hs : Routed s) :
    h + 2 ≤ (changes s).card + 2 * (active s).card := by
  induction h with
  | zero =>
    obtain ⟨y, hy⟩ := exists_active hs
    have := Finset.card_pos.mpr ⟨y, (mem_active s y).mpr hy⟩
    omega
  | succ h ih =>
    obtain ⟨y, hy⟩ := exists_active hs
    have := Finset.card_pos.mpr ⟨y, (mem_active s y).mpr hy⟩
    have := ih (routed_trim hs)
    have := level_bound s
    omega

/-- The unique changing edge at the last level leads to the sibling of `y`. -/
private theorem changes_path_step (y : Label (h+1)) :
    changes (path y) ⊆
      insert (bottom (prev y), !(bit y)) ((changes (path (prev y))).image liftEdge) := by
  rintro ⟨x,b⟩ he
  have hc := (mem_changes _ _).mp he
  rcases fork_cases x with ⟨w, rfl⟩ | ⟨z, rfl⟩
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨(w,b), (mem_changes _ _).mpr ?_, rfl⟩
    change path y (up (child w b)) ≠ path y (up (parent w)) at hc
    simpa using hc
  · change path y (child (bottom z) b) ≠ path y (parent (bottom z)) at hc
    rw [ne_eq, Bool.eq_iff_iff, path_child, path_bottom] at hc
    have hz : z = prev y := by
      by_contra hz
      simp [hz] at hc
    have hb : b ≠ bit y := by
      intro hb
      simp [hb] at hc
    have hb' : b = !(bit y) := by cases b <;> cases e : bit y <;> simp_all
    simp [hz, hb']

@[simp] theorem card_changes_path (y : Label h) : (changes (path y)).card = h := by
  induction h with
  | zero => simp [changes, path]
  | succ h ih =>
    have lo := cost_lower (path_routed y)
    simp only [active_path, Finset.card_singleton] at lo
    have hi := (Finset.card_le_card (changes_path_step y)).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ liftEdge_inj, ih] at hi
    omega

end IOCT.Tree
