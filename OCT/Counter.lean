/-!
# A linear width-three encoding of a Boolean budget (§8)

The carry-save counter folds the comparison into counting. At each bit,
add one when the budget is even, then discard the low bit of the sum and
of the budget. Full adders leave just one low bit and one carry per pair
of inputs. Thus the next column has at most half as many inputs, rounded up.
-/

namespace OCT.Counter

abbrev CNF (α : Type u) := List (List (α × Bool))

def Sat (F : CNF α) (a : α → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2

def Width3 (F : CNF α) : Prop := ∀ c ∈ F, c.length ≤ 3

def rename (f : α → β) (F : CNF α) : CNF β :=
  F.map (List.map (fun l => (f l.1, l.2)))

@[simp] theorem sat_append (F G : CNF α) (a : α → Bool) :
    Sat (F ++ G) a ↔ Sat F a ∧ Sat G a := List.forall_mem_append

@[simp] theorem sat_rename (f : α → β) (F : CNF α) (a : β → Bool) :
    Sat (rename f F) a ↔ Sat F (a ∘ f) := by
  simp only [Sat, rename, List.forall_mem_map, Function.comp_apply]
  constructor
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h c hc
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact ⟨m, hm, hv⟩
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h c hc
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hv⟩

@[simp] theorem width_append (F G : CNF α) :
    Width3 (F ++ G) ↔ Width3 F ∧ Width3 G := List.forall_mem_append

@[simp] theorem width_rename (f : α → β) (F : CNF α) :
    Width3 (rename f F) ↔ Width3 F := by
  simp only [Width3, rename, List.forall_mem_map, List.length_map]

@[simp] theorem length_rename (f : α → β) (F : CNF α) :
    (rename f F).length = F.length := List.length_map ..

private abbrev Wire (α : Type u) (n : Nat) := α ⊕ Fin n

private def count (xs : List α) (a : α → Bool) := (xs.filter a).length

@[simp] private theorem count_cons (x : α) (xs : List α) (a : α → Bool) :
    count (x :: xs) a = (a x).toNat + count xs a := by
  cases h : a x <;> simp [count, h, Nat.add_comm]

@[simp] private theorem count_lift (xs : List α) (a : α → Bool) (b : β → Bool) :
    count (xs.map Sum.inl) (Sum.elim a b) = count xs a := by
  simp only [count, List.filter_map, List.length_map]
  rfl

private inductive Task (α : Type u) where
  | start (xs : List α) (k : Nat)
  | column (xs ys : List α) (r : α) (k : Nat)

private def Task.holds (t : Task α) (a : α → Bool) : Prop :=
  match t with
  | .start xs k => count xs a ≤ k
  | .column xs ys r k => count xs a + (a r).toNat + 2 * count ys a ≤ 2 * k + 1

/-- Each pair releases 28 slots, of which 20 cover the carry and five
cover its gates. The column overhead handles an unmatched last input. -/
private def Task.reserve : Task α → Nat
  | .start xs _ => 20 * xs.length
  | .column xs ys _ _ => 14 * xs.length + 20 * ys.length + 8

/-- Unit-cost charges. Twenty operations per task cover dispatch and
arithmetic. Each lifted wire takes five, each copied clause twenty (up
to three literals with disjoint-interval index arithmetic). The initial
length scan is included in the public count. -/
private structure Encoding (t : Task α) (n : Nat) where
  clauses : CNF (Wire α n)
  width : Width3 clauses
  size : clauses.length ≤ 5 * n
  spec : ∀ a, (∃ b, Sat clauses (Sum.elim a b)) ↔ t.holds a
  cost : Nat
  bound : cost ≤ (t.reserve + 1) * (200 * (n + 1))

private theorem cost_step {n m r s w c : Nat} (hm : m ≤ n) (hr : s < r)
    (hw : w ≤ (s + 1) * (200 * (m + 1))) (hc : c ≤ 200 * (n + 1)) :
    w + c ≤ (r + 1) * (200 * (n + 1)) := by
  have h : w ≤ r * (200 * (n + 1)) :=
    Nat.le_trans hw (Nat.mul_le_mul hr (by omega))
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Splice a local gadget in front of a counter. Its outputs and the
counter's fresh variables occupy disjoint intervals. -/
private def splice {d n : Nat} {t : Task α} {q : Task (Wire α d)}
    (F : CNF (Wire α d)) (hw : Width3 F) (hs : F.length ≤ 5 * d)
    (tail : Encoding q n) (visits : Nat) (hv : visits ≤ d + n) (hr : q.reserve < t.reserve)
    (hq : ∀ a, (∃ b, Sat F (Sum.elim a b) ∧ q.holds (Sum.elim a b)) ↔ t.holds a) :
    Encoding t (d + n) := by
  let f : Wire α d → Wire α (d + n) := Sum.elim Sum.inl (Sum.inr ∘ Fin.castAdd n)
  let g : Wire (Wire α d) n → Wire α (d + n) := Sum.elim f (Sum.inr ∘ Fin.natAdd d)
  refine ⟨rename f F ++ rename g tail.clauses, ?_, ?_, ?_,
    tail.cost + (20 + 5 * visits + 20 * (F.length + tail.clauses.length)), ?_⟩
  · simp [hw, tail.width]
  · simp only [List.length_append, length_rename]
    have := tail.size
    omega
  · intro a
    have hf (b : Fin (d + n) → Bool) :
        Sum.elim a b ∘ f = Sum.elim a (b ∘ Fin.castAdd n) := by
      funext i
      cases i <;> rfl
    have hg (b : Fin (d + n) → Bool) :
        Sum.elim a b ∘ g = Sum.elim (Sum.elim a (b ∘ Fin.castAdd n)) (b ∘ Fin.natAdd d) := by
      funext i
      cases i with
      | inl x => exact congrFun (hf b) x
      | inr x => rfl
    simp only [sat_append, sat_rename, hf, hg]
    rw [← hq]
    constructor
    · rintro ⟨b, h₁, h₂⟩
      exact ⟨_, h₁, (tail.spec _).1 ⟨_, h₂⟩⟩
    · rintro ⟨b, h₁, h₂⟩
      obtain ⟨c, hc⟩ := (tail.spec _).2 h₂
      let t : Fin (d + n) → Bool := Fin.addCases b c
      have hb : t ∘ Fin.castAdd n = b := by funext i; simp [t]
      have ht : t ∘ Fin.natAdd d = c := by funext i; simp [t]
      exact ⟨t, by rw [hb, ht]; exact ⟨h₁, hc⟩⟩
  · exact cost_step (by omega) hr tail.bound (by have := tail.size; omega)

@[simp] theorem sat_unit (x : α) (b : Bool) (a : α → Bool) :
    Sat [[(x, b)]] a ↔ a x = b := by
  simp [Sat]

private def gate (x y z : α) (op : Bool → Bool → Bool) : CNF α :=
  [[(x, true), (y, true), (z, op false false)],
   [(x, true), (y, false), (z, op false true)],
   [(x, false), (y, true), (z, op true false)],
   [(x, false), (y, false), (z, op true true)]]

@[simp] private theorem width_gate (x y z : α) (op : Bool → Bool → Bool) :
    Width3 (gate x y z op) := by
  simp [Width3, gate]

@[simp] private theorem sat_gate (x y z : α) (op : Bool → Bool → Bool) (a : α → Bool) :
    Sat (gate x y z op) a ↔ a z = op (a x) (a y) := by
  simp only [Sat, gate, List.forall_mem_cons]
  cases hx : a x <;> cases hy : a y <;> simp [hx, hy]

private def fullAdder (x y r : α) : CNF (Wire α 5) :=
  gate (.inl x) (.inl y) (.inr 0) Bool.xor ++
  gate (.inl x) (.inl y) (.inr 1) Bool.and ++
  gate (.inr 0) (.inl r) (.inr 2) Bool.and ++
  gate (.inr 0) (.inl r) (.inr 3) Bool.xor ++
  gate (.inr 1) (.inr 2) (.inr 4) Bool.or

private theorem fullAdder_spec (x y r : α) (a : α → Bool) (p : Nat → Prop) :
    (∃ b, Sat (fullAdder x y r) (Sum.elim a b) ∧ p ((b 3).toNat + 2 * (b 4).toNat)) ↔
    p ((a x).toNat + (a y).toNat + (a r).toNat) := by
  let t := a x ^^ a y
  let s := t ^^ a r
  let c := (a x && a y) || (t && a r)
  have he : s.toNat + 2 * c.toNat = (a x).toNat + (a y).toNat + (a r).toNat := by
    unfold s c t
    cases a x <;> cases a y <;> cases a r <;> rfl
  simp only [fullAdder, sat_append, sat_gate, Sum.elim_inl, Sum.elim_inr]
  rw [← he]
  constructor
  · rintro ⟨b, ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, hp⟩
    rw [h₃, h₄, h₂, h₁, h₀] at hp
    exact hp
  · intro hp
    let b : Fin 5 → Bool := fun i =>
      match i.val with
      | 0 => t
      | 1 => a x && a y
      | 2 => t && a r
      | 3 => s
      | _ => c
    exact ⟨b, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hp⟩

private def compile (t : Task α) (n : Nat) (hn : t.reserve ≤ n) :
    Encoding t n :=
  match t with
  | .start [] k => ⟨[], by simp [Width3], by simp, by simp [Sat, Task.holds, count],
      20, by simp [Task.reserve]; omega⟩
  | .start [x] 0 => by
    refine ⟨[[(.inl x, false)]], by simp [Width3], ?_, ?_,
      20, by simp [Task.reserve]; omega⟩
    · simp [Task.reserve] at hn
      simp
      omega
    · intro a
      cases h : a x <;> simp [Task.holds, count, h]
  | .start [x] (_ + 1) => by
    refine ⟨[], by simp [Width3], by simp, ?_, 20, by simp [Task.reserve]; omega⟩
    intro a
    cases h : a x <;> simp [Sat, Task.holds, count, h]
  | .start (x :: y :: xs) k => by
    let inputs := x :: y :: xs
    let next : Task (Wire α 1) := .column (inputs.map .inl) [] (.inr 0) (k / 2)
    have hr : next.reserve + 1 ≤ n := by
      simp [next, inputs, Task.reserve] at hn ⊢
      omega
    let tail := compile next (n - 1) (by omega)
    let v := decide (k % 2 = 0)
    rw [show n = 1 + (n - 1) by omega]
    refine splice [[(.inr 0, v)]] (by simp [Width3]) (by simp) tail inputs.length
      (by simp [inputs, Task.reserve] at hn ⊢; omega) (by simp [next, inputs, Task.reserve]; omega) ?_
    intro a
    simp only [next, Task.holds, count_lift, Sum.elim_inr]
    have hv : count inputs a + v.toNat ≤ 2 * (k / 2) + 1 ↔ count inputs a ≤ k := by
      by_cases h : k % 2 = 0 <;> simp [v, h] <;> omega
    rw [← hv]
    simp only [sat_unit, Sum.elim_inr, count, List.filter_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    constructor
    · rintro ⟨b, hb, h⟩
      rwa [hb] at h
    · exact fun h => ⟨fun _ => v, rfl, h⟩
  | .column [] ys r k => by
    let tail := compile (.start ys k) n (by simp [Task.reserve] at hn ⊢; omega)
    refine ⟨tail.clauses, tail.width, tail.size, ?_, tail.cost + 20,
      cost_step (Nat.le_refl _) (by simp [Task.reserve]) tail.bound (by omega)⟩
    intro a
    rw [tail.spec]
    simp [Task.holds, count]
    cases a r <;> simp <;> omega
  | .column [x] ys r k => by
    let next : Task (Wire α 1) := .start (.inr 0 :: ys.map .inl) k
    have hr : next.reserve + 1 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    let tail := compile next (n - 1) (by omega)
    rw [show n = 1 + (n - 1) by omega]
    refine splice (gate (.inl x) (.inl r) (.inr 0) Bool.and) (by simp) (by simp [gate]) tail ys.length
      (by simp [Task.reserve] at hn; omega) (by simp [next, Task.reserve]; omega) ?_
    intro a
    simp only [next, Task.holds, sat_gate, count_cons, count_lift, Sum.elim_inl, Sum.elim_inr]
    have ha : (a x && a r).toNat + count ys a ≤ k ↔
        (a x).toNat + count [] a + (a r).toNat + 2 * count ys a ≤ 2 * k + 1 := by
      cases a x <;> cases a r <;> simp [count] <;> omega
    rw [← ha]
    constructor
    · rintro ⟨b, hb, h⟩
      rwa [hb] at h
    · exact fun h => ⟨fun _ => a x && a r, rfl, h⟩
  | .column (x :: y :: xs) ys r k => by
    let next : Task (Wire α 5) := .column (xs.map .inl) (.inr 4 :: ys.map .inl) (.inr 3) k
    have hr : next.reserve + 5 ≤ n := by
      simp [next, Task.reserve] at hn ⊢
      omega
    let tail := compile next (n - 5) (by omega)
    rw [show n = 5 + (n - 5) by omega]
    refine splice (fullAdder x y r) (by simp [fullAdder]) (by simp [fullAdder, gate]) tail
      (xs.length + ys.length) (by simp [Task.reserve] at hn; omega)
      (by simp [next, Task.reserve]; omega) ?_
    intro a
    let p := fun z : Nat => count xs a + 2 * count ys a + z ≤ 2 * k + 1
    have hu (b : Fin 5 → Bool) : next.holds (Sum.elim a b) ↔
        p ((b 3).toNat + 2 * (b 4).toNat) := by
      simp only [p, next, Task.holds, count_cons, count_lift, Sum.elim_inr]
      omega
    simp only [hu, fullAdder_spec]
    simp only [p, Task.holds, count_cons]
    omega
termination_by t.reserve
decreasing_by all_goals simp [Task.reserve] <;> omega

/-- Compile a Boolean budget. The extra variables form a disjoint pool,
independent of the number of names available to the surrounding formula. -/
def formula (xs : List α) (k : Nat) : CNF (α ⊕ Fin (20 * xs.length)) :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).clauses

theorem width_formula (xs : List α) (k : Nat) : Width3 (formula xs k) :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).width

theorem length_formula (xs : List α) (k : Nat) : (formula xs k).length ≤ 100 * xs.length := by
  unfold formula
  exact Nat.le_trans (Encoding.size _) (by omega)

/-- Existentially quantifying just the extra variables enforces the
budget pointwise in the assignment of the original variables. -/
theorem sat_formula (xs : List α) (k : Nat) (a : α → Bool) :
    (∃ b, Sat (formula xs k) (Sum.elim a b)) ↔ (xs.filter a).length ≤ k :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).spec a

/-- Construction cost in the unit-cost model documented in Encoding. -/
def work (xs : List α) (k : Nat) : Nat :=
  (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).cost + xs.length

theorem work_le (xs : List α) (k : Nat) : work xs k ≤ 100000 * (xs.length + 1)^2 := by
  have h := (compile (.start xs k) (20 * xs.length) (Nat.le_refl _)).bound
  change _ ≤ (20 * xs.length + 1) * (200 * (20 * xs.length + 1)) at h
  have hh : 20 * xs.length + 1 ≤ 20 * (xs.length + 1) := by omega
  have hb := Nat.le_trans h (Nat.mul_le_mul hh (Nat.mul_le_mul_left 200 hh))
  have he : 20 * (xs.length + 1) * (200 * (20 * (xs.length + 1))) =
      80000 * (xs.length + 1)^2 := by
    rw [Nat.pow_two, show 80000 = 20 * 200 * 20 by decide]
    ac_rfl
  rw [he] at hb
  have hx : xs.length ≤ (xs.length + 1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold work
  omega

end OCT.Counter
