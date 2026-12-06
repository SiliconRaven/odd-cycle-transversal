import OCT.BitWork
import OCT.Isolation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bit-work bound for deterministic matrix labeling

Each entry may recompute all parameters. A minimum over bounded
trial-division tests implements the prime search. Powers are formed by linear
multiplication loops: the exponents, including the packed weight, fit a
polynomial in `size`. The large power at the interpolation point is never
used as an exponent or a loop bound. All factors there are nonnegative.

`Run` counts arithmetic slots and records the peak, including partial sums
and products. Work uses the padded schoolbook scan model of `BitWork`.
The inputs are two grid indices and a bit of a materialized pattern.
-/

namespace OCT.IsolationCost
open Finset Isolation

/-- A signed word can hold any recorded operand using one more bit than slots.
Literal loads reserve a slot per unary digit, allowing the same estimate to
control both the time and the operand widths. -/
structure Run where
  val : ℕ
  peak : ℕ
  slots : ℕ
  result_le : val ≤ peak
  safe : peak < 2^slots

namespace Run

def lit (a : ℕ) : Run :=
  ⟨a, a, a+1, le_rfl, lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

inductive Op
  | add | mul | sub | div | mod | min | eq | lt | thenDo

def apply : Op → ℕ → ℕ → ℕ
  | .add, a, b => a+b
  | .mul, a, b => a*b
  | .sub, a, b => a-b
  | .div, a, b => a/b
  | .mod, a, b => a%b
  | .min, a, b => min a b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .thenDo, _, b => b

private theorem apply_le (op : Op) (a b : ℕ) : apply op a b ≤ (a+1)*(b+1) := by
  have := Nat.div_le_self a b
  have := Nat.mod_le a b
  cases op <;> simp only [apply, add_mul, mul_add, one_mul, mul_one] <;> (try split) <;> omega

def run (op : Op) (a b : Run) : Run where
  val := apply op a.val b.val
  peak := max (apply op a.val b.val) (max a.peak b.peak)
  slots := a.slots + b.slots + 1
  result_le := le_max_left _ _
  safe := by
    have ha := a.safe
    have hb := b.safe
    have hc := a.result_le
    have hd := b.result_le
    have hi : apply op a.val b.val ≤ 2 ^ (a.slots + b.slots) := by
      rw [pow_add]
      exact (apply_le _ _ _).trans (Nat.mul_le_mul (by omega) (by omega))
    have hu : 2^a.slots ≤ 2^(a.slots + b.slots) := Nat.pow_le_pow_right (by decide) (by omega)
    have hv : 2^b.slots ≤ 2^(a.slots + b.slots) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    omega

/-- Sequence an already computed operand with a continuation. -/
def use (a : Run) (f : ℕ → Run) := run .thenDo a (f a.val)

def loop (op : Op) (start : Run) (f : ℕ → Run) : ℕ → Run
  | 0 => start
  | n+1 => run op (loop op start f n) (f n)

theorem loop_slots (op : Op) (start : Run) (f : ℕ → Run) {n b : ℕ}
    (hf : ∀ i < n, (f i).slots ≤ b) :
    (loop op start f n).slots ≤ start.slots + n*(b+1) := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    have h' := hf n (by omega)
    simp only [loop, run, Nat.succ_mul]
    omega

def total (n : ℕ) (f : ℕ → Run) := loop .add (lit 0) f n
def product (n : ℕ) (f : ℕ → Run) := loop .mul (lit 1) f n
def power (a k : ℕ) := product k (fun _ => lit a)

@[simp] theorem total_val (n : ℕ) (f : ℕ → Run) :
    (total n f).val = ∑ i ∈ range n, (f i).val := by
  unfold total
  induction n with
  | zero => simp [loop, lit]
  | succ n ih => simp only [loop, run, apply, sum_range_succ, ih]

@[simp] theorem product_val (n : ℕ) (f : ℕ → Run) :
    (product n f).val = ∏ i ∈ range n, (f i).val := by
  unfold product
  induction n with
  | zero => simp [loop, lit]
  | succ n ih => simp only [loop, run, apply, prod_range_succ, ih]

@[simp] theorem power_val (a k : ℕ) : (power a k).val = a^k := by
  simp [power, lit]

theorem power_slots (a k : ℕ) : (power a k).slots ≤ 2 + k * (a+2) :=
  loop_slots _ _ _ (fun _ _ => le_rfl)

end Run
open Run

private def seek (N : ℕ) (f : ℕ → Run) := loop .min (lit N) f N

private theorem seek_eq {N j : ℕ} (f : ℕ → Run) (hj : j ≤ N)
    (hf : (f j).val = j) (hl : ∀ i < N, j ≤ (f i).val) : (seek N f).val = j := by
  have key (m : ℕ) (hm : m ≤ N) :
      j ≤ (loop .min (lit N) f m).val ∧ (loop .min (lit N) f m).val ≤ N ∧
      (j < m → (loop .min (lit N) f m).val = j) := by
    induction m with
    | zero => simp [loop, lit, hj]
    | succ m ih =>
      have := ih (by omega)
      have := hl m (by omega)
      simp only [loop, run, apply]
      by_cases h : m = j
      · subst m; omega
      · omega
  have := key N le_rfl
  unfold seek
  omega

/-- Count proper divisors by explicit trial division. -/
private def trial (n : ℕ) :=
  total n fun d => if d ≤ 1 then lit 0 else run .eq (run .mod (lit n) (lit d)) (lit 0)

private theorem trial_eq (n : ℕ) (hn : 2 ≤ n) : (trial n).val = 0 ↔ n.Prime := by
  simp only [trial, total_val, Finset.sum_eq_zero_iff, mem_range, Nat.prime_def_lt, hn,
    true_and, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h d hd hm
    by_contra he
    have hpos : d ≠ 0 := by intro h'; simp [h'] at hm; omega
    simpa [show ¬d ≤ 1 by omega, run, apply, lit, hm] using h d hd
  · intro h d hd
    by_cases he : d ≤ 1
    · simp [he, lit]
    · have hh : n % d ≠ 0 := fun hh => he (h d hd hh).le
      simp [he, run, apply, lit, hh]

private def primeStep (T i : ℕ) :=
  use (trial i) fun n => lit (if T < i ∧ 2 ≤ i ∧ n = 0 then i else 2 * T)

private theorem primeStep_val (T i : ℕ) :
    (primeStep T i).val = if T < i ∧ i.Prime then i else 2*T := by
  simp only [primeStep, use, run, apply, lit]
  by_cases h : 2 ≤ i
  · simp [h, trial_eq i h]
  · simp [h, show ¬i.Prime from fun hp => h hp.two_le]

/-- The sentinel is the upper endpoint of Bertrand's interval. -/
def findPrime (L : ℕ) := seek (2*threshold L) (primeStep (threshold L))

theorem findPrime_val (L : ℕ) : (findPrime L).val = prime L := by
  obtain ⟨hp, hlo, hhi⟩ := prime_spec L
  apply seek_eq _ hhi
  · simp [primeStep_val, hp, hlo]
  · intro i hi
    rw [primeStep_val]
    split
    · rename_i h
      exact Nat.find_min' (exists_prime L) ⟨h.2, h.1, hi.le⟩
    · exact hhi

private def roundsStep (L i : ℕ) :=
  use (power 2 i) fun z => lit (if L ≤ z then i else L)

def findRounds (L : ℕ) := run .add (seek L (roundsStep L)) (lit 1)

theorem findRounds_val (L : ℕ) : (findRounds L).val = rounds L := by
  change (seek L (roundsStep L)).val + 1 = Nat.clog 2 L + 1
  congr 1
  have hL : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine seek_eq _ hL ?_ ?_
  · simp [roundsStep, use, run, apply, lit, Nat.le_pow_clog (by decide : 1 < 2)]
  · intro i _
    simp only [roundsStep, use, run, apply, lit, power_val]
    split
    · exact Nat.clog_le_of_le_pow ‹_›
    · exact hL

variable {L : ℕ}

private def digitRun (p x : ℕ) (a b : Fin L) :=
  run .mod (power x (index a b)) (lit p)

private theorem digit_val (p x : ℕ) (a b : Fin L) :
    (digitRun p x a b).val = digit p x a b := by
  simp [digitRun, run, apply, lit, digit, ← Nat.cast_pow, ZMod.val_natCast]

/-- The unmodded digit powers have degree less than L². -/
def weight (p : ℕ) (a b : Fin L) : ℕ → ℕ → Run
  | 0, _ => lit 0
  | k+1, i =>
    let old := use (run .div (lit i) (lit p)) (weight p a b k)
    let d := use (run .mod (lit i) (lit p)) fun x => digitRun p x a b
    run .add (run .mul (lit (radix L p)) old) d

theorem weight_val (p : ℕ) (a b : Fin L) (k i : ℕ) :
    (weight p a b k i).val = packed L p k i a b := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [weight, use, run, apply, lit, packed, update, ih, digit_val]

private def factor (D j i : ℕ) :=
  if i = j then lit 1 else run .sub (power 2 D) (lit i)

private theorem basis_val (D n : ℕ) (hn : n ≤ D) (j : Fin n) :
    ((product n (factor D j.val)).val : ℤ) = Matching.lagrange ((2 : ℤ)^D) j := by
  rw [Run.product_val, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
  unfold Matching.lagrange
  rw [← filter_ne, prod_filter]
  apply prod_congr rfl
  intro i _
  have h : i.val ≤ 2^D := i.isLt.le.trans (hn.trans Nat.lt_two_pow_self.le)
  by_cases he : i = j
  · simp [factor, lit, he]
  · simp [factor, run, apply, lit, Ne.symm he, show i.val ≠ j.val from fun hh => he (Fin.ext hh),
      Nat.cast_sub h]

private def term (p k n D : ℕ) (a b : Fin L) (j : ℕ) :=
  run .mul (product n (factor D j)) (use (weight p b a k j) (power 2))

private def entry (p k n W : ℕ) (a b : Fin L) :=
  total n (term p k n (Matching.exponent L n W) a b)

/-- A single entry including setup, from its two grid indices and its pattern bit. -/
def label (a b : Fin L) (enabled : Bool) : Run :=
  if enabled then
    use (findPrime L) fun p =>
    use (findRounds L) fun k =>
    use (power p k) fun n =>
    use (power ((L+1)*(2*threshold L)) k) fun W =>
    entry p k n W a b
  else lit 0

theorem label_val {R C : Type*} (E : R → C → Prop) [DecidableRel E]
    (u : R ↪ Fin L) (v : C ↪ Fin L) (a : R) (b : C) :
    ((label (u a) (v b) (decide (E a b))).val : ℤ) = Isolation.labels E u v a b := by
  by_cases he : E a b
  swap
  · simp [label, he, lit, labels, Matching.label_zero]
  simp only [label, he, decide_true, ↓reduceIte, use, run, apply, findPrime_val, findRounds_val,
    power_val]
  change ((entry (prime L) (rounds L) (count L) (bound L) (u a) (v b)).val : ℤ) = _
  unfold entry
  rw [total_val, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [term, run, use, apply, weight_val, power_val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [basis_val _ _ (by unfold Matching.exponent; omega)]
  simp [Matching.weighted, weights, he, Matching.point]

def size (L : ℕ) := 2 + L + bound L

private theorem small (L : ℕ) :
    4 ≤ size L ∧ L+1 ≤ size L ∧ rounds L ≤ size L ∧ count L ≤ size L ∧
    bound L ≤ size L ∧ prime L ≤ size L ∧ 2*threshold L ≤ size L ∧
    (L+1)*(2*threshold L) ≤ size L ∧ radix L (prime L) ≤ size L := by
  have one : rounds L ≠ 0 := by unfold rounds; omega
  have hP := (prime_spec L).2.2
  have htwo := (prime_spec L).1.two_le
  have base : (L+1)*(2*threshold L) ≤ bound L := Nat.le_self_pow one _
  have hT : 2*threshold L ≤ (L+1)*(2*threshold L) := by simp [add_mul]
  have hrad : radix L (prime L) ≤ (L+1)*(2*threshold L) := Nat.mul_le_mul_left _ hP
  have hn := count_le L
  have hk : rounds L ≤ L+1 := Nat.add_le_add_right (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) 1
  unfold size
  omega

/-- Upper bound for every term of the threshold, radix, index and
substitution-exponent formulas. -/
theorem exponent_le (L : ℕ) : Matching.exponent L (count L) (bound L) ≤ size L ^ 4 := by
  let q := size L
  obtain ⟨hq, hL, _, hn, hW, _⟩ := small L
  calc
    _ ≤ Matching.exponent q q q := by
      unfold Matching.exponent
      gcongr <;> omega
    _ ≤ _ := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      unfold Matching.exponent q
      rw [hz]
      ring_nf
      omega

private theorem trial_slots {i q : ℕ} (hi : i ≤ q) :
    (trial i).slots ≤ 1 + q*(2*q+6) := by
  refine (loop_slots _ _ _ (b := 2*q+5) ?_).trans ?_
  · intro d hd
    split <;> simp only [run, lit] <;> omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 1

theorem prime_slots (L : ℕ) : (findPrime L).slots ≤ size L ^ 7 := by
  let q := size L
  obtain ⟨hq, _, _, _, _, _, hT, _⟩ := small L
  have step (i : ℕ) (hi : i < 2*threshold L) : (primeStep (threshold L) i).slots ≤ q^5 := by
    have ht := trial_slots (q := q) (hi.le.trans hT)
    calc
      _ ≤ 1 + q*(2*q+6) + q+2 := by
        simp only [primeStep, use, run, lit]
        split <;> omega
      _ ≤ _ := by
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
        unfold q
        rw [hz]
        ring_nf
        omega
  calc
    _ ≤ (2*threshold L+1) + (2*threshold L)*(q^5+1) := loop_slots _ _ _ step
    _ ≤ (q+1) + q*(q^5+1) := by gcongr
    _ ≤ _ := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      unfold q
      rw [hz]
      ring_nf
      omega

theorem findRounds_slots (L q : ℕ) (hq : 4 ≤ q) (hL : L ≤ q) :
    (findRounds L).slots ≤ q^5 := by
  have step (i : ℕ) (hi : i < L) : (roundsStep L i).slots ≤ 5*q+4 := by
    have ht := power_slots 2 i
    simp only [roundsStep, use, run, lit]
    split <;> omega
  calc
    _ ≤ L+1 + L*(5*q+5) + 3 := Nat.add_le_add_right (loop_slots _ _ _ step) 3
    _ ≤ q+1 + q*(5*q+5) + 3 := by gcongr
    _ ≤ _ := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      rw [hz]
      ring_nf
      omega

theorem rounds_slots (L : ℕ) : (findRounds L).slots ≤ size L ^ 5 :=
  findRounds_slots _ _ (small L).1 (Nat.le_of_succ_le (small L).2.1)

private theorem digit_slots (p x : ℕ) (a b : Fin L) {q : ℕ}
    (hL : L ≤ q) (hp : p ≤ q) (hx : x ≤ q) :
    (digitRun p x a b).slots ≤ 4 + q*q*(q+2) + q := by
  have ht := power_slots x (index a b)
  have hi : index a b ≤ q*q := (finProdFinEquiv (a,b)).isLt.le.trans (Nat.mul_le_mul hL hL)
  have hn := Nat.mul_le_mul hi (Nat.add_le_add_right hx 2)
  simp only [digitRun, run, lit]
  omega

theorem weight_slots (a b : Fin L) (k i : ℕ) (hi : i ≤ size L) :
    (weight (prime L) a b k i).slots ≤ 1 + k * size L ^ 5 := by
  let q := size L
  obtain ⟨hq, hL, _, _, _, hp, _, _, hr⟩ := small L
  induction k generalizing i with
  | zero => simp [weight, lit]
  | succ k ih =>
    have he := ih (i / prime L) ((Nat.div_le_self _ _).trans hi)
    have hd := digit_slots (prime L) (i % prime L) a b (by omega) hp ((Nat.mod_le _ _).trans hi)
    have hc : 32+6*q + q*q*(q+2) ≤ q^5 := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      unfold q
      rw [hz]
      ring_nf
      omega
    simp only [weight, run, use, lit, apply, Nat.succ_mul]
    unfold q at hc
    omega

private theorem term_slots (a b : Fin L) (j : ℕ) (hj : j < count L) :
    (term (prime L) (rounds L) (count L) (Matching.exponent L (count L) (bound L))
      a b j).slots ≤ size L ^ 9 := by
  let q := size L
  let D := Matching.exponent L (count L) (bound L)
  obtain ⟨hq, hL, hk, hn, hW, hp, _, _, _⟩ := small L
  have hD := exponent_le L
  have hf (i : ℕ) (hi : i < count L) : (factor D j i).slots ≤ 4*q^4 + q + 4 := by
    have ht := power_slots 2 D
    unfold factor
    split <;> simp only [run, lit] <;> unfold q <;> omega
  have hprod : (product (count L) (factor D j)).slots ≤ 2 + q * (4*q^4 + q + 5) :=
    (loop_slots _ _ _ hf).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 2)
  let w := weight (prime L) b a (rounds L) j
  have hw : w.slots ≤ 1 + q*q^5 :=
    (weight_slots b a _ _ (hj.le.trans hn)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 1)
  have he : w.val ≤ q := by
    rw [show w.val = weights L ⟨j,hj⟩ a b from weight_val _ _ _ _ _]
    exact (weights_le _ _ _ _).trans hW
  have hd := power_slots 2 w.val
  calc
    _ ≤ 2 + q * (4*q^4 + q + 5) + 1 + q*q^5 + 2 + 4*q + 2 := by
      change (product (count L) (factor D j)).slots + (w.slots + (power 2 w.val).slots + 1) + 1 ≤ _
      omega
    _ ≤ _ := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      unfold q
      rw [hz]
      ring_nf
      omega

theorem label_slots (a b : Fin L) (e : Bool) : (label a b e).slots ≤ size L ^ 13 := by
  let q := size L
  obtain ⟨hq, hL, hk, hn, hW, hp, _, hB, _⟩ := small L
  have he : (entry (prime L) (rounds L) (count L) (bound L) a b).slots ≤ 1 + q*(q^9+1) :=
    (loop_slots _ _ _ (term_slots a b)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 1)
  have pow (x : ℕ) (hx : x ≤ q) : (power x (rounds L)).slots ≤ 2 + q*(q+2) :=
    (power_slots _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul hk (Nat.add_le_add_right hx 2)) 2)
  have hn' := pow _ hp
  have hb' := pow _ hB
  have hp' := prime_slots L
  have hk' := rounds_slots L
  cases e
  · exact one_le_pow₀ (by omega)
  · calc
      _ ≤ q^7 + q^5 + 2*(2 + q*(q+2)) + 1 + q*(q^9+1) + 4 := by
        simp only [label, ↓reduceIte, use, run, findPrime_val, findRounds_val, power_val]
        unfold count bound at he
        unfold q at *
        omega
      _ ≤ _ := by
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
        unfold q
        rw [hz]
        ring_nf
        omega

/-- Counters, scratch slots for the expression and the dense edge table. -/
def cells (L : ℕ) := (L+1)^2 + size L ^ 13 + 16

def bits (L : ℕ) := size L ^ 13 + 1

/-- One scan allowance per instruction. Each slot reserves 64 instructions
for comparisons, loop control, the fixed parameter formulas and access.
The pattern bit and both indices are inputs, so this charge does not pay
for discovering which positions are allowed. -/
def instruction (L : ℕ) := 64 * BitWork.scan (cells L) (bits L)

def cost (a b : Fin L) (enabled : Bool) := (label a b enabled).slots * instruction L

/-- Whole L by L table, including setup even when repeated at each entry. -/
def charge (L : ℕ) := (L+1)^2 * (size L ^ 13 * instruction L)

theorem peak_le (a b : Fin L) (enabled : Bool) :
    (label a b enabled).peak < 2 ^ (bits L - 1) :=
  lt_of_lt_of_le (label a b enabled).safe
    (pow_le_pow_right₀ (by decide) (label_slots a b enabled))

theorem cost_le (a b : Fin L) (enabled : Bool) : cost a b enabled ≤ charge L :=
  (Nat.mul_le_mul_right _ (label_slots a b enabled)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem table_le {R C : Type*} [Fintype R] [Fintype C]
    (u : R ↪ Fin L) (v : C ↪ Fin L) (E : R → C → Bool) :
    ∑ a, ∑ b, cost (u a) (v b) (E a b) ≤ charge L := by
  have hR : Fintype.card R ≤ L := by simpa using Fintype.card_le_of_injective _ u.injective
  have hC : Fintype.card C ≤ L := by simpa using Fintype.card_le_of_injective _ v.injective
  calc
    _ ≤ ∑ _a : R, ∑ _b : C, size L ^ 13 * instruction L :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => Nat.mul_le_mul_right _ (label_slots _ _ _)
    _ = (Fintype.card R * Fintype.card C) * (size L ^ 13 * instruction L) := by simp [mul_assoc]
    _ ≤ _ := by unfold charge; rw [pow_two]; gcongr <;> omega

private theorem cells_le {q : ℕ} (hq : size L ≤ q) : cells L ≤ q ^ 14 := by
  obtain ⟨h4, hL, _⟩ := small L
  have h2 : (L+1)^2 ≤ q^13 :=
    (Nat.pow_le_pow_left (hL.trans hq) _).trans (pow_le_pow_right₀ (by omega) (by decide))
  have h13 : size L ^ 13 ≤ q^13 := Nat.pow_le_pow_left hq _
  have h16 : 16 ≤ q^13 := le_trans (by decide : 16 ≤ 4^13) (Nat.pow_le_pow_left (h4.trans hq) _)
  have hm := Nat.mul_le_mul_right (q^13) (h4.trans hq)
  rw [show q^14 = q*q^13 from pow_succ' q 13]
  unfold cells
  omega

theorem bits_le {q : ℕ} (hq : 2+L+bound L ≤ q) : bits L ≤ q^14 :=
  (by unfold bits cells; omega : bits L ≤ cells L) |>.trans (cells_le hq)

theorem charge_le {q : ℕ} (hq : 2+L+bound L ≤ q) : charge L ≤ q^256 := by
  obtain ⟨h4, hL, _⟩ := small L
  change size L ≤ q at hq
  have hu : 4 ≤ q := h4.trans hq
  have hq' : 2 ≤ q^14 := (by omega : 2 ≤ q) |>.trans (Nat.le_self_pow (by decide) q)
  have hs := BitWork.scan_le hq' (cells_le hq) (bits_le hq)
  have h64 : 64 ≤ q^3 := Nat.pow_le_pow_left hu 3
  calc
    _ ≤ q^2 * (q^13 * (q^3 * (q^14)^16)) := by
      unfold charge instruction
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hL.trans hq) 2)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hq 13) (Nat.mul_le_mul h64 hs))
    _ = q^242 := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

/-- Magnitudes used by the short formulas for the threshold, radix, power
exponent and addresses of the recursive computation. -/
theorem control_words (L : ℕ) :
    let D := Matching.exponent L (count L) (bound L)
    let M := cells L + (2*L)^4 + L*L + 2*threshold L + radix L (prime L) + D
    M < 2 ^ (bits L - 1) := by
  let q := size L
  obtain ⟨h4, hL, _, _, _, _, hT, _, hr⟩ := small L
  have hD := exponent_le L
  have h2 : 2*L ≤ q^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h8 : (2*L)^4 ≤ q^8 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left h2 4
  have hL' := Nat.pow_le_pow_left hL 2
  have hh : L*L ≤ q^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hx : 16+2*q+2*q^2+q^4+q^8 ≤ q^13 := by
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le h4
    unfold q
    rw [hz]
    ring_nf
    omega
  have hq : 4 ≤ q^13 := h4.trans (Nat.le_self_pow (by decide) _)
  have ht := Nat.lt_two_pow_self (n := q^13 - 2)
  have hp : 2 ^ (q^13) = 4 * 2 ^ (q^13 - 2) := by
    conv_lhs => rw [show q^13 = 2 + (q^13-2) by omega, pow_add]
    rfl
  dsimp only
  unfold cells bits
  unfold q at *
  simp only [Nat.add_sub_cancel] at *
  omega

/-- Signed magnitude at a labeled entry. -/
theorem label_bound {R C : Type*} (E : R → C → Prop) [DecidableRel E]
    (u : R ↪ Fin L) (v : C ↪ Fin L) (a : R) (b : C) {q : ℕ}
    (hq : 2+L+bound L ≤ q) : |Isolation.labels E u v a b| < 2^(q^13) := by
  let r := label (u a) (v b) (decide (E a b))
  have hs : r.slots ≤ q^13 := (label_slots _ _ _).trans (Nat.pow_le_pow_left hq _)
  have h := (r.result_le.trans_lt r.safe).trans_le (Nat.pow_le_pow_right (by decide) hs)
  rw [← label_val, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h

end OCT.IsolationCost
