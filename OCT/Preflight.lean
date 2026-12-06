import OCT.IsolationCost
import OCT.Resources
import OCT.Envelope

/-!
# Computing a schedule budget

Factorials and integer division replace the default recursion for the
binomial coefficient. The algorithm never uses an output budget as
the bound of a loop. Charge includes all trial powers in the two ceiling
logarithms, the factorial partial products and evaluation of the
quasipolynomial envelope.
-/

namespace OCT.Preflight

open IsolationCost IsolationCost.Run

private def factorial (n : ℕ) := product n fun i => lit (i+1)

private theorem factorial_val (n : ℕ) : (factorial n).val = n.factorial := by
  simp only [factorial, product_val, lit]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private def dimension (m b : ℕ) :=
  let n := 2*m + b - 1
  let a := run .div (factorial n) (run .mul (factorial b) (factorial (n-b)))
  run .mul a a

private theorem dimension_val (m b : ℕ) (hm : 0 < m) :
    (dimension m b).val = Dimension.d m b := by
  unfold Dimension.d
  rw [Nat.choose_eq_factorial_div_factorial (by omega), pow_two]
  simp [dimension, run, apply, factorial_val]

private def block (m i : ℕ) :=
  let d := power 2 i
  run .div (run .sub (run .add (lit m) d) (lit 1)) d

private theorem block_val (m i : ℕ) : (block m i).val = Rates.block m i := by
  simp [block, Rates.block, Nat.ceilDiv_eq_add_pred_div, run, apply, lit]

private def width (c k : ℕ) :=
  let x := run .sub (findRounds (c+2)) (lit 1)
  let y := run .sub (findRounds (k+2)) (lit 1)
  run .add x (run .mul (lit 3) y)

private theorem width_val (c k : ℕ) : (width c k).val = Isolation.width c k := by
  simp [width, run, apply, lit, findRounds_val, Isolation.rounds, Isolation.width]

private def envelope (c k : ℕ) :=
  let a := run .mul (lit c) (power (k+1) 3)
  let u := width c k
  let e := run .mul (run .mul (lit 13) u) (run .add u (lit 1))
  run .add (run .add (lit 2) a) (use e (power 2))

private theorem envelope_val (c k : ℕ) : (envelope c k).val = Envelope.M c k := by
  simp [envelope, run, apply, use, lit, width_val, Envelope.M]

/-- Evaluate the arithmetic expression and record every intermediate magnitude. -/
def evaluate (k I c i : ℕ) : Run :=
  use (block (k+1) i) fun b =>
    let v := run .add (lit I) (lit k)
    let v := run .add v (power 2 b)
    let v := run .add v (dimension (k+1) b)
    let v := run .add v (envelope c k)
    run .add v (lit 2)

def fastBase (k I c i : ℕ) := (evaluate k I c i).val

theorem fastBase_eq (k I c i : ℕ) : fastBase k I c i = Resources.base k I (Envelope.M c k) i := by
  simp [fastBase, evaluate, use, run, apply, lit, block_val, dimension_val, envelope_val,
    Resources.base]

variable {m b k I c i q : ℕ}

private theorem factorial_slots {n q : ℕ} (hn : n ≤ q) :
    (factorial n).slots ≤ 2 + q*(q+2) := by
  refine (loop_slots _ _ _ (b := q+1) ?_).trans ?_
  · intro i hi
    change i + 1 + 1 ≤ _
    omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 2

private theorem dimension_slots (hm : m ≤ q) (hb : b ≤ q) (hq : 4 ≤ q) :
    (dimension m b).slots ≤ q^6 := by
  have h1 := factorial_slots (show 2*m+b-1 ≤ 3*q by omega)
  have h2 := factorial_slots (show b ≤ 3*q by omega)
  have h3 := factorial_slots (show 2*m+b-1-b ≤ 3*q by omega)
  calc
    _ ≤ 6*(2 + 3*q*(3*q+2)) + 5 := by simp only [dimension, run]; omega
    _ ≤ _ := by
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hq
      ring_nf
      omega

private theorem envelope_slots (hc : c+2 ≤ q) (hk : k+2 ≤ q) (hq : 4 ≤ q) :
    (envelope c k).slots ≤ q^9 := by
  have hx := findRounds_slots _ _ hq hc
  have hy := findRounds_slots _ _ hq hk
  have hu : (width c k).slots ≤ 2*q^5 + 12 := by simp only [width, run, lit]; omega
  let u := Isolation.width c k
  have hv : u ≤ 4*q := by
    have small (n : ℕ) : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have := small (c+2)
    have := small (k+2)
    unfold u Isolation.width
    omega
  have he : 13*u*(u+1) ≤ 13*(4*q)*(4*q+1) := by gcongr
  have hz := power_slots 2 (13*u*(u+1))
  have hs := power_slots (k+1) 3
  calc
    _ ≤ 64 + 4*q + 4*q^5 + 4*(13*(4*q)*(4*q+1)) := by
      simp only [envelope, run, use, apply, lit, width_val]
      unfold u at he hz
      omega
    _ ≤ _ := by
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hq
      ring_nf
      omega

theorem slots_le (hk : k < I) (hi : i ≤ Nat.log 2 (k+1)) :
    (evaluate k I c i).slots ≤ (I+c+4)^11 := by
  let q := I+c+4
  let m := k+1
  let b := Rates.block m i
  have hq : 4 ≤ q := by omega
  have hm : m ≤ q := by omega
  have hb : b ≤ q := ((Rates.block_bounds (by omega)).2.1).trans hm
  have hi' : i ≤ q := (hi.trans (Nat.log_le_self _ _)).trans hm
  have hd := dimension_slots hm hb hq
  have he := envelope_slots (c := c) (k := k) (by omega) (by omega) hq
  have hb' := power_slots 2 b
  have hz := power_slots 2 i
  have hw : (block m i).slots ≤ 9*q+10 := by simp only [block, run, lit]; omega
  calc
    _ ≤ 32 + 15*q + q^6 + q^9 := by
      simp only [evaluate, use, run, lit, block_val]
      unfold b m at *
      omega
    _ ≤ _ := by
      change _ ≤ q^11
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      rw [hz]
      ring_nf
      omega

/-- A padded address space and signed operand width. -/
def extent (k I c i : ℕ) := (evaluate k I c i).slots + I + c + k + i + 16

theorem peak_lt (k I c i : ℕ) :
    (evaluate k I c i).peak < 2 ^ (extent k I c i - 1) :=
  (evaluate k I c i).safe.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold extent; omega))

theorem extent_le (hk : k < I) (hi : i ≤ Nat.log 2 (k+1)) :
    extent k I c i ≤ (I+c+4)^12 := by
  let q := I+c+4
  have hq : 4 ≤ q := by omega
  have hs := slots_le (c := c) hk hi
  have hi' := hi.trans (Nat.log_le_self _ _)
  calc
    _ ≤ q^11 + 3*q + 16 := by unfold extent q; omega
    _ ≤ _ := by
      change _ ≤ q^12
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hq
      rw [hz]
      ring_nf
      omega

/-- The budget itself can be large, but fits a polynomial number of bits. -/
theorem fastBase_lt (hk : k < I) (hi : i ≤ Nat.log 2 (k+1)) :
    fastBase k I c i < 2^((I+c+4)^11) :=
  ((evaluate k I c i).result_le.trans_lt (evaluate k I c i).safe).trans_le
    (Nat.pow_le_pow_right (by decide) (slots_le hk hi))

/-- Charge for setup at one schedule index, including control and accesses. -/
def charge (k I c i : ℕ) :=
  let n := extent k I c i
  64*n*BitWork.scan n n

theorem charge_le (hk : k < I) (hi : i ≤ Nat.log 2 (k+1)) :
    charge k I c i ≤ (I+c+4)^256 := by
  let q := I+c+4
  have hq : 4 ≤ q := by omega
  have hn : extent k I c i ≤ q^12 := extent_le hk hi
  have hq' : 2 ≤ q^12 := (by omega : 2 ≤ q) |>.trans (Nat.le_self_pow (by decide) q)
  have h64 : 64 ≤ q^3 := Nat.pow_le_pow_left hq 3
  calc
    _ ≤ q^3 * q^12 * (q^12)^16 :=
      Nat.mul_le_mul (Nat.mul_le_mul h64 hn) (BitWork.scan_le hq' hn hn)
    _ = q^207 := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

end OCT.Preflight
