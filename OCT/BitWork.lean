import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Schoolbook bit work

Words are signed binary magnitudes with one sign bit. The natural-number
notation in the digit loops gives their denotation. Modulo two, division
by two, and twice a word plus a bit mean reading the low digit, advancing
on the input, and emitting a digit. Arithmetic on a single ripple cell
has bounded fan-in. The tape model charges a fixed allowance per digit
and uses full sweeps, including padding, instead of random access.

The model specifies prices for its own operations. It does not estimate
the runtime of Lean's evaluator, or price arbitrary function applications.
A bound in this model requires a bound on the actual instruction count
and on payloads, counts, addresses and table lengths.
-/
namespace OCT.BitWork

/-- Unsigned radix-two addition, least significant bit first. -/
def plus : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | w + 1, x, y, c =>
    let s := x % 2 + y % 2 + c
    2 * plus w (x / 2) (y / 2) (s / 2) + s % 2

theorem plus_spec (w x y c : ℕ) (hx : x < 2^w) (hy : y < 2^w) (hc : c < 2) :
    plus w x y c = x + y + c := by
  induction w generalizing x y c with
  | zero => simp [plus] at *; omega
  | succ w ih =>
    rw [pow_succ] at hx hy
    simp only [plus]
    rw [ih (x / 2) (y / 2) ((x % 2 + y % 2 + c) / 2) (by omega) (by omega) (by omega)]
    omega

/-- Subtract with incoming borrow; return low bits and outgoing borrow. -/
def minus : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, c => (0, c)
  | w + 1, x, y, c =>
    let s := 2 + x % 2 - y % 2 - c
    let z := minus w (x / 2) (y / 2) (1 - s / 2)
    (2 * z.1 + s % 2, z.2)

theorem minus_spec (w x y c : ℕ) (hx : x < 2^w) (hy : y < 2^w) (hc : c < 2) :
    let z := minus w x y c
    z.1 < 2^w ∧ z.2 < 2 ∧ z.1 + y + c = x + 2^w * z.2 := by
  induction w generalizing x y c with
  | zero => simp [minus] at *; omega
  | succ w ih =>
    rw [pow_succ] at hx hy
    let s := 2 + x % 2 - y % 2 - c
    let z := minus w (x / 2) (y / 2) (1 - s / 2)
    obtain ⟨h₁, h₂, he⟩ := ih (x / 2) (y / 2) (1 - s / 2) (by omega) (by omega) (by omega)
    change z.1 < 2^w at h₁
    change z.2 < 2 at h₂
    change z.1 + y / 2 + (1 - s / 2) = x / 2 + 2^w * z.2 at he
    change 2 * z.1 + s % 2 < 2^(w+1) ∧ z.2 < 2 ∧
      2 * z.1 + s % 2 + y + c = x + 2^(w+1) * z.2
    rw [pow_succ, Nat.mul_right_comm (2^w) 2 z.2]
    unfold s at *
    omega

theorem trySub_spec (w x y : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    let z := minus w x y 0
    (z.2 = 0 ↔ y ≤ x) ∧ (z.2 = 0 → z.1 = x - y) := by
  obtain ⟨h₁, h₂, he⟩ := minus_spec w x y 0 hx hy (by decide)
  rcases show (minus w x y 0).2 = 0 ∨ (minus w x y 0).2 = 1 by omega with h | h <;>
    simp [h] at he ⊢ <;> omega

/-- Multiply by scanning x, shifting the partial product and conditionally
adding y. w bounds the bits of x, n bounds the bits of y. -/
def times (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | w + 1, x, y =>
    let p := 2 * times n w (x / 2) y
    if x % 2 = 0 then p else plus (n + w + 1) p y 0

theorem times_spec (n w x y : ℕ) (hx : x < 2^w) (hy : y < 2^n) :
    times n w x y = x * y ∧ x * y < 2^(n + w) := by
  have bound : x * y < 2^(n + w) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_lt_mul_of_lt_of_lt hy hx
  refine ⟨?_, bound⟩
  induction w generalizing x with
  | zero => simp [times] at *; omega
  | succ w ih =>
    rw [pow_succ] at hx
    have h : x / 2 < 2^w := by omega
    have hp : x / 2 * y < 2^(n + w) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_lt_mul_of_lt_of_lt hy h
    simp only [times, ih (x / 2) h hp]
    have he : x * y = 2 * (x / 2 * y) + (x % 2) * y := by
      calc
        _ = (2 * (x / 2) + x % 2) * y := by congr 1; omega
        _ = _ := by ring
    rw [he]
    split
    · simp_all
    · have : x % 2 = 1 := by omega
      rw [this, Nat.one_mul]
      apply plus_spec
      · rw [pow_succ]; omega
      · exact hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · decide

/-- Restoring long division. The partial remainder is always less than y;
one comparison and trial subtraction therefore suffice per input bit. -/
def divide (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | w + 1, x, y =>
    let (q, r) := divide n w (x / 2) y
    let r' := 2 * r + x % 2
    let z := minus (n + 1) r' y 0
    if z.2 = 0 then (2 * q + 1, z.1) else (2 * q, r')

private theorem divide_inv (n w x y : ℕ) (hx : x < 2^w) (hy : y < 2^n) (hp : 0 < y) :
    let (q, r) := divide n w x y
    r + y * q = x ∧ r < y := by
  induction w generalizing x with
  | zero => simp [divide] at *; omega
  | succ w ih =>
    rw [pow_succ] at hx
    have h := ih (x / 2) (by omega)
    generalize he : divide n w (x / 2) y = v at h
    obtain ⟨q, r⟩ := v
    obtain ⟨hq, hr⟩ := h
    let r' := 2 * r + x % 2
    have hr' : r' < 2 * y := by unfold r'; omega
    have he' : r' + 2 * (y * q) = x := by unfold r'; omega
    obtain ⟨hb, hz⟩ := trySub_spec (n + 1) r' y (by rw [pow_succ]; omega)
      (by rw [pow_succ]; omega)
    rw [divide, he]
    dsimp only
    split
    · rename_i hpos
      rw [hz hpos]
      have := hb.mp hpos
      rw [show y * (2 * q + 1) = 2 * (y * q) + y by ring]
      omega
    · rename_i hneg
      have := mt hb.mpr hneg
      rw [show y * (2 * q) = 2 * (y * q) by ring]
      omega

theorem divide_spec (n w x y : ℕ) (hx : x < 2^w) (hy : y < 2^n) (hp : 0 < y) :
    divide n w x y = (x / y, x % y) := by
  have h := divide_inv n w x y hx hy hp
  generalize divide n w x y = v at *
  obtain ⟨q, r⟩ := v
  obtain ⟨he, hf⟩ := (Nat.div_mod_unique hp).mpr h
  rw [he, hf]

def Fits (w : ℕ) (a : ℤ) : Prop := a.natAbs < 2^w

def negBit : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def signed (b : Bool) (x : ℕ) : ℤ := if b then -(x : ℤ) else x

theorem unpack (x : ℤ) : signed (negBit x) x.natAbs = x := by cases x <;> rfl

def add (w : ℕ) (x y : ℤ) : ℤ :=
  if negBit x = negBit y then signed (negBit x) (plus w x.natAbs y.natAbs 0)
  else
    let z := minus w x.natAbs y.natAbs 0
    if z.2 = 0 then signed (negBit x) z.1
    else signed (negBit y) (minus w y.natAbs x.natAbs 0).1

theorem add_spec {w : ℕ} {x y : ℤ} (hx : Fits w x) (hy : Fits w y) :
    add w x y = x + y := by
  have ax := unpack x
  have ay := unpack y
  obtain ⟨hb, hd⟩ := trySub_spec w _ _ hx hy
  obtain ⟨hb', hd'⟩ := trySub_spec w _ _ hy hx
  unfold add
  split
  · rename_i h
    rw [plus_spec w _ _ 0 hx hy (by decide), h]
    rw [h] at ax
    cases e : negBit y <;> simp only [signed, e, Bool.false_eq_true, ↓reduceIte] at * <;> omega
  · rename_i hne
    dsimp only
    split
    · rename_i h
      rw [hd h]
      have := hb.mp h
      cases e : negBit x <;> cases f : negBit y <;>
        simp [e, f] at hne <;> simp [signed, e, f] at ax ay ⊢ <;> omega
    · rename_i h
      have := mt hb.mpr h
      rw [hd' (hb'.mpr (by omega))]
      cases e : negBit x <;> cases f : negBit y <;>
        simp [e, f] at hne <;> simp [signed, e, f] at ax ay ⊢ <;> omega

def mul (w : ℕ) (x y : ℤ) : ℤ :=
  signed (negBit x ^^ negBit y) (times w w x.natAbs y.natAbs)

theorem mul_spec {w : ℕ} {x y : ℤ} (hx : Fits w x) (hy : Fits w y) :
    mul w x y = x * y := by
  unfold mul
  rw [(times_spec w w _ _ hx hy).1]
  conv_rhs => rw [← unpack x, ← unpack y]
  cases negBit x <;> cases negBit y <;> simp [signed]

def quotRem (w : ℕ) (x y : ℤ) : ℤ × ℤ :=
  if y = 0 then (0, x)
  else
    let (q, r) := divide w w x.natAbs y.natAbs
    (signed (negBit x ^^ negBit y) q, signed (negBit x) r)

theorem quotRem_spec {w : ℕ} {x y : ℤ} (hx : Fits w x) (hy : Fits w y) :
    quotRem w x y = (x.tdiv y, x.tmod y) := by
  unfold quotRem
  split
  · subst y
    simp
  · rename_i h
    rw [divide_spec w w _ _ hx hy (by omega)]
    cases x <;> cases y <;> rfl

/-- Multiplication and truncated division by a power of two are copies
with low zero bits appended or low bits dropped. -/
def shiftL (x : ℤ) : ℕ → ℤ
  | 0 => x
  | s + 1 => 2 * shiftL x s

def drop : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x => drop s (x / 2)

theorem shiftL_spec (x : ℤ) (s : ℕ) : shiftL x s = x * 2^s := by
  induction s with
  | zero => simp [shiftL]
  | succ s ih => rw [shiftL, ih, pow_succ]; ring

theorem drop_spec (s x : ℕ) : drop s x = x / 2^s := by
  induction s generalizing x with
  | zero => simp [drop]
  | succ s ih => rw [drop, ih, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

def shiftR (x : ℤ) (s : ℕ) := signed (negBit x) (drop s x.natAbs)

theorem shiftR_spec (x : ℤ) (s : ℕ) : shiftR x s = x.tdiv (2^s) := by
  rw [shiftR, drop_spec, show (2 : ℤ)^s = Int.ofNat (2^s) by simp]
  cases x <;> rfl

def less (w : ℕ) (x y : ℤ) := negBit (add w x (-y))

theorem less_spec {w : ℕ} {x y : ℤ} (hx : Fits w x) (hy : Fits w y) :
    less w x y = true ↔ x < y := by
  rw [less, add_spec hx (by simpa [Fits] using hy)]
  have h (z : ℤ) : negBit z = true ↔ z < 0 := by cases z <;> simp [negBit]
  rw [h]
  omega

private theorem widen {n m : ℕ} {x : ℤ} (h : Fits n x) (hn : n ≤ m) : Fits m x :=
  h.trans_le (Nat.pow_le_pow_right (by decide) hn)

theorem add_fits {w : ℕ} {x y : ℤ} (hx : Fits w x) (hy : Fits w y) : Fits (w + 1) (x + y) := by
  unfold Fits at *
  rw [pow_succ]
  have := Int.natAbs_add_le x y
  omega

theorem mul_fits {u v : ℕ} {x y : ℤ} (hx : Fits u x) (hy : Fits v y) :
    Fits (u + v) (x * y) := by
  rw [Fits, Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx hy

theorem tdiv_fits {w : ℕ} {x y : ℤ} (hx : Fits w x) : Fits w (x.tdiv y) := by
  rw [Fits, Int.natAbs_tdiv]
  exact (Nat.div_le_self _ _).trans_lt hx

theorem tmod_fits {w : ℕ} {x y : ℤ} (hx : Fits w x) : Fits w (x.tmod y) := by
  rw [Fits, Int.natAbs_tmod]
  exact (Nat.mod_le _ _).trans_lt hx

theorem shiftL_fits {w s : ℕ} {x : ℤ} (hx : Fits w x) : Fits (w + s) (x * 2^s) := by
  rw [Fits, Int.natAbs_mul, Int.natAbs_pow, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))

/-- The complete scalar instruction set. Integer division truncates to
zero, and agrees with mathematical exact division whenever y divides x.
Shifts use a count, not the bit length of a count. -/
inductive Op where
  | copy | plus | sub | times | quot | rem | lt | eq | shl | shr
  deriving DecidableEq

def Op.ok (o : Op) (w : ℕ) (x y : ℤ) : Prop :=
  Fits w x ∧ Fits w y ∧ ((o = .shl ∨ o = .shr) → y.natAbs ≤ w)

def Op.eval (o : Op) (w : ℕ) (x y : ℤ) : ℤ :=
  match o with
  | .copy => x
  | .plus => add w x y
  | .sub => add w x (-y)
  | .times => mul w x y
  | .quot => (quotRem w x y).1
  | .rem => (quotRem w x y).2
  | .lt => if less w x y then 1 else 0
  | .eq => if add w x (-y) = 0 then 1 else 0
  | .shl => shiftL x y.natAbs
  | .shr => shiftR x y.natAbs

def Op.value (o : Op) (x y : ℤ) : ℤ :=
  match o with
  | .copy => x
  | .plus => x + y
  | .sub => x - y
  | .times => x * y
  | .quot => x.tdiv y
  | .rem => x.tmod y
  | .lt => if x < y then 1 else 0
  | .eq => if x = y then 1 else 0
  | .shl => x * 2^y.natAbs
  | .shr => x.tdiv (2^y.natAbs)

theorem Op.eval_spec {o : Op} {w : ℕ} {x y : ℤ} (ho : o.ok w x y) :
    o.eval w x y = o.value x y := by
  obtain ⟨hx, hy, _⟩ := ho
  have hn : Fits w (-y) := by simpa [Fits] using hy
  cases o <;> simp [Op.eval, Op.value, add_spec hx hy, add_spec hx hn, mul_spec hx hy,
    quotRem_spec hx hy, less_spec hx hy, shiftL_spec, shiftR_spec, ← sub_eq_add_neg, sub_eq_zero]

theorem Op.output_fits {o : Op} {w : ℕ} {x y : ℤ} (ho : o.ok w x y) :
    Fits (2*w + 1) (o.eval w x y) := by
  rw [eval_spec ho]
  obtain ⟨hx, hy, hs⟩ := ho
  have h₀ : Fits (2*w + 1) 0 := by simp [Fits]
  have h₁ : Fits (2*w + 1) 1 := widen (show Fits 1 1 by unfold Fits; decide) (by omega)
  cases o <;> simp only [Op.value]
  · exact widen hx (by omega)
  · exact widen (add_fits hx hy) (by omega)
  · exact widen (add_fits hx (by simpa [Fits] using hy)) (by omega)
  · exact widen (mul_fits hx hy) (by omega)
  · exact widen (tdiv_fits hx) (by omega)
  · exact widen (tmod_fits hx) (by omega)
  · split <;> assumption
  · split <;> assumption
  · have := hs (.inl rfl)
    exact widen (shiftL_fits hx) (by omega)
  · exact widen (tdiv_fits hx) (by omega)

/-- One pass over a magnitude of length w, allowing a high carry or sign.
A fixed-size full-adder or borrow cell, a mux, bit reads, writes and tape
head steps are charged at 32 bit operations per position. -/
def sweep (w : ℕ) := 32 * (w + 1)

/-- Pad partial products to 2w+1. Each input digit of multiply/divide
can shift, add/subtract, select and rewind. Use the same allowance for
repeated one-position shifts, including decrementing the shift count.
The eight fixed sweeps cover sign handling, zero checks, operand copies,
two borrow runs and output normalization. -/
def Op.ticks (o : Op) (w : ℕ) : ℕ :=
  (8 + 4 * match o with
    | .times | .quot | .rem | .shl | .shr => w
    | _ => 0) * sweep (2*w + 1)

def word (w : ℕ) := 1024 * (w + 1)^2

theorem Op.ticks_le (o : Op) (w : ℕ) : o.ticks w ≤ word w := by
  have h : (8 + 4*w) * sweep (2*w + 1) ≤ word w := by
    calc
      _ ≤ (16 * (w + 1)) * (64 * (w + 1)) := Nat.mul_le_mul (by omega) (by unfold sweep; omega)
      _ = _ := by unfold word; ring
  cases o <;> simp only [Op.ticks] <;>
    exact (Nat.mul_le_mul_right _ (by omega)).trans h

/-- A scan of n fixed-width cells. Count setup/termination even for an
empty table. w must cover magnitudes and indices. Per cell: read,
compare or increment an address, copy or replace the payload. -/
def scan (n w : ℕ) := (n + 1) * word w

theorem word_le {w q : ℕ} (hq : 2 ≤ q) (hw : w ≤ q) : word w ≤ q^14 := by
  unfold word
  calc
    _ ≤ 1024 * (2*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^12 * q^2 := by ring
    _ ≤ q^12 * q^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
    _ = _ := by rw [← pow_add]

theorem scan_le {n w q : ℕ} (hq : 2 ≤ q) (hn : n ≤ q) (hw : w ≤ q) : scan n w ≤ q^16 := by
  have h : n+1 ≤ q^2 := by
    rw [pow_two]
    exact (show n+1 ≤ 2*q by omega).trans (Nat.mul_le_mul_right q hq)
  exact (Nat.mul_le_mul h (word_le hq hw)).trans_eq (by rw [← pow_add])

end OCT.BitWork
