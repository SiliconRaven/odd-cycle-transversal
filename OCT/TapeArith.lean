import OCT.TapeBits
import OCT.TapePoly
import OCT.BitWork
import Mathlib.Tactic.DeriveFintype

/-! Uniform binary arithmetic on little-endian Boolean stacks. -/
namespace OCT.Stack

def value : Bits → ℕ
  | [] => 0
  | b :: bs => 2 * value bs + b.toNat

private theorem digit_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

@[simp] theorem low_value (b : Bool) (bs : Bits) :
    value (b :: bs) % 2 = b.toNat := by
  have := digit_lt b
  unfold value; omega

@[simp] theorem high_value (b : Bool) (bs : Bits) :
    value (b :: bs) / 2 = value bs := by
  have := digit_lt b
  rw [value]; omega

theorem value_lt (bs : Bits) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have := digit_lt b
    rw [value, List.length_cons, pow_succ]
    omega

def sumBit (x y c : Bool) := xor (xor x y) c
def nextFlag (sub x y c : Bool) :=
  let t := xor sub x
  (t && y) || ((t || y) && c)

/-- The precondition on the two words is equal length. The second component
is the carry for addition and the borrow for subtraction. -/
def ripple (sub : Bool) : Bits → Bits → Bool → Bits × Bool
  | x :: xs, y :: ys, c =>
    let z := ripple sub xs ys (nextFlag sub x y c)
    (sumBit x y c :: z.1, z.2)
  | _, _, c => ([], c)

theorem ripple_length (sub : Bool) (xs ys : Bits) (c : Bool)
    (h : xs.length = ys.length) : (ripple sub xs ys c).1.length = xs.length := by
  induction xs generalizing ys c with
  | nil => simp [ripple]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp [ripple, ih ys _ (by simpa using h)]

theorem ripple_plus (xs ys : Bits) (c : Bool) (h : xs.length = ys.length) :
    let z := ripple false xs ys c
    value z.1 + 2 ^ xs.length * z.2.toNat =
      BitWork.plus xs.length (value xs) (value ys) c.toNat := by
  induction xs generalizing ys c with
  | nil => simp [ripple, value, BitWork.plus]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hc : (nextFlag false x y c).toNat = (x.toNat + y.toNat + c.toNat) / 2 ∧
          (sumBit x y c).toNat = (x.toNat + y.toNat + c.toNat) % 2 := by
        cases x <;> cases y <;> cases c <;> decide
      simp only [List.length_cons, BitWork.plus, low_value, high_value, ripple,
        ← hc.1, ← hc.2, ← ih ys _ (by simpa using h)]
      rw [value, pow_succ]
      ring

theorem ripple_minus (xs ys : Bits) (c : Bool) (h : xs.length = ys.length) :
    let z := ripple true xs ys c
    (value z.1, z.2.toNat) = BitWork.minus xs.length (value xs) (value ys) c.toNat := by
  induction xs generalizing ys c with
  | nil => simp [ripple, value, BitWork.minus]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hc : (nextFlag true x y c).toNat = 1 - (2 + x.toNat - y.toNat - c.toNat) / 2 ∧
          (sumBit x y c).toNat = (2 + x.toNat - y.toNat - c.toNat) % 2 := by
        cases x <;> cases y <;> cases c <;> decide
      simp only [List.length_cons, BitWork.minus, low_value, high_value, ripple,
        ← hc.1, ← hc.2, ← ih ys _ (by simpa using h)]
      rfl

namespace Binary

inductive Reg where
  | lhs | rhs | flag | acc | arg | aux | tmp | quot
  deriving DecidableEq, Fintype

open Reg

def st (x y c a : Bits) (s : Store Reg) : Store Reg
  | lhs => x
  | rhs => y
  | flag => c
  | acc => a
  | i => s i

@[simp] theorem put_lhs (x y c a : Bits) (s : Store Reg) (v : Bits) :
    put (st x y c a s) lhs v = st v y c a s := by
  funext i; cases i <;> rfl

@[simp] theorem put_rhs (x y c a : Bits) (s : Store Reg) (v : Bits) :
    put (st x y c a s) rhs v = st x v c a s := by
  funext i; cases i <;> rfl

@[simp] theorem put_flag (x y c a : Bits) (s : Store Reg) (v : Bits) :
    put (st x y c a s) flag v = st x y v a s := by
  funext i; cases i <;> rfl

@[simp] theorem put_acc (x y c a : Bits) (s : Store Reg) (v : Bits) :
    put (st x y c a s) acc v = st x y c v s := by
  funext i; cases i <;> rfl

/-- Both continuations are expanded at program construction time. -/
def read (i : Reg) (k : Bool → Cmd Reg) := Cmd.branch i .skip (k false) (k true)

theorem read_run {i : Reg} {k : Bool → Cmd Reg} {s t : Store Reg} {b n}
    (h : (s i).head? = some b) (run : Exec (k b) s t n) :
    Exec (read i k) s t (1 + n) := by
  apply Exec.branch
  rw [h]
  cases b <;> exact run

def cell (sub : Bool) :=
  read lhs fun x => read rhs fun y => read flag fun c =>
    .seq (.pop lhs) (.seq (.pop rhs) (.seq (.pop flag)
      (.seq (.push flag (nextFlag sub x y c)) (.push acc (sumBit x y c)))))

theorem cell_run (sub x y c : Bool) (xs ys a : Bits) (s : Store Reg) :
    Exec (cell sub) (st (x::xs) (y::ys) [c] a s)
      (st xs ys [nextFlag sub x y c] (sumBit x y c :: a) s) 10 := by
  unfold cell
  apply read_run (b := x) (n := 9) rfl
  apply read_run (b := y) (n := 8) rfl
  apply read_run (b := c) (n := 7) rfl
  apply Exec.seq (m := 6) (Exec.pop _ _)
  rw [put_lhs]
  apply Exec.seq (m := 5) (Exec.pop _ _)
  rw [put_rhs]
  apply Exec.seq (m := 4) (Exec.pop _ _)
  rw [put_flag]
  apply Exec.seq (m := 2) (Exec.push _ _ _)
  rw [put_flag]
  rw [← put_acc xs ys _ a s]
  exact Exec.push _ _ _

/-- Eleven transitions per position, including the loop test. -/
theorem ripple_run (sub : Bool) (xs ys : Bits) (h : xs.length = ys.length)
    (c : Bool) (a : Bits) (s : Store Reg) :
    let z := ripple sub xs ys c
    Exec (.loop lhs (cell sub)) (st xs ys [c] a s)
      (st [] [] [z.2] (z.1.reverse ++ a) s) (11 * xs.length + 1) := by
  induction xs generalizing ys c a with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    exact .done rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have run := Exec.more (i := lhs) (by simp [st]) (cell_run sub x y c xs ys a s)
        (ih ys (by simpa using h) _ _)
      simpa [ripple, List.reverse_cons, Nat.mul_succ, Nat.add_left_comm,
        Nat.add_comm, Nat.add_assoc] using run

def arith (sub c : Bool) : Cmd Reg :=
  .seq (unpack rhs lhs flag) (.seq (.push flag c)
    (.seq (.loop lhs (cell sub)) (.seq (rev acc rhs) (rev flag rhs))))

private def emptyStore : Store Reg := fun _ => []

@[simp] private theorem solo_rhs (u : Bits) : solo rhs u = st [] u [] [] emptyStore := by
  funext i; cases i <;> rfl

private theorem rev_acc (x y c a : Bits) (s : Store Reg) :
    Within (rev acc rhs) (st x y c a s) (st x (a.reverse ++ y) c [] s)
      (5 * a.length + 1) := by
  have h := rev_run (st x y c a s) (show acc ≠ rhs by decide)
  rw [put_acc, put_rhs] at h
  exact h

theorem arith_run (sub c : Bool) (xs ys : Bits) (h : xs.length = ys.length) :
    let z := ripple sub xs ys c
    Within (arith sub c) (solo rhs (pack xs ys)) (solo rhs (z.2 :: z.1))
      (BitWork.sweep xs.length) := by
  let z := ripple sub xs ys c
  let s := emptyStore
  have h₁ := unpack_run (st [] (pack xs ys) [] [] s) (show rhs ≠ lhs by decide)
    (show rhs ≠ flag by decide) (show lhs ≠ flag by decide) rfl rfl (a := xs) (b := ys) rfl
  rw [put_rhs, put_lhs] at h₁
  have h₂ : Within (.push flag c) (st xs ys [] [] s) (st xs ys [c] [] s) 2 := by
    rw [← put_flag xs ys [] [] s [c]]
    exact ⟨2, le_rfl, .push _ _ _⟩
  have h₃ : Within (.loop lhs (cell sub)) (st xs ys [c] [] s)
      (st [] [] [z.2] z.1.reverse s) (11 * xs.length + 1) := by
    refine ⟨_, le_rfl, ?_⟩
    simpa only [List.append_nil] using ripple_run sub xs ys h c [] s
  have h₄ := rev_acc [] [] [z.2] z.1.reverse s
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
  have h₅ := rev_run (st [] z.1 [z.2] [] s) (show flag ≠ rhs by decide)
  rw [put_flag, put_rhs] at h₅
  change Within _ _ (st [] (z.2 :: z.1) [] [] s) 6 at h₅
  simp only [solo_rhs]
  refine (h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))).mono ?_
  have hh : z.1.length = xs.length := ripple_length sub xs ys c h
  unfold BitWork.sweep
  omega

end Binary

theorem poly_ripple {X : Type} (sub c : Bool) (xs ys : X → Bits)
    (h : ∀ x, (xs x).length = (ys x).length) :
    Poly (fun x => pack (xs x) (ys x)) (fun x =>
      let z := ripple sub (xs x) (ys x) c
      z.2 :: z.1) := by
  apply Computes.poly (c := 32) (d := 1) (b := fun x => BitWork.sweep (xs x).length)
  · exact ⟨Binary.Reg, inferInstance, inferInstance, .rhs, Binary.arith sub c,
      fun x => Binary.arith_run sub c (xs x) (ys x) (h x)⟩
  · intro x
    simp only [BitWork.sweep, pack, List.length_append, List.length_cons, pow_one]
    rw [h x]
    omega

end OCT.Stack
