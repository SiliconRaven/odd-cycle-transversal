import OCT.BitWork
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Sort

/-!
# Traces of word operations on binary tables

An event contains only a bounded scalar opcode and its two operands.
The trace records computations, not user-supplied costs or callbacks.
A physical table access can be expanded by `access` into a full stream
of address tests, increments and copies. In particular the payload
width alone does not price random access.

The polynomial theorem applies to expanded traces. Using it for an
algorithm requires accounting for control and producing the operands.
The scan implementations below use only the explicit input streams,
small constants and previous results. Costs of generating other traces
(e.g. the choice of which pivots to inspect) must be counted separately.
-/

namespace OCT.BitWork

/-- Least significant digit first. -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: bits w (x / 2)

def magnitude : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * magnitude bs + b.toNat

theorem magnitude_bits {w x : ℕ} (hx : x < 2^w) : magnitude (bits w x) = x := by
  induction w generalizing x with
  | zero => simp [bits, magnitude] at *; omega
  | succ w ih =>
    rw [pow_succ] at hx
    rw [bits, magnitude, ih (x := x / 2) (by omega)]
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

def encode (w : ℕ) (x : ℤ) := negBit x :: bits w x.natAbs

def decode : List Bool → ℤ
  | [] => 0
  | b :: bs => signed b (magnitude bs)

theorem decode_encode {w : ℕ} {x : ℤ} (hx : Fits w x) : decode (encode w x) = x := by
  rw [encode, decode, magnitude_bits hx, unpack]

@[simp] theorem encode_length (w : ℕ) (x : ℤ) : (encode w x).length = w + 1 := by
  have h (w a : ℕ) : (bits w a).length = w := by
    induction w generalizing a <;> simp_all [bits]
  simp [encode, h]

theorem tape_length (w : ℕ) (xs : List ℤ) :
    (xs.flatMap (encode w)).length = xs.length * (w + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul, Nat.add_comm]

structure Event where
  op : Op
  x : ℤ
  y : ℤ

def Event.run (w : ℕ) (e : Event) := e.op.eval w e.x e.y

abbrev Trace := List Event

def valid (w : ℕ) (es : Trace) : Prop := ∀ e ∈ es, e.op.ok w e.x e.y

def price (w : ℕ) (es : Trace) := (es.map (fun e => e.op.ticks w)).sum

@[simp] theorem valid_append (w : ℕ) (as bs : Trace) :
    valid w (as ++ bs) ↔ valid w as ∧ valid w bs := List.forall_mem_append

@[simp] theorem price_append (w : ℕ) (as bs : Trace) :
    price w (as ++ bs) = price w as + price w bs := by simp [price]

theorem events_le_price (w : ℕ) (es : Trace) : es.length ≤ price w es := by
  induction es with
  | nil => simp [price]
  | cons e es ih =>
    have hp : 1 ≤ e.op.ticks w := by
      unfold Op.ticks sweep
      exact Nat.mul_pos (by omega) (by omega)
    simpa [price, Nat.add_comm] using Nat.add_le_add hp ih

theorem price_le (w : ℕ) (es : Trace) : price w es ≤ es.length * word w := by
  induction es with
  | nil => simp [price]
  | cons e es ih =>
    simpa [price, add_mul, Nat.add_comm] using Nat.add_le_add (e.op.ticks_le w) ih

/-- For q >= 2, encode every result without loss and bound the total
schoolbook cost. The extra exponent covers even b = 0. -/
theorem polynomial {w q a b : ℕ} {es : Trace} (hq : 2 ≤ q) (hw : w ≤ q^b)
    (hn : es.length ≤ q^a) (hv : valid w es) :
    price w es ≤ q^(a + 14*(b+1)) ∧
    ∀ e ∈ es, decode (encode (2*w+1) (e.run w)) = e.op.value e.x e.y := by
  have hp : 2 ≤ q^(b+1) := hq.trans (by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ b+1 by omega))
  have hw' : w ≤ q^(b+1) := hw.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, fun e he => (decode_encode (Op.output_fits (hv e he))).trans (Op.eval_spec (hv e he))⟩
  calc
    _ ≤ es.length * word w := price_le w es
    _ ≤ q^a * (q^(b+1))^14 := Nat.mul_le_mul hn (word_le hp hw')
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm (b+1) 14]

/-- All table payloads and their count are representable in w magnitude bits. -/
def Bounded (w : ℕ) (xs : List ℤ) : Prop :=
  xs.length < 2^w ∧ ∀ x ∈ xs, Fits w x

private theorem one_fits {w : ℕ} (hw : 0 < w) : Fits w 1 :=
  show 1 < 2^w from one_lt_pow₀ (by decide) (by omega)

@[simp] private theorem zero_fits (w : ℕ) : Fits w 0 := by simp [Fits]

private def move (x : ℤ) : Event := ⟨.copy, x, 0⟩

private def clone (xs : List ℤ) : Trace := xs.map move

theorem copy_spec (xs : List ℤ) (w : ℕ) (h : ∀ x ∈ xs, Fits w x) :
    valid w (clone xs) ∧ (clone xs).map (Event.run w) = xs := by
  constructor
  · simpa [valid, clone, move, Op.ok] using h
  · simp [clone, Event.run, move, Op.eval, Function.comp_def]

private def test (i : ℕ) : Event := ⟨.eq, i, 0⟩

private def back (i : ℕ) : Event := ⟨.sub, i, 1⟩

/-- Read at index i with default zero, replacing the entry with v if
present. Emit each opcode evaluated, including copying untouched cells.
Indexing is zero-based. -/
def access (w : ℕ) (v : ℤ) : List ℤ → ℕ → (ℤ × List ℤ) × Trace
  | [], _ => ((0, []), [move 0])
  | x :: xs, i =>
    if (test i).run w = 1 then
      let rest := clone xs
      (((move x).run w, (move v).run w :: rest.map (Event.run w)),
        test i :: move x :: move v :: rest)
    else
      let next := ((back i).run w).toNat
      let r := access w v xs next
      ((r.1.1, (move x).run w :: r.1.2), test i :: back i :: move x :: r.2)

theorem access_spec {w i : ℕ} {xs : List ℤ} {v : ℤ}
    (hw : 0 < w) (hi : i < 2^w) (hv : Fits w v) (hs : Bounded w xs) :
    (access w v xs i).1 = (xs.getD i 0, xs.set i v) ∧ valid w (access w v xs i).2 := by
  induction xs generalizing i with
  | nil => simp [access, valid, move, Op.ok]
  | cons x xs ih =>
    have hx := hs.2 x (by simp)
    have hr : Bounded w xs := ⟨by have := hs.1; simp only [List.length_cons] at this; omega,
      fun y hy => hs.2 y (by simp [hy])⟩
    have hf : Fits w (i : ℤ) := hi
    have ht : Op.eq.ok w (i : ℤ) 0 := by simp [Op.ok, hf]
    have hb : Op.sub.ok w (i : ℤ) 1 := by simp [Op.ok, hf, one_fits hw]
    have ht' : (test i).run w = if i = 0 then 1 else 0 := by
      simp [Event.run, test, Op.eval_spec ht, Op.value]
    have hb' : ((back i).run w).toNat = i - 1 := by
      simp only [Event.run, back, Op.eval_spec hb, Op.value]; omega
    cases i with
    | zero =>
      obtain ⟨hc, he⟩ := copy_spec xs w hr.2
      simp only [access, ht', ↓reduceIte, he, List.getD_cons_zero, List.set_cons_zero]
      refine ⟨rfl, ?_⟩
      simpa [valid, move, test, Op.ok, hx, hv] using hc
    | succ i =>
      obtain ⟨he, hvalid⟩ := ih (i := i) (by omega) hr
      simp only [access, ht', hb', Nat.succ_ne_zero, ↓reduceIte, zero_ne_one, Nat.add_sub_cancel,
        he, List.getD_cons_succ, List.set_cons_succ]
      refine ⟨rfl, ?_⟩
      simp only [valid, List.forall_mem_cons]
      exact ⟨ht, hb, by simp [move, Op.ok, hx], hvalid⟩

@[simp] private theorem price_cons (w : ℕ) (e : Event) (es : Trace) :
    price w (e :: es) = e.op.ticks w + price w es := rfl

private theorem three_le {w : ℕ} (hw : 0 < w) :
    3 * (8 * sweep (2*w+1)) ≤ word w := by
  have h : 2 * (w+1) ≤ (w+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold sweep word
  omega

/-- scan pays for decrementing and comparing the index as well as
copying payloads, even if the requested index is out of bounds. -/
theorem access_price (w : ℕ) (hw : 0 < w) (v : ℤ) (xs : List ℤ) (i : ℕ) :
    price w (access w v xs i).2 ≤ scan xs.length w := by
  induction xs generalizing i with
  | nil => simpa [access, price, scan, move] using Op.copy.ticks_le w
  | cons x xs ih =>
    have h := three_le hw
    have hu : price w (clone xs) ≤ xs.length * word w := by
      simpa [clone] using price_le w (clone xs)
    have hrec := ih ((back i).run w).toNat
    simp only [scan, add_mul, one_mul] at hrec
    rw [access]
    split <;> simp only [price_cons, scan, List.length_cons, add_mul, one_mul]
    · change 8 * sweep (2*w+1) + (8 * sweep (2*w+1) +
        (8 * sweep (2*w+1) + price w (clone xs))) ≤ _
      omega
    · change 8 * sweep (2*w+1) + (8 * sweep (2*w+1) +
        (8 * sweep (2*w+1) + price w (access w v xs ((back i).run w).toNat).2)) ≤ _
      omega



abbrev Key := List ℤ

private theorem lex_iff (x y : ℤ) (xs ys : Key) :
    x :: xs < y :: ys ↔ x < y ∨ x = y ∧ xs < ys := by
  constructor
  · rintro (_ | h | h)
    · exact .inl h
    · exact .inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact .rel h
    · exact .cons h

/-- Simultaneous scan computing strict lexicographic comparison and equality. -/
def cmp (w : ℕ) : Key → Key → (Bool × Bool) × Trace
  | [], [] => ((false, true), [move 0])
  | [], _ :: _ => ((true, false), [move 0])
  | _ :: _, [] => ((false, false), [move 0])
  | x :: xs, y :: ys =>
    let eq : Event := ⟨.eq, x, y⟩
    let lt : Event := ⟨.lt, x, y⟩
    let r := cmp w xs ys
    (((lt.run w == 1) || ((eq.run w == 1) && r.1.1), (eq.run w == 1) && r.1.2),
      lt :: eq :: r.2)

theorem cmp_spec (w : ℕ) (xs ys : Key)
    (hx : ∀ x ∈ xs, Fits w x) (hy : ∀ y ∈ ys, Fits w y) :
    ((cmp w xs ys).1.1 = true ↔ xs < ys) ∧
    ((cmp w xs ys).1.2 = true ↔ xs = ys) ∧ valid w (cmp w xs ys).2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [cmp, valid, move, Op.ok]
    | cons y ys =>
      have h : ([] : Key) < y :: ys := .nil
      simp [cmp, valid, move, Op.ok, h]
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h : ¬ x :: xs < [] := fun hn => by cases hn
      simp [cmp, valid, move, Op.ok, h]
    | cons y ys =>
      simp only [List.forall_mem_cons] at hx hy
      obtain ⟨hl, he, hv⟩ := ih ys hx.2 hy.2
      have a : Op.lt.ok w x y := by simp [Op.ok, hx.1, hy.1]
      have b : Op.eq.ok w x y := by simp [Op.ok, hx.1, hy.1]
      simp only [cmp, Event.run, Op.eval_spec a, Op.eval_spec b, Op.value,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hl, he, lex_iff, List.cons.injEq]
      simp only [valid, List.forall_mem_cons, a, b, true_and]
      by_cases h : x < y <;> by_cases e : x = y <;> simp [h, e] <;> exact hv

theorem cmp_price (w : ℕ) (hw : 0 < w) (xs ys : Key) :
    price w (cmp w xs ys).2 ≤ scan xs.length w := by
  have h₀ (n : ℕ) : price w [move 0] ≤ scan n w :=
    (price_le w _).trans (Nat.mul_le_mul_right _ (by simp))
  induction xs generalizing ys with
  | nil => cases ys <;> exact h₀ 0
  | cons x xs ih =>
    cases ys with
    | nil => exact h₀ _
    | cons y ys =>
      have h := three_le hw
      have hrec := ih ys
      change 8 * sweep (2*w+1) + (8 * sweep (2*w+1) + price w (cmp w xs ys).2) ≤ _
      simp only [scan, List.length_cons, add_mul, one_mul] at *
      omega

/-- A label vector, including one delimiter. -/
private def emit (xs : Key) : Trace := move 0 :: clone xs

private def stream (xs : List Key) := xs.flatMap emit

def KeyFits (w m : ℕ) (x : Key) : Prop := x.length ≤ m ∧ ∀ y ∈ x, Fits w y

private theorem emit_spec {w m : ℕ} {x : Key} (h : KeyFits w m x) :
    valid w (emit x) ∧ price w (emit x) ≤ scan m w := by
  constructor
  · exact List.forall_mem_cons.mpr ⟨by simp [move, Op.ok], (copy_spec x w h.2).1⟩
  · refine (price_le w _).trans (Nat.mul_le_mul_right _ ?_)
    simpa [emit, clone] using h.1

private theorem stream_spec {w m : ℕ} {xs : List Key} (h : ∀ x ∈ xs, KeyFits w m x) :
    valid w (stream xs) ∧ price w (stream xs) ≤ xs.length * scan m w := by
  induction xs with
  | nil => simp [stream, valid, price]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp h
    obtain ⟨hv, hp⟩ := emit_spec hx
    obtain ⟨hv', hp'⟩ := ih hxs
    change valid w (emit x ++ stream xs) ∧ price w (emit x ++ stream xs) ≤ _
    simp only [valid_append, price_append, List.length_cons, add_mul, one_mul]
    exact ⟨⟨hv, hv'⟩, by omega⟩

/-- Compare keys until the position is found, then copy the suffix.
The charged output is a fresh stream, without sharing list tails. -/
def place (w : ℕ) (x : Key) : List Key → List Key × Trace
  | [] => ([x], emit x)
  | y :: ys =>
    let c := cmp w y x
    if c.1.1 then
      let r := place w x ys
      (y :: r.1, c.2 ++ emit y ++ r.2)
    else
      (x :: y :: ys, c.2 ++ emit x ++ stream (y :: ys))

private theorem place_spec {w m : ℕ} {x : Key} (hw : 0 < w) (hx : KeyFits w m x)
    (ys : List Key) (hs : ∀ y ∈ ys, KeyFits w m y) :
    let r := place w x ys
    r.1 = ys.orderedInsert (· ≤ ·) x ∧ valid w r.2 ∧
      price w r.2 ≤ 2 * (ys.length + 1) * scan m w := by
  induction ys with
  | nil =>
    obtain ⟨hv, hp⟩ := emit_spec hx
    exact ⟨rfl, hv, by simpa [place] using hp.trans (show scan m w ≤ 2 * scan m w by omega)⟩
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hc, _, hv⟩ := cmp_spec w y x hy.2 hx.2
    have hp : price w (cmp w y x).2 ≤ scan m w :=
      (cmp_price w hw y x).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hy.1))
    dsimp only [place]
    rw [List.orderedInsert_cons]
    by_cases h : y < x
    · obtain ⟨he, hv', hp'⟩ := ih hys
      obtain ⟨hm, hh⟩ := emit_spec hy
      simp only [hc.mpr h, ↓reduceIte, ite_eq_right (not_le.mpr h), he, valid_append, price_append,
        List.length_cons, true_and]
      refine ⟨⟨⟨hv, hm⟩, hv'⟩, ?_⟩
      rw [show 2 * (ys.length + 1 + 1) * scan m w =
        2 * (ys.length + 1) * scan m w + 2 * scan m w by ring]
      omega
    · obtain ⟨hv', hp'⟩ := stream_spec hs
      obtain ⟨hm, hh⟩ := emit_spec hx
      simp only [ite_eq_right (mt hc.mp h), ite_eq_left (le_of_not_gt h), valid_append, price_append, true_and]
      refine ⟨⟨⟨hv, hm⟩, hv'⟩, ?_⟩
      rw [show 2 * ((y :: ys).length + 1) * scan m w =
        2 * ((y :: ys).length * scan m w) + 2 * scan m w by ring]
      omega

def sortKeys (w : ℕ) : List Key → List Key × Trace
  | [] => ([], [move 0])
  | x :: xs =>
    let r := sortKeys w xs
    let s := place w x r.1
    (s.1, r.2 ++ s.2)

theorem sortKeys_spec {w m : ℕ} (hw : 0 < w) (xs : List Key)
    (hs : ∀ x ∈ xs, KeyFits w m x) :
    let r := sortKeys w xs
    r.1 = xs.insertionSort (· ≤ ·) ∧ valid w r.2 ∧
      price w r.2 ≤ (xs.length + 1)^2 * scan m w := by
  induction xs with
  | nil => simpa [sortKeys, emit, clone] using (emit_spec (show KeyFits w m [] by simp [KeyFits]))
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hs
    obtain ⟨he, hv, hp⟩ := ih hxs
    have hh : ∀ y ∈ xs.insertionSort (· ≤ ·), KeyFits w m y := by simpa using hxs
    obtain ⟨he', hv', hp'⟩ := place_spec hw hx _ hh
    rw [List.length_insertionSort] at hp'
    simp only [sortKeys, he, he', List.insertionSort_cons, valid_append, price_append,
      List.length_cons, true_and]
    refine ⟨⟨hv, hv'⟩, ?_⟩
    rw [show (xs.length + 1 + 1)^2 * scan m w =
      (xs.length + 1)^2 * scan m w + 2 * (xs.length + 1) * scan m w + scan m w by ring]
    omega

/-- Search a stream, charging a full copy of each key as well as its
comparison, so that skipping unequal-length suffixes is also paid. -/
def member (w : ℕ) (x : Key) : List Key → Bool × Trace
  | [] => (false, [move 0])
  | y :: ys =>
    let c := cmp w x y
    let r := member w x ys
    (c.1.2 || r.1, c.2 ++ emit y ++ r.2)

theorem member_spec {w m : ℕ} {x : Key} (hw : 0 < w) (hx : KeyFits w m x)
    (ys : List Key) (hs : ∀ y ∈ ys, KeyFits w m y) :
    let r := member w x ys
    (r.1 = true ↔ x ∈ ys) ∧ valid w r.2 ∧
      price w r.2 ≤ (2 * ys.length + 1) * scan m w := by
  induction ys with
  | nil => simpa [member, emit, clone] using (emit_spec (show KeyFits w m [] by simp [KeyFits]))
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hr, hv, hp⟩ := ih hys
    obtain ⟨_, he, hv'⟩ := cmp_spec w x y hx.2 hy.2
    have hc : price w (cmp w x y).2 ≤ scan m w :=
      (cmp_price w hw x y).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hx.1))
    obtain ⟨hm, hh⟩ := emit_spec hy
    simp only [member, valid_append, price_append, Bool.or_eq_true, he, hr, List.mem_cons,
      List.length_cons, true_and]
    refine ⟨⟨⟨hv', hm⟩, hv⟩, ?_⟩
    rw [show (2 * (ys.length + 1) + 1) * scan m w =
      (2 * ys.length + 1) * scan m w + 2 * scan m w by ring]
    omega

def dedupKeys (w : ℕ) : List Key → List Key × Trace
  | [] => ([], [move 0])
  | x :: xs =>
    let h := member w x xs
    let r := dedupKeys w xs
    (if h.1 then r.1 else x :: r.1, emit x ++ h.2 ++ r.2)

theorem dedupKeys_spec {w m : ℕ} (hw : 0 < w) (xs : List Key)
    (hs : ∀ x ∈ xs, KeyFits w m x) :
    let r := dedupKeys w xs
    r.1 = xs.dedup ∧ valid w r.2 ∧ price w r.2 ≤ (xs.length + 1)^2 * scan m w := by
  induction xs with
  | nil => simpa [dedupKeys, emit, clone] using (emit_spec (show KeyFits w m [] by simp [KeyFits]))
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp hs
    obtain ⟨he, hv, hp⟩ := ih hxs
    obtain ⟨hr, hv', hp'⟩ := member_spec hw hx xs hxs
    obtain ⟨hm, hh⟩ := emit_spec hx
    simp only [dedupKeys, List.dedup_cons, he, hr, valid_append, price_append,
      List.length_cons]
    refine ⟨by split <;> simp_all, ⟨⟨hm, hv'⟩, hv⟩, ?_⟩
    rw [show (xs.length + 1 + 1)^2 * scan m w =
      (xs.length + 1)^2 * scan m w + (2 * xs.length + 1) * scan m w + 2 * scan m w by ring]
    omega

/-- Canonical enumeration of a finset specified by possibly repeated keys. -/
def canonical (w : ℕ) (xs : List Key) : List Key × Trace :=
  let d := dedupKeys w xs
  let s := sortKeys w d.1
  (s.1, d.2 ++ s.2)

theorem canonical_spec {w m : ℕ} (hw : 0 < w) (xs : List Key)
    (hs : ∀ x ∈ xs, KeyFits w m x) :
    let r := canonical w xs
    r.1 = xs.toFinset.sort (· ≤ ·) ∧ valid w r.2 ∧
      price w r.2 ≤ 2 * (xs.length + 1)^2 * scan m w := by
  obtain ⟨hd, hv, hp⟩ := dedupKeys_spec hw xs hs
  obtain ⟨he, hv', hp'⟩ := sortKeys_spec hw xs.dedup (by simpa using hs)
  simp only [canonical, hd, he, valid_append, price_append]
  refine ⟨?_, ⟨hv, hv'⟩, ?_⟩
  · let l := xs.dedup.insertionSort (· ≤ ·)
    have hl : l.Nodup :=
      (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
    have hh : l.toFinset = xs.toFinset := by ext x; simp [l]
    rw [← hh]
    exact ((List.toFinset_sort _ hl).2 (List.pairwise_insertionSort _ _)).symm
  · have hn := xs.dedup_sublist.length_le
    have hm : price w (sortKeys w xs.dedup).2 ≤ (xs.length + 1)^2 * scan m w :=
      hp'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _))
    rw [mul_assoc]
    omega

/-- Sorting encoded labels realizes the abstract finset order used by
enumerators. This prices the scan on already materialized keys. -/
theorem canonical_map {α : Type} [LinearOrder α] (key : α ↪ Key)
    (hk : ∀ x y, x ≤ y ↔ key x ≤ key y) {w m : ℕ} (hw : 0 < w) (xs : List α)
    (hs : ∀ x ∈ xs, KeyFits w m (key x)) :
    let r := canonical w (xs.map key)
    r.1 = (xs.toFinset.sort (· ≤ ·)).map key ∧ valid w r.2 ∧
      price w r.2 ≤ 2 * (xs.length + 1)^2 * scan m w := by
  have he : (xs.map key).toFinset = xs.toFinset.map key := by
    ext x
    simp
  obtain ⟨hr, hv, hp⟩ := canonical_spec hw (xs.map key) (List.forall_mem_map.mpr hs)
  rw [he] at hr
  rw [List.length_map] at hp
  exact ⟨hr.trans (Finset.map_sort _ _ _ _ (fun x _ y _ => hk x y)).symm, hv, hp⟩

/-! Straight-line DAGs of scalar computations. Wire zero is the most
recent result. Initial words, including literals, are explicit inputs.
Each dependency is charged a table lookup. This is sufficient for
straight-line portions of an algorithm; adaptive algorithms must also
pay for selection and control flow. -/

structure Gate where
  op : Op
  i : ℕ
  j : ℕ

def Gate.value (g : Gate) (xs : List ℤ) := g.op.value (xs.getD g.i 0) (xs.getD g.j 0)

def state : List Gate → List ℤ → List ℤ
  | [], xs => xs
  | g :: gs, xs => state gs (g.value xs :: xs)

def Safe (w : ℕ) : List Gate → List ℤ → Prop
  | [], xs => Bounded w xs
  | g :: gs, xs =>
    Bounded w xs ∧ g.i < xs.length ∧ g.j < xs.length ∧
      g.op.ok w (xs.getD g.i 0) (xs.getD g.j 0) ∧ Safe w gs (g.value xs :: xs)

/-- Execute each gate once. Two copies pay for decoding the opcode
and its addresses. Use only the read component of the two scans. -/
def execute (w : ℕ) : List Gate → List ℤ → List ℤ × Trace
  | [], xs => (xs, emit xs)
  | g :: gs, xs =>
    let a := access w 0 xs g.i
    let b := access w 0 xs g.j
    let e : Event := ⟨g.op, a.1.1, b.1.1⟩
    let r := execute w gs (e.run w :: xs)
    (r.1, [move g.i, move g.j] ++ a.2 ++ b.2 ++ [e] ++ r.2)

theorem state_length (gs : List Gate) (xs : List ℤ) :
    (state gs xs).length = xs.length + gs.length := by
  induction gs generalizing xs <;> simp_all [state, Nat.add_comm, Nat.add_left_comm]

theorem execute_spec {w : ℕ} {gs : List Gate} {xs : List ℤ}
    (hw : 0 < w) (h : Safe w gs xs) :
    let r := execute w gs xs
    r.1 = state gs xs ∧ Bounded w r.1 ∧ valid w r.2 ∧
      price w r.2 ≤ (5 * gs.length + 1) * scan (xs.length + gs.length) w := by
  induction gs generalizing xs with
  | nil =>
    obtain ⟨hv, hp⟩ := emit_spec (show KeyFits w xs.length xs from ⟨le_rfl, h.2⟩)
    exact ⟨rfl, h, hv, by simpa [execute] using hp⟩
  | cons g gs ih =>
    obtain ⟨hx, hi, hj, ho, hg⟩ := h
    obtain ⟨ha, hva⟩ := access_spec hw (hi.trans hx.1) (zero_fits w) hx
    obtain ⟨hb, hvb⟩ := access_spec hw (hj.trans hx.1) (zero_fits w) hx
    let e : Event := ⟨g.op, xs.getD g.i 0, xs.getD g.j 0⟩
    have he : e.run w = g.value xs := Op.eval_spec ho
    obtain ⟨hr, hf, hv, hp⟩ := ih hg
    simp only [execute, ha, hb, state]
    dsimp only [e] at he
    simp only [he, hr, true_and, valid_append, price_append]
    have hia : Fits w (g.i : ℤ) := hi.trans hx.1
    have hja : Fits w (g.j : ℤ) := hj.trans hx.1
    have hc : valid w [move (g.i : ℤ), move (g.j : ℤ)] := by
      simp [valid, move, Op.ok, hia, hja]
    have hd : valid w [e] := by simpa [valid, e] using ho
    rw [hr] at hf
    refine ⟨hf, ⟨⟨⟨⟨hc, hva⟩, hvb⟩, hd⟩, hv⟩, ?_⟩
    let n := xs.length + (g :: gs).length
    have hu : scan xs.length w ≤ scan n w := Nat.mul_le_mul_right _ (by unfold n; omega)
    have hm : word w ≤ scan n w := Nat.le_mul_of_pos_left _ (by omega)
    have hpa := (access_price w hw 0 xs g.i).trans hu
    have hpb := (access_price w hw 0 xs g.j).trans hu
    have hpc : price w [move (g.i : ℤ), move (g.j : ℤ)] ≤ 2 * scan n w :=
      (price_le w _).trans (Nat.mul_le_mul_left 2 hm)
    have hpd : price w [e] ≤ scan n w := by simpa [price] using (e.op.ticks_le w).trans hm
    rw [show (g.value xs :: xs).length + gs.length = n by simp [n]; omega] at hp
    change _ + _ + _ + price w [e] + _ ≤ (5 * (gs.length + 1) + 1) * scan n w
    rw [show (5 * (gs.length + 1) + 1) * scan n w =
      (5 * gs.length + 1) * scan n w + 5 * scan n w by ring]
    omega

/-- A polynomial number of bounded gates on a polynomial initial tape.
The bound includes dependency lookups, intermediate storage and output. -/
theorem execute_polynomial {q a b w : ℕ} {gs : List Gate} {xs : List ℤ}
    (hq : 2 ≤ q) (hw : 0 < w) (hs : Safe w gs xs) (ha : gs.length ≤ q^a)
    (hb : w ≤ q^b) (hn : xs.length ≤ q^b) :
    let r := execute w gs xs
    r.1 = state gs xs ∧
      (r.1.flatMap (encode w)).length = (xs.length + gs.length) * (w + 1) ∧
      (∀ x ∈ r.1, decode (encode w x) = x) ∧ price w r.2 ≤ q^((a+b+1)*20) := by
  obtain ⟨he, hf, _, hp⟩ := execute_spec hw hs
  refine ⟨he, by rw [tape_length, he, state_length], fun x hx => decode_encode (hf.2 x hx), ?_⟩
  let p := q^(a+b+1)
  have hqp : 2 ≤ p := hq.trans (by
    simpa [p] using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ a+b+1 by omega))
  have hw' : w ≤ p := hb.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hmem : xs.length + gs.length ≤ p := by
    have hg : gs.length ≤ q^(a+b) := ha.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hx : xs.length ≤ q^(a+b) := hn.trans (Nat.pow_le_pow_right (by omega) (by omega))
    unfold p
    rw [pow_succ]
    exact (show xs.length + gs.length ≤ q^(a+b)*2 by omega).trans (Nat.mul_le_mul_left _ hq)
  have hgs : 5 * gs.length + 1 ≤ p^4 := by
    calc
      _ ≤ 8*p := by omega
      _ ≤ p^3 * p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqp 3)
      _ = _ := (pow_succ p 3).symm
  calc
    _ ≤ (5 * gs.length + 1) * scan (xs.length + gs.length) w := hp
    _ ≤ p^4 * p^16 := Nat.mul_le_mul hgs (scan_le hqp hmem hw')
    _ = _ := by rw [← pow_add, pow_mul]

end OCT.BitWork
