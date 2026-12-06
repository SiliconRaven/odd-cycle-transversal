import OCT.TapeSchoolbook
import OCT.TapeWords
import Mathlib.Data.Nat.Size

/-! Canonical sign-magnitude words for repeated integer operations. -/
namespace OCT.Stack

open BitWork (negBit signed)

def enc (z : ℤ) : Bits := negBit z :: z.natAbs.bits

@[simp] theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, value, ih, Nat.bit_val]

@[simp] theorem bits_empty (n : ℕ) : n.bits = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero]

theorem enc_injective : Function.Injective enc := by
  intro a b h
  unfold enc at h
  obtain ⟨hs, hm⟩ := List.cons.inj h
  have hv : a.natAbs = b.natAbs := by simpa using congrArg value hm
  rw [← BitWork.unpack a, ← BitWork.unpack b, hs, hv]

theorem enc_length {z : ℤ} {b : ℕ} (h : |z| ≤ 2 ^ b) : (enc z).length ≤ b + 2 := by
  have hz : z.natAbs ≤ 2 ^ b := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have := Nat.size_le_size hz
  rw [Nat.size_pow] at this
  simp only [enc, List.length_cons, Nat.size_eq_bits_len]
  omega

private theorem val_cat (a b : Bits) :
    value (a ++ b) = value a + 2^a.length * value b := by
  induction a with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append, value, ih, List.length_cons, pow_succ]; ring

namespace Trim

private def regs (a b : Bits) : Store Bool := fun i => if i then b else a

@[local simp] private theorem regs_f (a b) : regs a b false = a := rfl
@[local simp] private theorem regs_t (a b) : regs a b true = b := rfl
@[local simp] private theorem put_f (a b c) : put (regs a b) false c = regs c b := by
  funext i; cases i <;> rfl
@[local simp] private theorem put_t (a b c) : put (regs a b) true c = regs a c := by
  funext i; cases i <;> rfl
@[local simp] private theorem solo_f (a) : solo false a = regs a [] := by
  funext i; cases i <;> rfl

/-- Scan most significant bits first. Ignore zeroes while the result is empty. -/
private def insertBit : Cmd Bool :=
  .branch true .skip (.branch false .skip (.push false false) (.push false false))
    (.push false true)

private theorem insert_run (n : ℕ) (x : Bool) (xs : Bits) :
    Within insertBit (regs n.bits (x :: xs))
      (regs (2*n + x.toNat).bits (x :: xs)) 4 := by
  cases x with
  | true =>
    refine ⟨3, by decide, .branch (n := 2) ?_⟩
    simpa [pick, Nat.bit1_bits] using Exec.push (regs n.bits (true :: xs)) false true
  | false =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_bits, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      exact ⟨2, by decide, .branch (n := 1) (.branch (n := 0) (.skip _))⟩
    · refine ⟨4, le_rfl, .branch (n := 3) (.branch (n := 2) ?_)⟩
      have ne := mt (bits_empty n).mp hn
      obtain ⟨b, bs, eq⟩ := List.exists_cons_of_ne_nil ne
      simp only [Bool.toNat_false, Nat.add_zero, Nat.bit0_bits n hn, eq]
      cases b <;> simpa [pick] using Exec.push (regs (_ :: bs) (false :: xs)) false false

private def scan : Cmd Bool := .loop true (.seq insertBit (.pop true))

private theorem scan_run (xs : Bits) (n : ℕ) :
    Within scan (regs n.bits xs) (regs (value (xs.reverse ++ n.bits)).bits [])
      (6 * xs.length + 1) := by
  induction xs generalizing n with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, value_bits]
    exact ⟨1, le_rfl, .done rfl⟩
  | cons x xs ih =>
    let m := 2*n + x.toNat
    obtain ⟨k, hk, insert⟩ := insert_run n x xs
    have pop : Exec (.pop true) (regs m.bits (x :: xs)) (regs m.bits xs) 1 := by
      simpa using Exec.pop (regs m.bits (x :: xs)) true
    obtain ⟨l, hl, run⟩ := ih m
    have e : value ((x :: xs).reverse ++ n.bits) = value (xs.reverse ++ m.bits) := by
      simp [List.append_assoc, val_cat, value, m]
    rw [e]
    exact ⟨1 + (k+1) + l, by simp; omega, .more (by simp) (insert.seq pop) run⟩

theorem poly : Poly id (fun xs => (value xs).bits) := by
  apply Computes.poly (c := 11) (d := 1) (b := fun xs => 11*xs.length+2)
  · refine ⟨Bool, inferInstance, inferInstance, false, .seq (rev false true) scan, fun xs => ?_⟩
    have r := rev_run (regs xs []) (show false ≠ true by decide)
    have go := scan_run xs.reverse 0
    simp at r go
    simp only [id_eq, solo_f]
    exact (r.seq go).mono (by omega)
  · intro xs; simp; omega

end Trim

variable {X : Type} {src a b : X → Bits} {f g : X → ℤ} {p q : X → Bool}

theorem Poly.normalize (h : Poly src a) : Poly src (fun x => (value (a x)).bits) :=
  h.trans (Trim.poly.reindex a)

private theorem signed_enc (p : Bool) (n : ℕ) :
    enc (signed p n) = (if n = 0 then false else p) :: n.bits := by
  cases p <;> cases n <;> rfl

private theorem zero_test (n : ℕ) :
    n.bits.head?.isNone = decide (n = 0) := by
  by_cases h : n = 0
  · simp [h]
  · obtain ⟨b, bs, e⟩ := List.exists_cons_of_ne_nil (mt (bits_empty n).mp h)
    simp [h, e]

/-- Align two words for the ripple circuit. Padding stays local to the operation. -/
private def pad (x y : ℤ) := x.natAbs.bits ++ List.replicate y.natAbs.bits.length false

@[local simp] private theorem val_pad (x y : ℤ) : value (pad x y) = x.natAbs := by
  simp [pad, val_cat]

private theorem pad_length (x y : ℤ) : (pad x y).length = (pad y x).length := by
  simp [pad, Nat.add_comm]

private def calcBits (sub : Bool) (x y : ℤ) := ripple sub (pad x y) (pad y x) false

private def addBits (x y : ℤ) := (calcBits false x y).1 ++ [(calcBits false x y).2]

private theorem addBits_value (x y : ℤ) :
    value (addBits x y) = BitWork.plus (pad x y).length x.natAbs y.natAbs 0 := by
  have h := ripple_plus (pad x y) (pad y x) false (pad_length x y)
  have e := ripple_length false (pad x y) (pad y x) false (pad_length x y)
  simpa [addBits, calcBits, val_cat, value, e] using h

private theorem subBits_value (x y : ℤ) :
    (value (calcBits true x y).1, (calcBits true x y).2.toNat) =
      BitWork.minus (pad x y).length x.natAbs y.natAbs 0 := by
  simpa [calcBits] using ripple_minus (pad x y) (pad y x) false (pad_length x y)

private theorem add_eq (x y : ℤ) :
    (if negBit x ^^ negBit y then
      if (calcBits true x y).2 then signed (negBit y) (value (calcBits true y x).1)
      else signed (negBit x) (value (calcBits true x y).1)
    else signed (negBit x) (value (addBits x y))) = x + y := by
  have hx : BitWork.Fits (pad x y).length x := by simpa [BitWork.Fits] using value_lt (pad x y)
  have hy : BitWork.Fits (pad x y).length y := by
    rw [pad_length]
    simpa [BitWork.Fits] using value_lt (pad y x)
  rw [← BitWork.add_spec hx hy, BitWork.add, addBits_value,
    ← subBits_value x y, pad_length x y, ← subBits_value y x]
  cases negBit x <;> cases negBit y <;> cases (calcBits true x y).2 <;> rfl

theorem Poly.intSign (hf : Poly src (fun x => enc (f x))) :
    Poly src (fun x => [negBit (f x)]) := Poly.classify (fun o => o.getD false) hf

theorem Poly.intMag (hf : Poly src (fun x => enc (f x))) :
    Poly src (fun x => (f x).natAbs.bits) := hf.tail

theorem Poly.intZero (hf : Poly src (fun x => enc (f x))) :
    Poly src (fun x => [decide (f x = 0)]) := by
  simpa only [zero_test, Int.natAbs_eq_zero] using Poly.classify Option.isNone hf.intMag

theorem Poly.intIte (hp : Poly src (fun x => [p x])) (hf : Poly src (fun x => enc (f x)))
    (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc (if p x then f x else g x)) := by
  convert hp.ite hf hg using 1
  funext x; cases p x <;> rfl

private theorem polyXor (hp : Poly src (fun x => [p x])) (hq : Poly src (fun x => [q x])) :
    Poly src (fun x => [p x ^^ q x]) := by
  convert hp.ite hq.not hq using 1
  funext x; cases p x <;> cases q x <;> rfl

/-- Normalize the magnitude and remove a possible negative sign on zero. -/
theorem Poly.intSigned (hp : Poly src (fun x => [p x])) (ha : Poly src a) :
    Poly src (fun x => enc (signed (p x) (value (a x)))) := by
  have mag := ha.normalize
  have zero := Poly.classify Option.isNone mag
  have sign := zero.ite (Poly.constant src [false]) hp
  convert sign.append mag using 1
  funext x
  rw [signed_enc, zero_test]
  by_cases h : value (a x) = 0 <;> simp [h]

theorem Poly.intNeg (hf : Poly src (fun x => enc (f x))) :
    Poly src (fun x => enc (-f x)) := by
  convert hf.intSign.not.intSigned hf.intMag using 1
  funext x
  rw [value_bits]
  conv_lhs => rw [← BitWork.unpack (f x)]
  cases negBit (f x) <;> simp [signed]

private theorem polyPad (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => pad (f x) (g x)) :=
  hf.intMag.append (Poly.replicate false hg.intMag.length)

private theorem polyCalc (sub : Bool)
    (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => (calcBits sub (f x) (g x)).2 :: (calcBits sub (f x) (g x)).1) :=
  ((polyPad hf hg).pair (polyPad hg hf)).trans
    (poly_ripple sub false _ _ (fun x => pad_length (f x) (g x)))

private theorem polyFlag (sub : Bool)
    (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => [(calcBits sub (f x) (g x)).2]) :=
  Poly.classify (fun o => o.getD false) (polyCalc sub hf hg)

theorem Poly.intAdd (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc (f x + g x)) := by
  have hs : Poly src (fun x => addBits (f x) (g x)) :=
    (polyCalc false hf hg).tail.append (polyFlag false hf hg)
  have pos := hf.intSign.intSigned (polyCalc true hf hg).tail
  have neg := hg.intSign.intSigned (polyCalc true hg hf).tail
  have diff := (polyFlag true hf hg).intIte neg pos
  have h := (polyXor hf.intSign hg.intSign).intIte diff (hf.intSign.intSigned hs)
  simpa only [List.tail_cons, add_eq] using h

theorem Poly.intSub (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc (f x - g x)) := by
  simpa [sub_eq_add_neg] using hf.intAdd hg.intNeg

theorem Poly.intEq (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => [decide (f x = g x)]) := by
  simpa [sub_eq_zero] using (hf.intSub hg).intZero

private theorem sign_lt (z : ℤ) : negBit z = decide (z < 0) := by
  cases z <;> simp [negBit]

theorem Poly.intLt (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => [decide (f x < g x)]) := by
  simpa [sign_lt] using (hf.intSub hg).intSign

theorem Poly.intMul (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc (f x * g x)) := by
  have hm := (hf.intMag.pair hg.intMag).trans (poly_timesBits _ _)
  convert (polyXor hf.intSign hg.intSign).intSigned hm using 1
  funext x
  rw [timesBits_spec, value_bits, value_bits]
  conv_lhs => rw [← BitWork.unpack (f x), ← BitWork.unpack (g x)]
  cases negBit (f x) <;> cases negBit (g x) <;> simp [signed]

/-- Both results of truncated division, including Lean's totalization at zero. -/
private theorem polyQuotRem (hf : Poly src (fun x => enc (f x)))
    (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => pack (enc ((f x).tdiv (g x))) (enc ((f x).tmod (g x)))) := by
  have hm := (hf.intMag.pair hg.intMag).trans (poly_divBits _ _)
  have hq := (polyXor hf.intSign hg.intSign).intSigned hm.left
  have hr := hf.intSign.intSigned hm.right
  have h := hg.intZero.ite ((Poly.constant src (enc 0)).pair hf) (hq.pair hr)
  convert h using 1
  funext x
  by_cases hy : g x = 0
  · simp [hy]
  · have hp : 0 < value (g x).natAbs.bits := by simp [hy]
    have eq := divBits_spec (f x).natAbs.bits (g x).natAbs.bits hp
    simp only [value_bits, Prod.mk.injEq] at eq
    simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, eq.1, eq.2]
    cases f x <;> cases g x <;> rfl

theorem Poly.intTdiv (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc ((f x).tdiv (g x))) := (polyQuotRem hf hg).left

theorem Poly.intTmod (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc ((f x).tmod (g x))) := (polyQuotRem hf hg).right

private theorem sign_eq (z : ℤ) :
    (if decide (z = 0) then 0 else if negBit z then -1 else 1) = z.sign := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

/-- Euclidean quotient, with a sign correction for negative nonmultiples. -/
theorem Poly.intDiv (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc (f x / g x)) := by
  have hz := Poly.constant src (enc 0)
  have hsg := hg.intZero.intIte hz
    (hg.intSign.intIte (Poly.constant src (enc (-1))) (Poly.constant src (enc 1)))
  have hc := hf.intSign.not.or (hf.intTmod hg).intZero
  have h := (hf.intTdiv hg).intSub (hc.intIte hz hsg)
  convert h using 1
  funext x
  rw [Int.ediv_eq_tdiv, sign_eq, sign_lt]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, Int.dvd_iff_tmod_eq_zero]

theorem Poly.intMod (hf : Poly src (fun x => enc (f x))) (hg : Poly src (fun x => enc (g x))) :
    Poly src (fun x => enc (f x % g x)) := by
  simpa only [Int.emod_def] using hf.intSub (hg.intMul (hf.intDiv hg))

theorem Poly.intPowTwo {n : X → ℕ} (hn : Poly src (fun x => unary (n x))) :
    Poly src (fun x => enc (2 ^ n x)) := by
  have h := (Poly.replicate false hn).append (Poly.constant src [true])
  simpa [signed, val_cat, value] using (Poly.constant src [false]).intSigned h

theorem Poly.intNatCast {n : X → ℕ} (hn : Poly src (fun x => unary (n x))) :
    Poly src (fun x => enc (n x : ℤ)) := by
  obtain ⟨d, hd⟩ := hn.size
  apply Poly.iterate (n := n) (F := fun _ i => enc (i : ℤ)) (d := d)
  · exact hn.pair (Poly.constant src (enc 0))
  · let s := fun z : LoopIndex n => enc (z.val.2 : ℤ)
    simpa [s] using (Poly.refl s).intAdd (Poly.constant s (enc 1))
  · intro x i hi
    have h := hd x
    have e : i.bits.length ≤ i := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.lt_two_pow_self
    simp [enc, unary] at h ⊢
    omega

end OCT.Stack
