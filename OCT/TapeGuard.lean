import OCT.TapeNat
import OCT.TapeCompiler
import OCT.Preflight

/-! The guard in Adaptive.attempt is a uniform tape computation. Its
input includes unary fuel, so it is affordable to store values up to
the fuel before knowing whether this trial is allowed to run. -/
namespace OCT.Stack

variable {X : Type} {src : X → Bits} {k I c i t : X → ℕ}

private theorem block_eq (m i : ℕ) (hm : 0 < m) :
    (m + min m (2^i) - 1) / min m (2^i) = Rates.block m i := by
  by_cases h : 2^i ≤ m
  · rw [min_eq_right h, Rates.block, Nat.ceilDiv_eq_add_pred_div]
  · rw [min_eq_left (by omega : m ≤ 2^i)]
    have h₁ : Rates.block m i ≤ 1 :=
      (ceilDiv_le_iff_le_mul (Nat.pow_pos (by decide : 0 < 2))).2 (by omega)
    have h₂ := (Rates.block_bounds (i := i) hm).1
    rw [show Rates.block m i = 1 by omega]
    apply Nat.div_eq_of_lt_le <;> omega

theorem Poly.block (hk : Poly src (fun x => unary (k x))) (hi : Poly src (fun x => unary (i x))) :
    Poly src (fun x => unary (Rates.block (k x+1) (i x))) := by
  have hm := hk.succ
  have hd := hm.powCap2 hi
  exact ((hm.add hd).pred.div hd).congr (fun _ => rfl)
    (fun x => congrArg unary (block_eq _ _ (Nat.succ_pos _)))

theorem Poly.width (hc : Poly src (fun x => unary (c x))) (hk : Poly src (fun x => unary (k x))) :
    Poly src (fun x => unary (Isolation.width (c x) (k x))) :=
  hc.succ.succ.clog2.add ((Poly.constant src (unary 3)).mul hk.succ.succ.clog2)

private theorem cap_test (I k B D L P t : ℕ) :
    decide (I+k+min (t+1) B+(min (t+1) D)^2+(L+min (t+1) P)+2 ≤ t) =
      decide (I+k+B+D^2+(L+P)+2 ≤ t) := by
  by_cases h : D ≤ t+1
  · rw [min_eq_right h]
    congr 1
    apply propext
    omega
  · rw [min_eq_left (by omega : t+1 ≤ D)]
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) (t+1)
    have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) D
    congr 1
    apply propext
    omega

/-- This program can be used as a subroutine even when the five operands
are extracted from a larger encoded state. -/
theorem Poly.fastBase_le (hk : Poly src (fun x => unary (k x))) (hI : Poly src (fun x => unary (I x)))
    (hc : Poly src (fun x => unary (c x))) (hi : Poly src (fun x => unary (i x)))
    (ht : Poly src (fun x => unary (t x))) :
    Poly src (fun x => [decide (Preflight.fastBase (k x) (I x) (c x) (i x) ≤ t x)]) := by
  have hm := hk.succ
  have hb := hk.block hi
  have hu := hc.width hk
  have two := Poly.constant src (unary 2)
  have cap := ht.succ
  have hp := ((Poly.constant src (unary 13)).mul hu).mul hu.succ
  have hL := two.add (hc.mul ((hm.mul hm).mul hm))
  have hD := cap.chooseCap (two.mul hm).pred hb
  have v := (((hI.add hk).add (cap.powCap2 hb)).add (hD.mul hD)).add (hL.add (cap.powCap2 hp))
  apply ((v.add two).le ht).congr (fun _ => rfl)
  intro x
  have eq : 2*(k x+1)-1 + Rates.block (k x+1) (i x) =
      2*(k x+1) + Rates.block (k x+1) (i x)-1 := by omega
  simp only [Preflight.fastBase_eq, Resources.base, Envelope.M, Dimension.d, eq,
    ← pow_two, ← pow_succ, cap_test]

def guardInput (k I c i t : ℕ) : Bits :=
  pack (unary k) (pack (unary I) (pack (unary c) (pack (unary i) (unary t))))

open OracleMachine (Program step start motor)
open Function

/-- One finite table for all compression budgets, indices and fuels.
The emitted bit decides the guard, including the case of insufficient fuel. -/
theorem guard_machine :
    ∃ (P : Program) (d : ℕ), ∀ k I c i t : ℕ, k < I → i ≤ Nat.log 2 (k+1) →
      ∃ n ≤ (I+c+t+4)^d, Clock.First (motor P) (start P (guardInput k I c i t)) n true ∧
        ((step P)^[n] (start P (guardInput k I c i t))).emitted =
          [decide (Preflight.fastBase k I c i ≤ t)] := by
  have s := Poly.refl (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
    guardInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  unfold guardInput at s
  have h := s.left.fastBase_le s.right.left s.right.right.left s.right.right.right.left
    s.right.right.right.right
  obtain ⟨P, e, run⟩ := h.machine
  refine ⟨P, 3*e, fun k I c i t hk hi => ?_⟩
  obtain ⟨n, hn, done, out⟩ := run (k,I,c,i,t)
  let q := I+c+t+4
  have len : (guardInput k I c i t).length+2 ≤ 8*q := by
    have := Nat.log_le_self 2 (k+1)
    simp only [guardInput, pack_length, unary, List.length_replicate, q]
    omega
  have hsq : 8 ≤ q^2 := le_trans (by decide : 8 ≤ 4^2)
    (Nat.pow_le_pow_left (by unfold q; omega) _)
  have hlen : Resources.Within q 3 ((guardInput k I c i t).length+2) :=
    len.trans (Nat.mul_le_mul_right q hsq)
  exact ⟨n, hn.trans (hlen.pow e), done, out⟩

end OCT.Stack
