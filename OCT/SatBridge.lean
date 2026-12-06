import OCT.NativeMachine
import OCT.SatCodec
import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeModelCount
import CslibFrontier.Computability.Complexity.FineGrained.CountingScale

/-! Discharge the qualitative SAT premise using CSLib Frontier's uniform
model counter. The little-endian count ends in a one exactly when positive.
The polynomial slowdown changes only the constant in the exponent. -/
namespace OCT.SatBridge

open OracleMachine Filter
open Cslib.Logic.PL (CNF)
open Cslib.Complexity (encCNF)
open Cslib.Encoding (encNat)

private theorem bits_pos (n : ℕ) : n.bits.reverse.headD false = true ↔ 0 < n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn, List.reverse_cons]
    by_cases h : n = 0
    · subst n
      rw [hn rfl]; simp
    have hi := ih.mpr (Nat.pos_of_ne_zero h)
    cases e : n.bits.reverse with
    | nil => simp [e] at hi
    | cons b' bs =>
      simp only [e,List.headD_cons] at hi
      simp [hi,Nat.bit]; cases b <;> simp; omega

private theorem absorb {L I c e q : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (h : L + 2 ≤ (I+2)^q) :
    (↑(c * (⌈(2 : ℝ)^z⌉₊ * (L+1)^e + 1) : ℕ) : ℝ) ≤
      (I+2 : ℝ)^(Nat.log 2 (3*c) + 1 + q*e) * (2 : ℝ)^z := by
  have hx : 1 ≤ (2 : ℝ)^z := Real.one_le_rpow (by norm_num) hz
  have hc : (⌈(2 : ℝ)^z⌉₊ : ℝ) ≤ 2 * (2 : ℝ)^z := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ)^z)]
  have hy : 1 ≤ (L+1 : ℝ)^e := one_le_pow₀ (by linarith)
  have hs : (L+1 : ℝ)^e ≤ (I+2 : ℝ)^(q*e) := by
    rw [pow_mul]
    gcongr
    exact_mod_cast show L+1 ≤ (I+2)^q by omega
  have hb : (3 : ℝ)*c ≤ (I+2 : ℝ)^(Nat.log 2 (3*c)+1) := by
    have t := Resources.Within.constant (q := I+2) (by omega) (3*c)
    unfold Resources.Within at t
    exact_mod_cast t
  push_cast
  calc
    _ ≤ c * (2 * (2 : ℝ)^z * (L+1 : ℝ)^e + 1) := by gcongr
    _ ≤ c * (3 * (2 : ℝ)^z * (L+1 : ℝ)^e) := by
      gcongr
      linarith [one_le_mul_of_one_le_of_one_le hx hy]
    _ = (3*c : ℝ) * (L+1 : ℝ)^e * (2 : ℝ)^z := by ring
    _ ≤ _ := by rw [pow_add]; gcongr

private abbrev Input := Σ n, SatSearch.Formula n

private theorem of_counter (z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n) (count : CNF ℕ → ℕ)
    (e b : ℕ) (ok : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) → count φ = φ.modelCount)
    (machine : Turing.MultiTapeTM.ComputableInO count encCNF encNat
      (fun φ => ⌈(2 : ℝ)^z φ.numVars⌉₊ * ((encCNF φ).length+1)^e)
      (fun φ => ((encCNF φ).length+1)^b)) :
    ∃ (P : Program) (d p : ℕ), SatBound P (fun n => (d : ℝ)*z n) p := by
  obtain ⟨c,⟨k,S,fin,M,run⟩,_⟩ := machine
  let _ := Fintype.ofFinite S
  let src := fun x : Input => satInput x.1 x.2
  let dst := fun x : Input => encCNF (SatCodec.toCNF x.2)
  have codec : Stack.Poly src dst := SatCodec.poly (Stack.Poly.refl src)
  obtain ⟨q,size⟩ := codec.size
  obtain ⟨P,d,solve⟩ := NativeMachine.preprocess M codec
  refine ⟨P,d,(Nat.log 2 (3*c)+1+q*e+2)*d,fun n => mul_nonneg (Nat.cast_nonneg _) (hz n),?_⟩
  intro n F
  let φ := SatCodec.toCNF F
  obtain ⟨u,hu,first⟩ := solve ⟨n,F⟩ _ _ _ (run φ)
  refine ⟨u,_,fun hw hv => ⟨first,?_,?_⟩⟩
  · change (count φ).bits.reverse.headD false = true ↔ _
    rw [bits_pos,ok φ (SatCodec.width hw),CNF.modelCount_pos_iff]
    exact SatCodec.satisfiable F
  · have dim : φ.numVars = n := SatCodec.numVars hv
    change u ≤ ((src ⟨n,F⟩).length + c*(⌈(2 : ℝ)^z φ.numVars⌉₊ * ((encCNF φ).length+1)^e+1)+2)^d at hu
    rw [dim] at hu
    have ht := absorb (c := c) (e := e) (hz n) (size ⟨n,F⟩)
    exact (Nat.cast_le.mpr hu).trans (Premises.slowdown (hz n) ht)

open Cslib.Complexity.SubexponentialSAT

/-- One fixed finite binary machine for width-three CNF on the OCT encoding.
The exponent is proportional to n·(log log (n+16))²/√log(n+16). -/
theorem exists_interpolation :
    ∃ (P : Program) (A e : ℕ), SatBound P (fun n => (A : ℝ)*interpolationScale n) e := by
  obtain ⟨count,A,e,b,ok,machine⟩ :=
    Cslib.Complexity.CountingNativeEndpoint.exists_modelCounter 3
  obtain ⟨P,d,p,h⟩ := of_counter (fun n => (A : ℝ)*interpolationScale n)
    (fun n => mul_nonneg (Nat.cast_nonneg A) (interpolationScale_nonneg n))
    count e b ok machine
  exact ⟨P,d*A,p,by simpa only [Nat.cast_mul,mul_assoc] using h⟩

/-- The sublinear rate needed by the qualitative OCT theorem. -/
theorem exists_sat :
    ∃ (P : Program) (f : ℕ → ℝ) (e : ℕ), SatBound P f e ∧
      Tendsto (fun n : ℕ => f n / n) atTop (nhds 0) := by
  obtain ⟨P,A,e,h⟩ := exists_interpolation
  exact ⟨P,_,e,h,Premises.scaled_tendsto isLittleO_interpolationScale.tendsto_div_nhds_zero A⟩

end OCT.SatBridge
