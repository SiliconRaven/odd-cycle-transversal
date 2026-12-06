import OCT.RegionSearch
import OCT.Resources
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OCT.Premises

open Filter Real
open scoped Asymptotics

/-! The decision procedure and the tick function are parameters of the
**external** SAT premise. They must describe the same implementation.
Uniformity here means one pair and the same exponent and polynomial for
every input. This interface alone does not verify a machine implementation. -/

/-- The SAT solver is only called on width-three formulas in which every
name occurs. At bounded width, the length including variable indices is
polynomial in the number of names and clauses. -/
structure Solver (dec : SatSearch.SAT) (ticks : RegionSearch.Cost)
    (f : ℕ → ℝ) (e : ℕ) : Prop where
  spec : SatSearch.Spec dec
  nonneg : ∀ n, 0 ≤ f n
  bound : ∀ n (F : SatSearch.Formula n), Counter.Width3 F → SatSearch.Covers F →
    ticks n F ≤ (n + F.length + 2)^e * ⌈exp (f n)⌉₊

/-- The manuscript's base-two SAT bound suffices with the same exponent. -/
theorem Solver.of_binary {dec : SatSearch.SAT} {ticks : RegionSearch.Cost}
    {f : ℕ → ℝ} {e : ℕ} (ok : SatSearch.Spec dec) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n (F : SatSearch.Formula n), Counter.Width3 F → SatSearch.Covers F →
      (ticks n F : ℝ) ≤ (n + F.length + 2 : ℝ)^e * (2 : ℝ) ^ f n) :
    Solver dec ticks f e := by
  refine ⟨ok, hf, ?_⟩
  intro n F hw hc
  have hpow : (2 : ℝ) ^ f n ≤ exp (f n) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp]
    exact mul_le_of_le_one_left (hf n) (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have he : (ticks n F : ℝ) ≤ (n + F.length + 2 : ℝ)^e * ⌈exp (f n)⌉₊ :=
    (h n F hw hc).trans (mul_le_mul_of_nonneg_left (hpow.trans (Nat.le_ceil _)) (by positivity))
  exact_mod_cast he

theorem of_limit {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => f n / n) atTop (nhds 0)) :
    Rates.Sublinear f := by
  intro ε he
  filter_upwards [(tendsto_order.mp h).2 _ he, eventually_gt_atTop (0 : ℕ)] with n hn hp
  exact (div_le_iff₀ (by exact_mod_cast hp)).mp hn.le

theorem of_bigO {f : ℕ → ℝ} (h : f =O[atTop] Rates.satRate) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, f n ≤ B * Rates.satRate n := by
  obtain ⟨b, hb⟩ := Asymptotics.isBigO_iff.mp h
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1), hb] with n hn he
  have hpos : 0 ≤ Rates.satRate n := by
    have := log_nonneg hn
    unfold Rates.satRate
    positivity
  rw [norm_of_nonneg hpos, norm_eq_abs] at he
  exact ((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)

theorem Solver.oracle {dec : SatSearch.SAT} {ticks : RegionSearch.Cost}
    {f : ℕ → ℝ} {e : ℕ} (h : Solver dec ticks f e) (n : ℕ) :
    RegionSearch.oracleBound ticks n ((n + 2)^(9 * e) * ⌈exp (f n)⌉₊) := by
  intro F hw hc hlen
  have hbase : n + F.length + 2 ≤ (n + 2)^9 := calc
    _ ≤ 128 * (n + 2)^2 := by unfold RegionSearch.clauseCap at hlen; nlinarith
    _ ≤ (n + 2)^7 * (n + 2)^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 7)
    _ = _ := (pow_add (n+2) 7 2).symm
  rw [pow_mul]
  exact (h.bound n F hw hc).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase e))

/-- A nonnegative base-two exponent valid also at all exceptional small k. -/
noncomputable def binary (g : ℕ → ℝ) (k : ℕ) := max 0 (g k) / log 2

private lemma log_two : 0 < log 2 := log_pos (by norm_num)

theorem binary_nonneg (g : ℕ → ℝ) (k : ℕ) : 0 ≤ binary g k :=
  div_nonneg (le_max_left _ _) log_two.le

theorem exp_le_binary (g : ℕ → ℝ) (k : ℕ) : exp (g k) ≤ (2 : ℝ) ^ binary g k := by
  rw [rpow_def_of_pos (by norm_num), binary, mul_div_cancel₀ _ log_two.ne']
  exact exp_le_exp.mpr (le_max_right _ _)

theorem base_two {I c k : ℕ} {g : ℕ → ℝ} {w : ℝ}
    (h : w ≤ (I + 2 : ℝ)^c * exp (g k)) :
    w ≤ (I + 2 : ℝ)^c * (2 : ℝ) ^ binary g k :=
  h.trans (mul_le_mul_of_nonneg_left (exp_le_binary g k) (by positivity))

theorem binary_sublinear {g : ℕ → ℝ} (h : Rates.Sublinear g) :
    Rates.Sublinear (binary g) := by
  intro ε he
  filter_upwards [h (ε * log 2) (mul_pos he log_two)] with k hk
  apply (div_le_iff₀ log_two).mpr
  exact max_le (by positivity) (by linarith)

theorem binary_tendsto {g : ℕ → ℝ} (h : Rates.Sublinear g) :
    Tendsto (fun k => binary g k / k) atTop (nhds 0) :=
  (binary_sublinear h).tendsto (Eventually.of_forall (binary_nonneg g))

theorem binary_bigO {g r : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ k in atTop, g k ≤ A * r k) : binary g =O[atTop] r := by
  apply Asymptotics.IsBigO.of_bound (A / log 2)
  filter_upwards [h] with k hk
  rw [norm_of_nonneg (binary_nonneg _ _), norm_eq_abs, binary, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (max_le (by positivity)
    (hk.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA))) log_two.le

private lemma sublinear_of_bound {g r : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᶠ k in atTop, g k ≤ A * r k) (hr : Rates.Sublinear r) : Rates.Sublinear g := by
  intro ε he
  filter_upwards [h, hr (ε/(A+1)) (by positivity)] with k hk hl
  calc
    _ ≤ A * r k := hk
    _ ≤ A * (ε / (A + 1) * k) := mul_le_mul_of_nonneg_left hl hA
    _ ≤ (A+1) * (ε / (A + 1) * k) := by gcongr; linarith
    _ = _ := by field_simp

/-- Exponent for the schedule, defined for every k. -/
noncomputable def joint (A : ℝ) (c C : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  binary (Rates.best (Time.coefficient A c) C f)

/-- Exponent for the single computable configuration. No big-O cutoff is
needed by the program and the values at small k enter the envelope directly. -/
noncomputable def single (A : ℝ) (c C : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  binary fun k => Rates.cost (Time.coefficient A c) C f (k+1) (Rates.index (k+1))

section Classify

variable {A B : ℝ} {c C k I L : ℕ} {f : ℕ → ℝ}

theorem joint_tendsto (hA : 0 ≤ A) (hC : 0 < C) (hf : Rates.Sublinear f) :
    Tendsto (fun k => joint A c C f k / k) atTop (nhds 0) :=
  binary_tendsto (Rates.best_sublinear (Time.coefficient_nonneg hA c) hC hf)

theorem joint_budget (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n)
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2)) :
    ∃ i ≤ Nat.log 2 (k+1),
      (((Nat.log 2 (k+1) + 1) * (Time.work k I L c C f i + 1) : ℕ) : ℝ) ≤
        (I + 2 : ℝ) ^ (3*c+3) * (2 : ℝ) ^ joint A c C f k := by
  obtain ⟨i, hi, hc⟩ := Rates.best_witness (Time.coefficient A c) C f k
  refine ⟨i, hi, ?_⟩
  unfold joint
  apply base_two
  exact (Time.component_bound hA hf hL).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) (by positivity))

theorem single_budget (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n)
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2)) :
    (Time.work k I L c C f (Rates.index (k+1)) : ℝ) ≤
      (I + 2 : ℝ) ^ (3*c+3) * (2 : ℝ) ^ single A c C f k := by
  let i := Rates.index (k+1)
  have h : Time.work k I L c C f i ≤ (Nat.log 2 (k+1) + 1) * (Time.work k I L c C f i + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold single
  apply base_two
  exact (Nat.cast_le.mpr h).trans (Time.component_bound hA hf hL)

theorem single_rate (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (hr : ∀ᶠ n in atTop, f n ≤ B * Rates.satRate n) :
    single A c C f =O[atTop] Rates.octRate := by
  have ha := Time.coefficient_nonneg hA c
  exact binary_bigO (by positivity) (Rates.index_rate ha hB hC hr)

theorem single_sublinear (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (hr : ∀ᶠ n in atTop, f n ≤ B * Rates.satRate n) :
    Tendsto (fun k => single A c C f k / k) atTop (nhds 0) := by
  have ha := Time.coefficient_nonneg hA c
  exact binary_tendsto (sublinear_of_bound (by positivity)
    (Rates.index_rate ha hB hC hr) Rates.octRate_sublinear)

end Classify

/-- A polynomial in the successful fuel preserves a sublinear exponent. -/
theorem slowdown {I T p a : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (ht : (T : ℝ) ≤ (I + 2 : ℝ)^p * (2 : ℝ)^z) :
    (↑((I + T + 2)^a : ℕ) : ℝ) ≤ (I + 2 : ℝ)^((p + 2)*a) * (2 : ℝ)^((a : ℝ)*z) := by
  let x := (I + 2 : ℝ)
  have hx : 2 ≤ x := by unfold x; linarith
  have hp : 1 ≤ x ^ p := one_le_pow₀ (by linarith)
  have hb : 1 ≤ (2 : ℝ)^z := one_le_rpow (by norm_num) hz
  have y : 1 ≤ x ^ p * (2 : ℝ)^z := one_le_mul_of_one_le_of_one_le hp hb
  have hbase : (I : ℝ) + T + 2 ≤ x ^ (p+2) * (2 : ℝ)^z := calc
    _ = x + T := by unfold x; ring
    _ ≤ (x + 1) * (x ^ p * (2 : ℝ)^z) := by
      change (T : ℝ) ≤ x ^ p * (2 : ℝ)^z at ht
      linarith [le_mul_of_one_le_right (by linarith : 0 ≤ x) y]
    _ ≤ x^2 * (x ^ p * (2 : ℝ)^z) := by gcongr; nlinarith
    _ = _ := by rw [pow_add]; ring
  push_cast
  calc
    _ ≤ (x ^ (p+2) * (2 : ℝ)^z)^a := pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (a : ℝ), rpow_mul (by norm_num), rpow_natCast]

def thresholdDegree (C e : ℕ) := (Resources.varDegree C + 2) * (9 * e) + 1

theorem threshold {k I L C e i : ℕ} {f : ℕ → ℝ} (hi : i ≤ Nat.log 2 (k+1)) (hI : 0 < I) :
    let n := Rates.padded C (k+1) i
    max 1 (max (Resources.base k I L i) ((n + 2)^(9*e) * ⌈exp (f n)⌉₊)) ≤
      Time.work k I L (thresholdDegree C e) C f i := by
  let q := Resources.base k I L i
  let n := Rates.padded C (k+1) i
  let d := thresholdDegree C e
  let t := ⌈exp (f n)⌉₊
  have hq : 2 ≤ q := (Resources.base_bounds k I L i).1
  have ht : 0 < t := Nat.ceil_pos.mpr (exp_pos _)
  have h₁ : q ≤ q^d := by
    have hd : 1 ≤ d := by unfold d thresholdDegree; omega
    simpa using Nat.pow_le_pow_right (by omega : 0 < q) hd
  have h₂ : (n+2)^(9*e) ≤ q^d := by
    have hn : Resources.Within q (Resources.varDegree C) n := Resources.padded C hi
    exact (((hn.succ hq).succ hq).pow (9*e)).raise (by omega) (Nat.le_succ _)
  have h₃ : q^d * t ≤ I * q^d * t := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hI)
  have hq' := (h₁.trans (Nat.le_mul_of_pos_right _ ht)).trans h₃
  exact max_le ((by omega : 1 ≤ q).trans hq')
    (max_le hq' ((Nat.mul_le_mul_right _ h₂).trans h₃))

/-- Some integer threshold bounds the work of the restart schedule.
The exponent here is independent of the instance length I. -/
theorem restart_budget {A : ℝ} {k I L C e a : ℕ} {f : ℕ → ℝ}
    (hI : 0 < I) (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n)
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2)) :
    let d := thresholdDegree C e
    ∃ i ≤ Nat.log 2 (k+1),
      let n := Rates.padded C (k+1) i
      let t := max 1 (max (Resources.base k I L i) ((n+2)^(9*e) * ⌈exp (f n)⌉₊))
      (↑((I + t + 2)^a : ℕ) : ℝ) ≤
        (I + 2 : ℝ)^((3*d+5)*a) * (2 : ℝ)^((a : ℝ) * joint A d C f k) := by
  let d := thresholdDegree C e
  obtain ⟨i, hi, h⟩ := joint_budget (I := I) (c := d) (C := C) hA hf hL
  refine ⟨i, hi, ?_⟩
  have hd := threshold (L := L) (C := C) (e := e) (f := f) hi hI
  have hw : Time.work k I L d C f i ≤ (Nat.log 2 (k+1)+1) * (Time.work k I L d C f i + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact slowdown (p := 3*d+3) (binary_nonneg _ _) ((Nat.cast_le.mpr (hd.trans hw)).trans h)

theorem scaled_tendsto {g : ℕ → ℝ} (h : Tendsto (fun k : ℕ => g k / k) atTop (nhds 0))
    (a : ℝ) : Tendsto (fun k : ℕ => a * g k / k) atTop (nhds 0) := by
  simpa only [mul_div_assoc, mul_zero] using h.const_mul a

end OCT.Premises
