import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OCT.Rates

open Real Filter

/-! Section 9. A single computable schedule works for both SAT premises.
Real logarithms and fourth roots are only used in the analysis. -/

/-- At index `i` of the round-robin schedule use this block size. -/
def block (m i : ℕ) : ℕ := m ⌈/⌉ (2 ^ i : ℕ)

def padded (C m i : ℕ) : ℕ := C * m * 2 ^ i

theorem block_bounds {m i : ℕ} (hm : 0 < m) :
    0 < block m i ∧ block m i ≤ m ∧ m ≤ 2 ^ i * block m i ∧
      2 ^ i * block m i < m + 2 ^ i := by
  have hd : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hl : m ≤ 2 ^ i * block m i := (ceilDiv_le_iff_le_mul hd).1 le_rfl
  refine ⟨?_, (ceilDiv_le_iff_le_mul hd).2 (Nat.le_mul_of_pos_left m hd), hl, ?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hl
    omega
  · rw [block, Nat.ceilDiv_eq_add_pred_div, mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)

/-- Pad each call to one common size without monotonicity of the SAT exponent. -/
theorem padding {N m i C : ℕ} (hm : 0 < m) (h : N * block m i ≤ C * m ^ 2) :
    N ≤ padded C m i := by
  obtain ⟨hb, _, hl, _⟩ := block_bounds (i := i) hm
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ ≤ C * m ^ 2 := h
    _ = C * m * m := by ring
    _ ≤ C * m * (2 ^ i * block m i) := Nat.mul_le_mul_left _ hl
    _ = _ := by simp [padded, mul_assoc]

theorem padded_bounds {C m i : ℕ} (hC : 0 < C) (hm : 0 < m) (hi : i ≤ Nat.log 2 m) :
    m ≤ padded C m i ∧ padded C m i ≤ C * m ^ 2 := by
  unfold padded
  constructor
  · exact (Nat.le_mul_of_pos_left m hC).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_of_le_log hm.ne' hi)

/-- The two terms of the non-oracle work exponent, with natural logarithms. -/
noncomputable def overhead (m b : ℕ) : ℝ :=
  log ((m : ℝ) + 2) ^ 2 + b * log (2 * (m : ℝ) / b)

noncomputable def cost (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (m i : ℕ) : ℝ :=
  A * overhead m (block m i) + f (padded C m i)

noncomputable def scale (m : ℕ) : ℝ := sqrt (sqrt (log m))

noncomputable def satRate (n : ℕ) : ℝ := n * log (log n) / sqrt (log n)

noncomputable def octRate (m : ℕ) : ℝ := m * log (log m) / scale m

/-- Upper little-o bound, equivalent to sublinearity for nonnegative exponents. -/
def Sublinear (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ ε * n

private lemma log_small (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, log x ^ p ≤ ε * x := by
  filter_upwards [(isLittleO_pow_log_id_atTop (n := p)).bound hε,
    eventually_ge_atTop (1 : ℝ)] with x h hx
  simpa only [id_eq, norm_of_nonneg (pow_nonneg (log_nonneg hx) _),
    norm_of_nonneg (zero_le_one.trans hx)] using h

private lemma log_shift {x : ℝ} (hx : 2 ≤ x) :
    log (x + 2) ^ 2 ≤ 4 * log x ^ 2 := by
  have h := log_le_log (by linarith : 0 < x + 2) (by nlinarith : x + 2 ≤ x ^ 2)
  rw [log_pow] at h
  norm_num at h
  nlinarith [log_nonneg (by linarith : 1 ≤ x + 2)]

/-- Rounding multiplies the block-size estimate by at most four for a
dyadic denominator within a factor of two of `q`. -/
theorem rounded {m i : ℕ} {q : ℝ} (hm : 0 < m) (hi : i ≤ Nat.log 2 m)
    (hl : (2 : ℝ) ^ i ≤ q) (hu : q ≤ 2 * 2 ^ i) :
    (m : ℝ) / q ≤ block m i ∧ (block m i : ℝ) ≤ 4 * m / q := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hl
  obtain ⟨_, _, h₁, h₂⟩ := block_bounds (i := i) hm
  have h₃ := Nat.pow_le_of_le_log hm.ne' hi
  have ha : (m : ℝ) ≤ 2 ^ i * block m i := by exact_mod_cast h₁
  have hb : (2 : ℝ) ^ i * block m i ≤ m + m := by
    exact_mod_cast h₂.le.trans (Nat.add_le_add_left h₃ m)
  have hc : (0 : ℝ) ≤ block m i := by positivity
  refine ⟨(div_le_iff₀ hq).2 ?_, (le_div_iff₀ hq).2 ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hl hc]
  · linarith [mul_le_mul_of_nonneg_right hu hc]

private lemma overhead_le {m i : ℕ} {q : ℝ} (hm : 2 ≤ m) (hi : i ≤ Nat.log 2 m)
    (hl : (2 : ℝ) ^ i ≤ q) (hu : q ≤ 2 * 2 ^ i) :
    overhead m (block m i) ≤ 4 * log m ^ 2 + (4 * m / q) * log (2 * q) := by
  have hm' : 0 < m := by omega
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hb, hb', _, _⟩ := block_bounds (i := i) hm'
  obtain ⟨h₁, h₂⟩ := rounded hm' hi hl hu
  have hp : (0 : ℝ) < block m i := by exact_mod_cast hb
  have hm'' : (block m i : ℝ) ≤ m := by exact_mod_cast hb'
  have hlo : (1 : ℝ) ≤ 2 * m / block m i := (le_div_iff₀ hp).2 (by linarith)
  have hhi : (2 : ℝ) * m / block m i ≤ 2 * q :=
    (div_le_iff₀ hp).2 (by linarith [(div_le_iff₀ hq).1 h₁])
  exact add_le_add (log_shift (by exact_mod_cast hm))
    (mul_le_mul h₂ (log_le_log (by linarith) hhi) (log_nonneg hlo) (by positivity))

private lemma log_nat_small (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, log m ^ p ≤ ε * m :=
  tendsto_natCast_atTop_atTop.eventually (log_small p hε)

/-- For each precision a fixed index suffices for every large input.
The schedule itself is independent of both the precision and the SAT bound. -/
theorem qualitative {A : ℝ} {C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hf : Sublinear f) {ε : ℝ} (he : 0 < ε) :
    ∃ i : ℕ, ∀ᶠ m : ℕ in atTop, i ≤ Nat.log 2 m ∧ cost A C f m i ≤ ε * m := by
  let δ := ε / (24 * (A + 1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨i, hi⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)).eventually (log_small 1 hd)).exists
  let q : ℝ := 2 ^ i
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨i, ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hf (ε / (2 * C * q)) (by positivity))
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (2 ^ i : ℕ),
    eventually_ge_atTop n, log_nat_small 2 hd] with m hm him hnm hlog
  have hidx := Nat.le_log_of_pow_le (by decide : 1 < 2) him
  refine ⟨hidx, ?_⟩
  have hsat : f (padded C m i) ≤ ε * m / 2 := calc
    _ ≤ ε / (2 * C * q) * padded C m i :=
      hn _ (hnm.trans (padded_bounds hC (by omega) hidx).1)
    _ = _ := by
      simp only [padded, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, q]
      field_simp
  have ho : overhead m (block m i) ≤ 12 * δ * m := calc
    _ ≤ 4 * log m ^ 2 + (4 * m / q) * log (2 * q) :=
      overhead_le hm hidx le_rfl (by linarith)
    _ ≤ 4 * (δ * m) + (4 * m / q) * (δ * (2 * q)) := by
      gcongr
      change log ((2 : ℝ) ^ (i + 1)) ^ 1 ≤ δ * 2 ^ (i + 1) at hi
      rw [pow_one, pow_succ'] at hi
      exact hi
    _ = _ := by field_simp; ring
  have hcoef : A * (12 * δ) ≤ ε / 2 := calc
    _ ≤ (A + 1) * (12 * δ) := by gcongr; linarith
    _ = _ := by unfold δ; field_simp; ring
  unfold cost
  linarith [mul_le_mul_of_nonneg_left ho hA,
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) m)]

private lemma log_grows : Tendsto (fun m : ℕ => log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma large : ∀ᶠ m : ℕ in atTop,
    2 ≤ m ∧ 1 ≤ log m ∧ 1 ≤ log (log m) ∧ log m ^ 3 ≤ m := by
  filter_upwards [eventually_ge_atTop 2, log_grows.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp log_grows).eventually (eventually_ge_atTop 1),
    log_nat_small 3 (by norm_num : (0 : ℝ) < 1)] with m h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, by simpa using h₄⟩

private lemma scale_bounds {m : ℕ} (hl : 1 ≤ log m) :
    1 ≤ scale m ∧ scale m ≤ log m := by
  have h {x : ℝ} (hx : 1 ≤ x) : sqrt x ≤ x :=
    sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨one_le_sqrt.mpr (one_le_sqrt.mpr hl), (h (one_le_sqrt.mpr hl)).trans (h hl)⟩

private lemma log_scale {m : ℕ} (hl : 1 ≤ log m) :
    log (scale m) = log (log m) / 4 := by
  rw [scale, log_sqrt (sqrt_nonneg _), log_sqrt (by linarith)]
  ring

theorem octRate_sublinear : Sublinear octRate := by
  intro ε he
  have ht : Tendsto scale atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp log_grows)
  filter_upwards [large, ht.eventually (log_small 1 (by positivity : 0 < ε / 4))]
    with m hm hs
  rw [pow_one, log_scale hm.2.1] at hs
  have hp : 0 < scale m := zero_lt_one.trans_le (scale_bounds hm.2.1).1
  apply (div_le_iff₀ hp).2
  have h : log (log m) ≤ ε * scale m := by linarith
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

private lemma loglog_le {m n : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hll : 1 ≤ log (log m)) (h₁ : m ≤ n) (h₂ : n ≤ m ^ 3) :
    log (log n) ≤ 3 * log (log m) := by
  have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have h : log n ≤ 3 * log m := by
    have h' := log_le_log (by linarith : (0 : ℝ) < n)
      (show (n : ℝ) ≤ (m : ℝ) ^ 3 by exact_mod_cast h₂)
    simpa only [log_pow, Nat.cast_ofNat] using h'
  calc
    _ ≤ log (3 * log m) := log_le_log (log_pos hn) h
    _ = log 3 + log (log m) := log_mul (by norm_num) (by linarith)
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

private lemma overhead_rate {m i : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hll : 1 ≤ log (log m)) (h₃ : log m ^ 3 ≤ m) (hi : i ≤ Nat.log 2 m)
    (hlo : (2 : ℝ)^i ≤ scale m) (hhi : scale m ≤ 2 * 2^i) :
    overhead m (block m i) ≤ 12 * octRate m := by
  have hq := zero_lt_one.trans_le (scale_bounds hl).1
  have hs : log m ^ 2 ≤ octRate m := by
    apply (le_div_iff₀ hq).2
    calc
      _ ≤ log m ^ 2 * log m := mul_le_mul_of_nonneg_left (scale_bounds hl).2 (sq_nonneg _)
      _ = log m ^ 3 := by ring
      _ ≤ m := h₃
      _ ≤ (m : ℝ) * log (log m) := le_mul_of_one_le_right (by positivity) hll
  have hd : log (2 * scale m) ≤ 2 * log (log m) := by
    rw [log_mul (by norm_num) hq.ne', log_scale hl]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 4 * log m ^ 2 + (4 * m / scale m) * log (2 * scale m) :=
      overhead_le hm hi hlo hhi
    _ ≤ 4 * octRate m + (4 * m / scale m) * (2 * log (log m)) := by gcongr
    _ = _ := by unfold octRate; ring

private lemma solver_rate {m n C : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hll : 1 ≤ log (log m)) (h₁ : m ≤ n) (h₂ : n ≤ m ^ 3)
    (hn : (n : ℝ) ≤ C * (m : ℝ) * scale m) :
    satRate n ≤ 3 * C * octRate m := by
  have hq := zero_lt_one.trans_le (scale_bounds hl).1
  have hs : scale m ^ 2 = sqrt (log m) := sq_sqrt (sqrt_nonneg _)
  have hmn : log m ≤ log n :=
    log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast h₁)
  have hnl := log_nonneg (hl.trans hmn)
  have hlog := loglog_le hm hl hll h₁ h₂
  unfold satRate
  calc
    _ ≤ (C * (m : ℝ) * scale m) * (3 * log (log m)) / sqrt (log m) := by gcongr
    _ = _ := by rw [← hs, octRate]; field_simp

/-- One of the same integer block sizes realizes the fourth-root tradeoff. -/
theorem quantitative {A B : ℝ} {C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 < C) (hf : ∀ᶠ n : ℕ in atTop, f n ≤ B * satRate n) :
    ∀ᶠ m : ℕ in atTop, ∃ i ≤ Nat.log 2 m,
      (m : ℝ) / scale m ≤ block m i ∧ (block m i : ℝ) ≤ 4 * m / scale m ∧
      (padded C m i : ℝ) ≤ C * (m : ℝ) * scale m ∧
      cost A C f m i ≤ (12 * A + 3 * C * B) * octRate m := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 hf
  filter_upwards [large, eventually_ge_atTop C, eventually_ge_atTop n] with m h hCm hnm
  obtain ⟨hm, hl, hll, h₃⟩ := h
  have hm' : 0 < m := by omega
  obtain ⟨i, hlo, hhi⟩ := exists_nat_pow_near (scale_bounds hl).1 (by norm_num : (1 : ℝ) < 2)
  rw [pow_succ'] at hhi
  have him : (2 : ℝ) ^ i ≤ m := (hlo.trans (scale_bounds hl).2).trans
    (by linarith [log_le_sub_one_of_pos (by exact_mod_cast hm' : (0 : ℝ) < m)])
  have hi : i ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by exact_mod_cast him)
  obtain ⟨hb, hb'⟩ := rounded hm' hi hlo hhi.le
  have hp : (padded C m i : ℝ) ≤ C * (m : ℝ) * scale m := by
    simp only [padded, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  refine ⟨i, hi, hb, hb', hp, ?_⟩
  obtain ⟨hp₁, hp₂⟩ := padded_bounds hC hm' hi
  have hp₃ : padded C m i ≤ m ^ 3 := calc
    _ ≤ C * m ^ 2 := hp₂
    _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hCm
    _ = m ^ 3 := by ring
  have ho := overhead_rate hm hl hll h₃ hi hlo hhi.le
  have hs := solver_rate hm hl hll hp₁ hp₃ hp
  unfold cost
  linarith [mul_le_mul_of_nonneg_left ho hA, mul_le_mul_of_nonneg_left hs hB,
    hn _ (hnm.trans hp₁)]

/-- The minimum is an analytical bound. The simulation runs all indices
and need not evaluate the cost function. -/
noncomputable def best (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  max 0 ((Finset.range (Nat.log 2 (k + 1) + 1)).inf'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (cost A C f (k + 1)))

theorem best_nonneg (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (k : ℕ) : 0 ≤ best A C f k :=
  le_max_left _ _

theorem best_witness (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    ∃ i ≤ Nat.log 2 (k + 1), cost A C f (k + 1) i ≤ best A C f k := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (Nat.log 2 (k + 1) + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (cost A C f (k + 1))
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), he.ge.trans (le_max_right _ _)⟩

private lemma best_le {A : ℝ} {C : ℕ} {f : ℕ → ℝ} {k i : ℕ} {x : ℝ}
    (hi : i ≤ Nat.log 2 (k + 1)) (hx : 0 ≤ x) (h : cost A C f (k + 1) i ≤ x) :
    best A C f k ≤ x :=
  max_le hx ((Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans h)

theorem best_sublinear {A : ℝ} {C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hf : Sublinear f) : Sublinear (best A C f) := by
  intro ε he
  obtain ⟨i, hi⟩ := qualitative hA hC hf (by positivity : 0 < ε / 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_add_atTop_nat 1).eventually hi]
    with k hk h
  refine best_le h.1 (by positivity) (h.2.trans ?_)
  have hh : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith

private lemma rate_succ : ∀ᶠ k : ℕ in atTop, octRate (k + 1) ≤ 6 * octRate k := by
  filter_upwards [large] with k hk
  obtain ⟨hk, hl, hll, _⟩ := hk
  have hq := zero_lt_one.trans_le (scale_bounds hl).1
  have hkl : log k ≤ log (↑(k + 1) : ℝ) :=
    log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
  have hnn := log_nonneg (hl.trans hkl)
  have hlog := loglog_le hk hl hll (Nat.le_succ k)
    ((by nlinarith : k + 1 ≤ k ^ 2).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))
  have hscale : scale k ≤ scale (k + 1) := sqrt_le_sqrt (sqrt_le_sqrt hkl)
  have htwo : (↑(k + 1) : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
  unfold octRate
  calc
    _ ≤ (2 * (k : ℝ)) * (3 * log (log k)) / scale k := by gcongr
    _ = _ := by ring

theorem best_quantitative {A B : ℝ} {C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 < C) (hf : ∀ᶠ n : ℕ in atTop, f n ≤ B * satRate n) :
    ∀ᶠ k : ℕ in atTop, best A C f k ≤ 6 * (12 * A + 3 * C * B) * octRate k := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (quantitative hA hB hC hf),
    rate_succ, large] with k h₁ h₂ h₃
  obtain ⟨i, hi, _, _, _, h⟩ := h₁
  have hrate : 0 ≤ octRate k := by
    have := h₃.2.2.1
    unfold octRate scale
    positivity
  refine best_le hi (by positivity) (h.trans ?_)
  linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 12 * A + 3 * C * B)]

theorem Sublinear.tendsto {f : ℕ → ℝ} (hf : Sublinear f)
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) :
    Tendsto (fun n : ℕ => f n / n) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hp] with n hn
    exact ha.trans_le (div_nonneg hn (by positivity))
  · intro b hb
    filter_upwards [hf (b / 2) (by positivity), eventually_gt_atTop (0 : ℕ)] with n hn hp
    exact ((div_le_iff₀ (by exact_mod_cast hp)).2 hn).trans_lt (by linarith)

end OCT.Rates
