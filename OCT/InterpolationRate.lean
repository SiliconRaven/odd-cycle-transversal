import OCT.Premises

/-! Round the denominator of the block size to a dyadic scale. The choice
is only used in the analysis of the existing uniform schedule. -/
namespace OCT.InterpolationRate

open Filter Real
open scoped Asymptotics

noncomputable def satRate (n : ℕ) : ℝ :=
  n * log (log ((n : ℝ)+16)) ^ 2 / sqrt (log ((n : ℝ)+16))

noncomputable def unshifted (n : ℕ) : ℝ := n * log (log n) ^ 2 / sqrt (log n)

noncomputable def octRate (k : ℕ) : ℝ := Rates.octRate k * sqrt (log (log k))

def Rate (f g : ℕ → ℝ) : Prop := f =O[atTop] satRate → g =O[atTop] octRate

variable {A B : ℝ} {d C m n : ℕ} {f g : ℕ → ℝ}

theorem multiple (a : ℝ) :
    (fun n : ℕ => a * n * log (log ((n : ℝ)+16))^2 / sqrt (log ((n : ℝ)+16)))
      =O[atTop] satRate := by
  simpa only [satRate, mul_assoc, mul_div_assoc] using
    (Asymptotics.isBigO_refl satRate atTop).const_mul_left a

theorem shifted : satRate =O[atTop] unshifted := by
  apply Asymptotics.IsBigO.of_bound 9
  filter_upwards [Rates.large, eventually_ge_atTop 16] with n h hn
  obtain ⟨hm,hl,hll,_⟩ := h
  have hn3 : n+16 ≤ n^3 := (by nlinarith : n+16 ≤ n^2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have logle : log n ≤ log ((n : ℝ)+16) := log_le_log (by positivity) (by linarith)
  have llle := Rates.loglog_le hm hl hll (Nat.le_add_right n 16) hn3
  push_cast at llle
  have hp := log_nonneg (hl.trans logle)
  unfold satRate unshifted
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
  calc
    _ ≤ n * (3 * log (log n)) ^ 2 / sqrt (log n) := by gcongr
    _ = _ := by ring

private lemma upper (hf : f =O[atTop] unshifted) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, f n ≤ B * unshifted n := by
  obtain ⟨b,hb⟩ := hf.bound
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  filter_upwards [hb] with n h
  have pos : 0 ≤ unshifted n := by unfold unshifted; positivity
  rw [norm_of_nonneg pos, norm_eq_abs] at h
  exact ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)

private lemma loglog_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, log (log m) ^ 2 ≤ ε * sqrt (log m) := by
  have ht : Tendsto (fun m : ℕ => sqrt (log m)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Rates.large, ht.eventually (Rates.log_small 2 (by positivity : 0 < ε / 4))]
    with m hm h
  rw [log_sqrt (by linarith [hm.2.1])] at h
  linarith

theorem sublinear (hf : f =O[atTop] satRate) : Rates.Sublinear f := by
  obtain ⟨B,hB,bd⟩ := upper (hf.trans shifted)
  intro ε he
  filter_upwards [bd, Rates.large, loglog_small (by positivity : 0 < ε / (B+1))]
    with n h hn hp
  have hq : 0 < sqrt (log n) := sqrt_pos.mpr (by linarith [hn.2.1])
  calc
    _ ≤ B * (n * log (log n) ^ 2 / sqrt (log n)) := h
    _ ≤ (B+1) * (n * (ε / (B+1) * sqrt (log n)) / sqrt (log n)) := by gcongr; linarith
    _ = _ := by field_simp

private noncomputable def ratio (m : ℕ) := Rates.scale m / sqrt (log (log m))

private lemma index : ∀ᶠ m : ℕ in atTop, ∃ i ≤ Nat.log 2 m,
    (2 : ℝ)^i ≤ ratio m ∧ ratio m ≤ 2*2^i := by
  filter_upwards [Rates.large, loglog_small zero_lt_one] with m hm hd
  obtain ⟨hm,hl,hll,_⟩ := hm
  have hs := one_le_sqrt.mpr hll
  have hq : 1 ≤ ratio m := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact sqrt_le_sqrt (by nlinarith)
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near hq (by norm_num : (1 : ℝ) < 2)
  have hmax : (2 : ℝ)^i ≤ m := calc
    _ ≤ ratio m := lo
    _ ≤ Rates.scale m := div_le_self (sqrt_nonneg _) hs
    _ ≤ log m := (Rates.scale_bounds hl).2
    _ ≤ m := by linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m)]
  refine ⟨i,Nat.le_log_of_pow_le (by decide) (by exact_mod_cast hmax),lo,?_⟩
  simpa only [pow_succ'] using hi.le

private lemma log_sq (hl : 1 ≤ log m) (hll : 1 ≤ log (log m)) (h₃ : log m ^ 3 ≤ m) :
    log m ^ 2 ≤ octRate m := by
  have hs := Rates.scale_bounds hl
  have hq := zero_lt_one.trans_le hs.1
  have hp : 0 ≤ Rates.octRate m := by unfold Rates.octRate; positivity
  refine le_trans ?_ (le_mul_of_one_le_right hp (one_le_sqrt.mpr hll))
  apply (le_div_iff₀ hq).mpr
  calc
    _ ≤ log m ^ 2 * log m := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)
    _ = log m ^ 3 := by ring
    _ ≤ m := h₃
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hll

private lemma overhead {i : ℕ} (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hll : 1 ≤ log (log m)) (h₃ : log m ^ 3 ≤ m) (hi : i ≤ Nat.log 2 m)
    (lo : (2 : ℝ)^i ≤ ratio m) (up : ratio m ≤ 2*2^i) :
    Rates.overhead m (Rates.block m i) ≤ 12 * octRate m := by
  have hq : 0 < ratio m := lt_of_lt_of_le (by positivity) lo
  have hs := zero_lt_one.trans_le (Rates.scale_bounds hl).1
  have hd : log (2 * ratio m) ≤ 2 * log (log m) := calc
    _ ≤ log (2 * Rates.scale m) := by
      gcongr
      exact div_le_self hs.le (one_le_sqrt.mpr hll)
    _ = log 2 + log (log m) / 4 := by rw [log_mul (by norm_num) hs.ne', Rates.log_scale hl]
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsmall := log_sq hl hll h₃
  calc
    _ ≤ 4 * log m ^ 2 + (4 * m / ratio m) * log (2 * ratio m) :=
      Rates.overhead_le hm hq (Rates.rounded (by omega) hi lo up)
    _ ≤ 4 * octRate m + (4 * m / ratio m) * (2 * log (log m)) := by gcongr
    _ = _ := by unfold ratio octRate Rates.octRate; field_simp; ring

private lemma solver (hm : 2 ≤ m) (hl : 1 ≤ log m) (hll : 1 ≤ log (log m))
    (h₁ : m ≤ n) (h₂ : n ≤ m ^ 3) (hn : (n : ℝ) ≤ C * (m : ℝ) * ratio m) :
    unshifted n ≤ 9 * C * octRate m := by
  have hs := zero_lt_one.trans_le (Rates.scale_bounds hl).1
  have hll' := zero_lt_one.trans_le hll
  have hmn := log_le_log (by positivity : (0 : ℝ) < m) (Nat.cast_le.mpr h₁)
  have hnl := log_nonneg (hl.trans hmn)
  have hlog := Rates.loglog_le hm hl hll h₁ h₂
  have hr : 0 ≤ ratio m := by unfold ratio; positivity
  have he : Rates.scale m ^ 2 = sqrt (log m) := sq_sqrt (sqrt_nonneg _)
  unfold unshifted
  calc
    _ ≤ C * (m : ℝ) * ratio m * (3 * log (log m))^2 / sqrt (log m) := by gcongr
    _ = _ := by
      rw [← he, ratio, octRate, Rates.octRate]
      field_simp
      rw [sq_sqrt hll'.le]
      ring

private lemma cost (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (hf : ∀ᶠ n : ℕ in atTop, f n ≤ B * unshifted n) :
    ∀ᶠ m : ℕ in atTop, ∃ i ≤ Nat.log 2 m,
      Rates.cost A C f m i ≤ (12*A + 9*C*B) * octRate m := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp hf
  filter_upwards [Rates.large, index, eventually_ge_atTop C, eventually_ge_atTop n]
    with m hm hi hCm hnm
  obtain ⟨hm,hl,hll,h₃⟩ := hm
  obtain ⟨i,hi,lo,up⟩ := hi
  refine ⟨i,hi,?_⟩
  obtain ⟨hp₁,hp₂⟩ := Rates.padded_bounds hC (by omega) hi
  have hp₃ : Rates.padded C m i ≤ m ^ 3 := calc
    _ ≤ C * m ^ 2 := hp₂
    _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hCm
    _ = m ^ 3 := by ring
  have hp : (Rates.padded C m i : ℝ) ≤ C * (m : ℝ) * ratio m := by
    simp only [Rates.padded, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  have ho := overhead hm hl hll h₃ hi lo up
  have hs := solver hm hl hll hp₁ hp₃ hp
  unfold Rates.cost
  linarith [mul_le_mul_of_nonneg_left ho hA, mul_le_mul_of_nonneg_left hs hB,
    hn _ (hnm.trans hp₁)]

private lemma succ : ∀ᶠ k : ℕ in atTop, octRate (k+1) ≤ 12 * octRate k := by
  filter_upwards [Rates.large, Rates.rate_succ] with k hk h
  obtain ⟨hk,hl,hll,_⟩ := hk
  have hp : 0 ≤ Rates.octRate k := by unfold Rates.octRate Rates.scale; positivity
  have hh := Rates.loglog_le hk hl hll (Nat.le_succ k)
    ((by nlinarith : k+1 ≤ k^2).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))
  have hs : sqrt (log (log (↑(k+1) : ℝ))) ≤ 2 * sqrt (log (log k)) :=
    sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_sqrt (zero_le_one.trans hll)]⟩
  unfold octRate
  calc
    _ ≤ (6 * Rates.octRate k) * (2 * sqrt (log (log k))) := by gcongr
    _ = _ := by ring

theorem joint_unshifted (hA : 0 ≤ A) (hC : 0 < C) (hf : f =O[atTop] unshifted) :
    Premises.joint A d C f =O[atTop] octRate := by
  obtain ⟨B,hB,hf⟩ := upper hf
  have ha := Time.coefficient_nonneg hA d
  have hp : 0 ≤ 12 * Time.coefficient A d + 9*C*B := by positivity
  apply Premises.binary_bigO (mul_nonneg hp (by norm_num : (0:ℝ) ≤ 12))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (cost ha hB hC hf), succ, Rates.large]
    with k h hk hm
  have hr : 0 ≤ octRate k := (sq_nonneg _).trans (log_sq hm.2.1 hm.2.2.1 hm.2.2.2)
  obtain ⟨i,hi,h⟩ := h
  refine Rates.best_le hi (by positivity) (h.trans ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hk hp

theorem joint (hA : 0 ≤ A) (hC : 0 < C) (hf : f =O[atTop] satRate) :
    Premises.joint A d C f =O[atTop] octRate :=
  joint_unshifted hA hC (hf.trans shifted)

theorem Rate.scale (hr : Rate f g) (c : ℝ) : Rate f (fun k => c * g k) :=
  fun hf => (hr hf).const_mul_left c

theorem joint_scaled (hA : 0 ≤ A) (hC : 0 < C) (r : ℕ) :
    Rate f (fun k => (r:ℝ) * Premises.joint A d C f k) :=
  Rate.scale (joint hA hC) r

theorem Rate.step (hr : Rate f g) (d : ℕ) :
    Rate f (fun k => (d:ℝ) * Premises.binary (fun j : ℕ => log ((j:ℝ)+1)) k + g k) := by
  have he : ∀ᶠ k : ℕ in atTop, log ((k:ℝ)+1) ≤ 2 * octRate k := by
    filter_upwards [Rates.large] with k hk
    obtain ⟨hk,hl,hll,h₃⟩ := hk
    have hx : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := log_le_log (by positivity : 0 < (k : ℝ)+1) (by nlinarith : (k : ℝ)+1 ≤ k^2)
    rw [log_pow] at hh
    norm_num at hh
    nlinarith [log_sq hl hll h₃]
  exact fun hf => ((Premises.binary_bigO (by norm_num) he).const_mul_left (d:ℝ)).add (hr hf)

end OCT.InterpolationRate
