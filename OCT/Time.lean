import OCT.Dimension
import OCT.Rates
import Mathlib.Logic.Function.Iterate

namespace OCT.Time

open Function Filter Real

/-! Section 9. A round checks the current outputs and, if necessary, advances
each computation by one transition. A tick accounts for one configuration in
one round. No convergence rate or fastest-index oracle is part of the loop. -/

section Loop

variable {σ α : Type*} (next : σ → σ) (out : σ → Option α)

def Done (xs : List σ) (n : ℕ) : Prop :=
  ∃ s ∈ xs, (out (next^[n] s)).isSome

def Stops (xs : List σ) : Prop := ∃ n, Done next out xs n

private lemma shift {xs : List σ} {n : ℕ} (h : Done next out xs (n + 1)) :
    Done next out (xs.map next) n := by
  obtain ⟨s, hs, ho⟩ := h
  exact ⟨next s, List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa only [iterate_succ_apply] using ho⟩

private lemma none_zero {xs : List σ} (h : Done next out xs 0)
    (ho : xs.findSome? out = none) : False := by
  obtain ⟨s, hs, hz⟩ := h
  simp [List.findSome?_eq_none_iff.mp ho s hs] at hz

private lemma advance {xs : List σ} (h : Stops next out xs)
    (ho : xs.findSome? out = none) : Stops next out (xs.map next) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact (none_zero next out hn ho).elim
  | succ n => exact ⟨n, shift next out hn⟩

private noncomputable def clock {xs : List σ} (h : Stops next out xs) : ℕ := by
  classical
  exact Nat.find h

private lemma clock_decreases {xs : List σ} (h : Stops next out xs)
    (ho : xs.findSome? out = none) :
    clock next out (advance next out h ho) < clock next out h := by
  classical
  have hn : Done next out xs (clock next out h) := Nat.find_spec h
  cases he : clock next out h with
  | zero => rw [he] at hn; exact (none_zero next out hn ho).elim
  | succ n =>
    rw [he] at hn
    exact Nat.lt_succ_of_le (Nat.find_min' _ (shift next out hn))

set_option wf.preprocess false in
/-- The termination measure is used in the proof only. -/
def run (xs : List σ) (h : Stops next out xs) : α × ℕ :=
  match ho : xs.findSome? out with
  | some y => (y, xs.length)
  | none =>
    let r := run (xs.map next) (advance next out h ho)
    (r.1, r.2 + xs.length)
termination_by clock next out h
decreasing_by exact clock_decreases next out h ho

/-- The answer is an observed output. The tick bound holds for any
finishing time and in particular for the fastest computation. -/
theorem run_spec {xs : List σ} (h : Stops next out xs) {n : ℕ} (hn : Done next out xs n) :
    (∃ t ≤ n, ∃ s ∈ xs, out (next^[t] s) = some (run next out xs h).1) ∧
      (run next out xs h).2 ≤ xs.length * (n + 1) := by
  induction n generalizing xs with
  | zero =>
    rw [run]
    split
    · rename_i y ho
      exact ⟨⟨0, le_rfl, List.exists_of_findSome?_eq_some ho⟩, by simp⟩
    · rename_i ho
      exact (none_zero next out hn ho).elim
  | succ n ih =>
    rw [run]
    split
    · rename_i y ho
      exact ⟨⟨0, Nat.zero_le _, List.exists_of_findSome?_eq_some ho⟩,
        Nat.le_mul_of_pos_right _ (by omega)⟩
    · rename_i ho
      obtain ⟨⟨t, ht, s, hs, hy⟩, hb⟩ :=
        ih (advance next out h ho) (shift next out hn)
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      refine ⟨⟨t + 1, by omega, s', hs', ?_⟩, ?_⟩
      · rw [iterate_succ_apply]; exact hy
      · rw [List.length_map] at hb
        exact (Nat.add_le_add_right hb _).trans_eq (Nat.mul_succ _ _).symm

end Loop

open Rates

/-- Per-configuration step budget, including at most I prefixes. -/
noncomputable def work (k I L c C : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℕ :=
  let m := k + 1
  let b := block m i
  I * (I + k + 2 ^ b + Dimension.d m b + L + 2) ^ c * ⌈exp (f (padded C m i))⌉₊

def coefficient (A : ℝ) (c : ℕ) := 1 + c * (A + 10)

theorem coefficient_nonneg {A : ℝ} (hA : 0 ≤ A) (c : ℕ) : 0 ≤ coefficient A c := by
  unfold coefficient
  positivity

private lemma resources {m b I L : ℕ} {A : ℝ} (hb : 0 < b) (hm : b ≤ m)
    (hA : 0 ≤ A) (hL : (L : ℝ) ≤ exp (A * log ((m : ℝ) + 2) ^ 2)) :
    (m : ℝ) + 1 ≤ exp (overhead m b) ∧
      (I : ℝ) + m + 2 ^ b + Dimension.d m b + L + 2 ≤
        (I + 2 : ℝ) ^ 3 * exp ((A + 10) * overhead m b) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hb.trans_le hm
  have hlog : 1 ≤ log ((m : ℝ) + 2) :=
    (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_three])
  have harg : (1 : ℝ) ≤ 2 * m / b :=
    (le_div_iff₀ (by positivity)).2 (by exact_mod_cast (by omega : 1 * b ≤ 2 * m))
  have hbase := log_nonneg harg
  have h0 : 0 ≤ (b : ℝ) * log (2 * (m : ℝ) / b) := by positivity
  have hsq : log ((m : ℝ) + 2) ^ 2 ≤ overhead m b := le_add_of_nonneg_right h0
  have hmexp : (m : ℝ) + 1 ≤ exp (overhead m b) := calc
    _ ≤ exp (log ((m : ℝ) + 2)) := by rw [exp_log (by positivity)]; linarith
    _ ≤ _ := exp_le_exp.2 (by nlinarith)
  refine ⟨hmexp, ?_⟩
  let T := exp ((A + 10) * overhead m b)
  have hp : 0 ≤ overhead m b := (sq_nonneg _).trans hsq
  have hmT : (m : ℝ) + 1 ≤ T :=
    hmexp.trans (exp_le_exp.2 (le_mul_of_one_le_left hp (by linarith)))
  have hT : 1 ≤ T := by linarith
  have hLT : (L : ℝ) ≤ T := hL.trans (exp_le_exp.2 (by gcongr; linarith))
  have ht : ((2 : ℝ) ^ b) * Dimension.d m b ≤ T := calc
    _ ≤ (((∑ j ∈ Finset.range (b + 1), Dimension.d m j) +
      2 ^ b * Dimension.d m b : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_add_left (2 ^ b * Dimension.d m b) _)
    _ ≤ exp (10 * b * log (2 * (m : ℝ) / b)) := Dimension.count hb hm
    _ ≤ T := by
      apply exp_le_exp.2
      have : (b : ℝ) * log (2 * (m : ℝ) / b) ≤ overhead m b :=
        le_add_of_nonneg_left (sq_nonneg _)
      linarith [mul_nonneg hA hp]
  have hd : (1 : ℝ) ≤ Dimension.d m b := by
    have h := Dimension.mono (hb.trans_le hm) (Nat.zero_le b)
    rw [Dimension.d_zero] at h
    exact_mod_cast h
  have hpow : 1 ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have h1 := (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Dimension.d m b) hpow).trans ht
  have h2 := (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 ^ b) hd).trans ht
  calc
    _ ≤ ((I : ℝ) + 6) * T := by
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) I) hT]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith [show (0 : ℝ) ≤ (I : ℝ)^3 by positivity]

private lemma calls {I p t : ℝ} (hI : 0 ≤ I) (hp : 1 ≤ p) (ht : 0 ≤ t) :
    I * p * ⌈exp t⌉₊ + 1 ≤ (I + 2) ^ 3 * p * exp t := by
  have he : 1 ≤ exp t := one_le_exp_iff.mpr ht
  have hc : (⌈exp t⌉₊ : ℝ) ≤ 2 * exp t := by
    linarith [Nat.ceil_lt_add_one (exp_nonneg t)]
  have h : 1 ≤ p * exp t := one_le_mul_of_one_le_of_one_le hp he
  calc
    _ ≤ I * p * (2 * exp t) + p * exp t := by gcongr
    _ = (2 * I + 1) * p * exp t := by ring
    _ ≤ _ := by gcongr; nlinarith [pow_nonneg hI 3]

theorem component_bound {A : ℝ} {k I L c C i : ℕ} {f : ℕ → ℝ}
    (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n)
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2)) :
    ((Nat.log 2 (k + 1) + 1) * (work k I L c C f i + 1) : ℕ) ≤
      (I + 2 : ℝ) ^ (3 * c + 3) * exp (cost (coefficient A c) C f (k + 1) i) := by
  let m := k + 1
  let b := block m i
  let x := overhead m b
  let t := f (padded C m i)
  let y := (I : ℝ) + k + 2 ^ b + Dimension.d m b + L + 2
  obtain ⟨hb, hm, _, _⟩ := block_bounds (i := i) (Nat.succ_pos k)
  have hL' : (L : ℝ) ≤ exp (A * log ((m : ℝ) + 2) ^ 2) := by
    rw [show (m : ℝ) + 2 = (k : ℝ) + 3 by unfold m; push_cast; ring]
    exact hL
  obtain ⟨hsize, hpoly⟩ := resources (I := I) hb hm hA hL'
  have hv : (↑(Nat.log 2 m + 1) : ℝ) ≤ exp x := calc
    _ ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (Nat.log_le_self 2 m) 1
    _ ≤ _ := hsize
  have hy : 1 ≤ y := by
    unfold y
    have : 0 ≤ (I : ℝ) + k + 2 ^ b + Dimension.d m b + L := by positivity
    linarith
  have hy' : y ≤ (I + 2 : ℝ) ^ 3 * exp ((A + 10) * x) := calc
    _ ≤ (I : ℝ) + m + 2 ^ b + Dimension.d m b + L + 2 := by unfold y; gcongr; omega
    _ ≤ _ := hpoly
  have hc : (↑(work k I L c C f i + 1) : ℝ) ≤ (I + 2 : ℝ) ^ 3 * y ^ c * exp t := by
    unfold work
    push_cast
    exact calls (Nat.cast_nonneg I) (one_le_pow₀ hy) (hf _)
  rw [Nat.cast_mul]
  calc
    _ ≤ exp x * ((I + 2 : ℝ) ^ 3 * y ^ c * exp t) :=
      mul_le_mul hv hc (by positivity) (exp_nonneg _)
    _ ≤ exp x * ((I + 2 : ℝ) ^ 3 * ((I + 2 : ℝ) ^ 3 * exp ((A + 10) * x)) ^ c * exp t) :=
      by gcongr
    _ = _ := by
      change _ = (I + 2 : ℝ) ^ (3 * c + 3) * exp (coefficient A c * x + t)
      rw [show coefficient A c * x + t = x + (c : ℝ) * ((A + 10) * x) + t by
          unfold coefficient; ring, exp_add, exp_add, exp_natCast_mul, mul_pow, pow_add, pow_mul]
      ring

/-- Enumerate all indices with a dyadic denominator at most k+1. -/
def schedule {σ : Type*} (k : ℕ) (init : ℕ → σ) : List σ :=
  (List.range (Nat.log 2 (k + 1) + 1)).map init

theorem schedule_size {σ : Type*} (k : ℕ) (init : ℕ → σ) :
    (schedule k init).length ≤ k + 2 := by
  simp only [schedule, List.length_map, List.length_range]
  exact Nat.add_le_add_right (Nat.log_le_self 2 (k + 1)) 1

/-- An explicit obligation on each underlying transition system. -/
def Finishes {σ α : Type*} (next : σ → σ) (out : σ → Option α) (init : ℕ → σ)
    (k : ℕ) (budget : ℕ → ℕ) : Prop :=
  ∀ i ≤ Nat.log 2 (k + 1), ∃ n ≤ budget i, (out (next^[n] (init i))).isSome

section Schedule

variable {σ α : Type*} {next : σ → σ} {out : σ → Option α} {init : ℕ → σ} {k : ℕ}

private lemma scheduled {i : ℕ} (hi : i ≤ Nat.log 2 (k + 1)) : init i ∈ schedule k init :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩

theorem Finishes.stops {budget : ℕ → ℕ} (h : Finishes next out init k budget) :
    Stops next out (schedule k init) := by
  obtain ⟨n, _, hn⟩ := h 0 (Nat.zero_le _)
  exact ⟨n, init 0, scheduled (Nat.zero_le _), hn⟩

/-- One uniform simulation. Neither the real-valued resource bounds nor any
index witnessing an asymptotic bound are runtime inputs. -/
theorem schedule_bound {valid : α → Prop} {A : ℝ} {I L c C : ℕ} {f : ℕ → ℝ}
    (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n)
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2))
    (hs : ∀ i ≤ Nat.log 2 (k + 1), ∀ n y, out (next^[n] (init i)) = some y → valid y)
    (h : Finishes next out init k (work k I L c C f)) :
    let result := run next out (schedule k init) h.stops
    valid result.1 ∧ (result.2 : ℝ) ≤
      (I + 2 : ℝ) ^ (3 * c + 3) * exp (best (coefficient A c) C f k) := by
  obtain ⟨i, hi, hi'⟩ := best_witness (coefficient A c) C f k
  obtain ⟨n, hn, ho⟩ := h i hi
  obtain ⟨⟨t, _, s, hmem, hy⟩, htick⟩ := run_spec next out h.stops
    (show Done next out (schedule k init) n from ⟨init i, scheduled hi, ho⟩)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
  refine ⟨hs j (Nat.le_of_lt_succ (List.mem_range.mp hj)) t _ hy, ?_⟩
  have hlen : (schedule k init).length = Nat.log 2 (k + 1) + 1 := by simp [schedule]
  rw [hlen] at htick
  calc
    _ ≤ (((Nat.log 2 (k + 1) + 1) * (work k I L c C f i + 1) : ℕ) : ℝ) := by
      exact_mod_cast htick.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 1))
    _ ≤ (I + 2 : ℝ) ^ (3 * c + 3) * exp (cost (coefficient A c) C f (k + 1) i) :=
      component_bound hA hf hL
    _ ≤ _ := by gcongr

end Schedule

/-- The exponent in `schedule_bound` divided by k converges to zero. -/
theorem qualitative {A : ℝ} {c C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hf : Sublinear f) :
    Tendsto (fun k => best (coefficient A c) C f k / k) atTop (nhds 0) :=
  (best_sublinear (coefficient_nonneg hA c) hC hf).tendsto
    (Eventually.of_forall (best_nonneg _ _ _))

theorem quantitative {A B : ℝ} {c C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 < C) (hf : ∀ᶠ n : ℕ in atTop, f n ≤ B * satRate n) :
    ∀ᶠ k : ℕ in atTop, best (coefficient A c) C f k ≤
      6 * (12 * coefficient A c + 3 * C * B) * octRate k :=
  best_quantitative (coefficient_nonneg hA c) hB hC hf

/-- A budget for the single integer-selected configuration, uniform
in input length and in every admissible isolation-list resource. -/
theorem index_budget {A B : ℝ} {c C : ℕ} {f : ℕ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 < C) (hf : ∀ n, 0 ≤ f n) (hr : ∀ᶠ n : ℕ in atTop, f n ≤ B * satRate n) :
    ∀ᶠ k : ℕ in atTop, ∀ I L : ℕ, (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2) →
      (work k I L c C f (index (k+1)) : ℝ) ≤
        (I + 2 : ℝ) ^ (3 * c + 3) * exp (6 * (12 * coefficient A c + 3 * C * B) * octRate k) := by
  filter_upwards [index_rate (coefficient_nonneg hA c) hB hC hr] with k hk
  intro I L hL
  let i := index (k+1)
  have h : work k I L c C f i ≤ (Nat.log 2 (k+1) + 1) * (work k I L c C f i + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  calc
    _ ≤ (((Nat.log 2 (k+1) + 1) * (work k I L c C f i + 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (I + 2 : ℝ) ^ (3 * c + 3) * exp (cost (coefficient A c) C f (k + 1) i) :=
      component_bound hA hf hL
    _ ≤ _ := by gcongr

end OCT.Time
