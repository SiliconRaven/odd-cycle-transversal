import OCT.AdaptiveCost

namespace OCT.Qualitative

open Filter Real
open scoped Asymptotics

/-- The quantitative SAT premise also supplies the qualitative one. -/
theorem sublinear_of_bigO {f : ℕ → ℝ} (h : f =O[atTop] Rates.satRate) :
    Rates.Sublinear f := by
  obtain ⟨B, hB, hr⟩ := Premises.of_bigO h
  have hg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  intro ε he
  filter_upwards [hr, hg.eventually (eventually_ge_atTop 1),
    Rates.octRate_sublinear (ε / (B+1)) (by positivity)] with n hn hl ho
  have hs : 1 ≤ sqrt (log n) := one_le_sqrt.mpr hl
  have hq : 0 < Rates.scale n := lt_of_lt_of_le zero_lt_one (one_le_sqrt.mpr hs)
  have hmin : Rates.scale n ≤ sqrt (log n) := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hrate : Rates.satRate n ≤ Rates.octRate n := by
    have := log_nonneg hl
    unfold Rates.satRate Rates.octRate
    gcongr
  calc
    _ ≤ B * Rates.satRate n := hn
    _ ≤ B * (ε / (B+1) * n) := mul_le_mul_of_nonneg_left (hrate.trans ho) hB
    _ ≤ (B+1) * (ε / (B+1) * n) := by gcongr; linarith
    _ = _ := by field_simp

private lemma scaled_rate {A : ℝ} {d C : ℕ} {f : ℕ → ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (h : f =O[atTop] Rates.satRate) (a : ℝ) :
    (fun k => a * Premises.joint A d C f k) =O[atTop] Rates.octRate := by
  obtain ⟨B, hB, hr⟩ := Premises.of_bigO h
  have hc := Time.coefficient_nonneg hA d
  have hj : Premises.joint A d C f =O[atTop] Rates.octRate :=
    Premises.binary_bigO (by positivity) (Rates.best_quantitative hc hB hC hr)
  exact hj.const_mul_left a

private lemma found_valid {V : Type} [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (r : Iterative.Result G Finset.univ k n) (a : Iterative.Solution V) (h : r.found = some a) :
    a.1.card ≤ k ∧ (G.induce {u | u ∉ a.1}).IsBipartite := by
  have hv := (Iterative.valid_iff_bipartite a.1).mp ⟨a.2, r.sound a h⟩
  have eq : {u | u ∈ (Finset.univ : Finset V) ∧ u ∉ a.1} = {u | u ∉ a.1} := by ext; simp
  rw [eq] at hv
  exact hv.2

/-- The uniform restart algorithm for unrestricted OCT. The SAT and
cut-cover implementations are fixed before quantifying over graphs.
The single exponent g works for all graph sizes, including small k.
Work is the structural account defined in AdaptiveCost. -/
theorem oct (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) {a : ℕ} (ht : Preprocess.Polynomial pt a)
    (dec : SatSearch.SAT) (ticks : RegionSearch.Cost) {f : ℕ → ℝ} {e : ℕ}
    (hs : Premises.Solver dec ticks f e) (lim : Fuel.Limited) (hfuel : Fuel.Spec lim dec ticks)
    (hsub : Rates.Sublinear f) :
    let ok : Adaptive.Ready lim := ⟨dec, ticks, f, e, hfuel, hs⟩
    ∃ E : ℕ, ∃ g : ℕ → ℝ,
      (∀ k, 0 ≤ g k) ∧ Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate) ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (k I : ℕ), Fintype.card V ≤ I → 1 ≤ I →
        let r := Adaptive.solve (Preprocess.wrap p) (Preprocess.covers hp) lim ok
          (Envelope.scale C) G k
        (r.found.isSome = true ↔ ∃ D : Finset V, D.card ≤ k ∧
          (G.induce {u | u ∉ D}).IsBipartite) ∧
        (∀ s, r.found = some s → s.1.card ≤ k ∧ (G.induce {u | u ∉ s.1}).IsBipartite) ∧
        (AdaptiveCost.solveWork p hp pt lim ok G k I : ℝ) ≤ (I + 2 : ℝ)^E * (2 : ℝ)^g k := by
  let ok : Adaptive.Ready lim := ⟨dec, ticks, f, e, hfuel, hs⟩
  let c := Envelope.scale C
  obtain ⟨A, hA, hM⟩ := Envelope.quasi c
  let d := Premises.thresholdDegree Solver.factor e
  let b := AdaptiveCost.exponent a + 22
  let g := fun k => (b : ℝ) * Premises.joint A d Solver.factor f k
  have hf : 0 < Solver.factor := by decide
  refine ⟨(3*d+5)*b, g, ?_, ?_, ?_, ?_⟩
  · exact fun k => mul_nonneg (Nat.cast_nonneg _) (Premises.binary_nonneg _ _)
  · exact Premises.scaled_tendsto (Premises.joint_tendsto hA hf hsub) b
  · exact fun hr => scaled_rate hA hf hr b
  · intro V _ _ G _ k I hn hI
    refine ⟨Adaptive.solve_iff _ _ _ _ _ _ _, found_valid _, ?_⟩
    obtain ⟨i, hi, hb⟩ := Premises.restart_budget (C := Solver.factor) (e := e) (a := b)
      hI hA hs.nonneg (hM k)
    have hw := AdaptiveCost.solveWork_le lim k p hp pt ok hfuel hs ht G hn hI hi le_rfl
    apply (Nat.cast_le.mpr hw).trans
    simpa only [Adaptive.deadline, Preflight.fastBase_eq] using hb

end OCT.Qualitative
