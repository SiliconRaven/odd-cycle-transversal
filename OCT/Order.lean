import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Multiplicative order at zero. For a polynomial quotient, comparison
of values reduces to comparing the first nonzero coefficient indices. -/

namespace OCT

open IsDedekindDomain.HeightOneSpectrum

noncomputable abbrev atZero : Valuation (RatFunc ℚ) (WithZero (Multiplicative ℤ)) :=
  (Polynomial.idealX ℚ).valuation (RatFunc ℚ)

theorem atZero_X : atZero RatFunc.X < 1 := by
  simp [atZero]

theorem atZero_const (a : ℚ) (ha : a ≠ 0) :
    atZero (algebraMap ℚ (RatFunc ℚ) a) = 1 :=
  Valuation.IsTrivialOn.eq_one a ha

theorem atZero_poly {f : Polynomial ℚ} (hf : f ≠ 0) :
    atZero (algebraMap _ (RatFunc ℚ) f) = WithZero.exp (-(f.natTrailingDegree : ℤ)) := by
  obtain ⟨g, he, hg⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  simp only [map_zero, sub_zero, Polynomial.rootMultiplicity_eq_natTrailingDegree'] at he hg
  have hunit : atZero (algebraMap _ (RatFunc ℚ) g) = 1 := by
    rw [atZero, valuation_of_algebraMap, intValuation_eq_one_iff, Polynomial.idealX_span,
      Ideal.mem_span_singleton]
    exact hg
  nth_rw 1 [he]
  rw [map_mul, map_pow, map_mul, map_pow, hunit, mul_one, RatFunc.algebraMap_X,
    atZero, Polynomial.valuation_X_eq_neg_one, ← WithZero.exp_nsmul]
  simp

theorem atZero_fraction {f g : Polynomial ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    atZero (algebraMap _ (RatFunc ℚ) f / algebraMap _ (RatFunc ℚ) g) =
      WithZero.exp ((g.natTrailingDegree : ℤ) - f.natTrailingDegree) := by
  rw [map_div₀, atZero_poly hf, atZero_poly hg, ← WithZero.exp_sub, neg_sub_neg]

theorem atZero_unit {f : Polynomial ℚ} (he : f.eval 0 ≠ 0) :
    atZero (algebraMap _ (RatFunc ℚ) f) = 1 := by
  have hf : f ≠ 0 := fun h => he (by simp [h])
  have hd : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
  simp [atZero_poly hf, hd]

/-- Gaussian pivot choice with a common denominator only inspects numerators. -/
theorem atZero_compare {f g d : Polynomial ℚ} (hd : d ≠ 0) :
    atZero (algebraMap _ (RatFunc ℚ) f / algebraMap _ (RatFunc ℚ) d) ≤
      atZero (algebraMap _ (RatFunc ℚ) g / algebraMap _ (RatFunc ℚ) d) ↔
      f = 0 ∨ (g ≠ 0 ∧ g.natTrailingDegree ≤ f.natTrailingDegree) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · rw [atZero_fraction hf hd]
    simp [hf, hg]
  rw [atZero_fraction hf hd, atZero_fraction hg hd, WithZero.exp_le_exp]
  simp [hf, hg]
  omega

/-- Embedding the numerator polynomials used by the algorithm. -/
noncomputable def toRatFunc : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem toRatFunc_injective : Function.Injective toRatFunc :=
  (RatFunc.algebraMap_injective ℚ).comp (Polynomial.map_injective _ Int.cast_injective)

@[simp] theorem toRatFunc_C (a : ℤ) : toRatFunc (Polynomial.C a) = (a : RatFunc ℚ) := by
  simp [toRatFunc]

@[simp] theorem toRatFunc_X : toRatFunc Polynomial.X = RatFunc.X := by
  simp [toRatFunc]

theorem atZero_integerPoly {f : Polynomial ℤ} (hf : f ≠ 0) :
    atZero (toRatFunc f) = WithZero.exp (-(f.natTrailingDegree : ℤ)) := by
  have hg : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (map_ne_zero_iff (Polynomial.mapRingHom _) (Polynomial.map_injective _ Int.cast_injective)).mpr hf
  change atZero (algebraMap _ (RatFunc ℚ) (f.map (Int.castRingHom ℚ))) = _
  rw [atZero_poly hg, Polynomial.natTrailingDegree_eq_support_min' hf,
    Polynomial.natTrailingDegree_eq_support_min' hg]
  simp only [Polynomial.support_map_of_injective f (f := Int.castRingHom ℚ) Int.cast_injective]

theorem atZero_integerCompare (f g : Polynomial ℤ) :
    atZero (toRatFunc f) ≤ atZero (toRatFunc g) ↔
      f = 0 ∨ (g ≠ 0 ∧ g.natTrailingDegree ≤ f.natTrailingDegree) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [atZero_integerPoly hf, hg, hf]
  simp [hf, hg, atZero_integerPoly hf, atZero_integerPoly hg]

theorem atZero_compare_lt (p q : Polynomial ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    atZero (toRatFunc p) < atZero (toRatFunc q) ↔
      q.natTrailingDegree < p.natTrailingDegree := by
  simp [atZero_integerPoly hp, atZero_integerPoly hq]

theorem atZero_integerUnit {f : Polynomial ℤ} (he : f.eval 0 ≠ 0) :
    atZero (toRatFunc f) = 1 := by
  have hf : f ≠ 0 := fun h => he (by simp [h])
  have hd : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
  simp [atZero_integerPoly hf, hd]

end OCT
