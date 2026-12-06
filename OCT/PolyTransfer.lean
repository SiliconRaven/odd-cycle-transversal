import OCT.Transfer
import OCT.Minors

/-! Sections 4–6. Each transfer entry can be replaced by a polynomial
Cramer determinant. The same denominator applies to every row and column
and has value one at zero. -/

namespace OCT.Transfer

open Matrix Network Minors

variable {U P : Type} [DecidableEq U]

abbrev Input (U P : Type) := Matrix U (U ⊕ P) ℤ

def power (rev : Bool) (i : U) : U ⊕ P → ℕ
  | .inl j => if rev = true ∧ i ≠ j then 1 else 0
  | .inr _ => 0

theorem power_le (rev : Bool) (i : U) (j : U ⊕ P) : power rev i j ≤ 1 := by
  cases j <;> simp [power]
  split <;> simp

noncomputable def system (rev : Bool) (M : Input U P) : Matrix U (U ⊕ P) (Polynomial ℤ) :=
  fun i j => Polynomial.monomial (power rev i j) (M i j)

theorem system_small (rev : Bool) (M : Input U P) {b : ℕ}
    (hb : ∀ i j, |M i j| ≤ 2^b) (i : U) (j : U ⊕ P) : Small (system rev M i j) 1 b := by
  unfold system
  constructor
  · exact (Polynomial.natDegree_monomial_le _).trans (power_le rev i j)
  · intro k
    rw [Polynomial.coeff_monomial_apply]
    split
    · exact hb i j
    · simp

def replace (i : U) (p : P) (j : U) : U ⊕ P := if j = i then .inr p else .inl j

variable [Fintype U]

noncomputable def denominator (rev : Bool) (M : Input U P) : Polynomial ℤ :=
  ((system rev M).submatrix id Sum.inl).det

noncomputable def numerator (rev : Bool) (M : Input U P) (i : U) (p : P) : Polynomial ℤ :=
  ((system rev M).submatrix id (replace i p)).det

theorem numerator_small (rev : Bool) (M : Input U P) {b : ℕ}
    (hb : ∀ i j, |M i j| ≤ 2^b) (i : U) (p : P) :
    let n := Fintype.card U
    Small (numerator rev M i p) n (n * (b + n + n)) := by
  simpa only [numerator, mul_one] using
    (Small.det' ((system rev M).submatrix id (replace i p)) (fun j k => system_small rev M hb j _))

theorem numerator_bound (rev : Bool) (M : Input U P) {b L : ℕ}
    (hn : Fintype.card U ≤ L) (hb : ∀ i j, |M i j| ≤ 2^b) (i : U) (p : P) :
    Small (numerator rev M i p) L (L * (b + L + L)) :=
  (numerator_small rev M hb i p).mono hn
    (Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add_left hn b) hn))

/-- Cramer's rule for the port column p at row i. -/
theorem replace_eq {K : Type} [Field K] (M : Matrix U (U ⊕ P) K)
    (h : (M.submatrix id Sum.inl).det ≠ 0) (i : U) (p : P) :
    (M.submatrix id (replace i p)).det =
      (M.submatrix id Sum.inl).det * Paths.transfer M i p := by
  have he : M.submatrix id (replace i p) =
      (M.submatrix id Sum.inl).updateCol i (fun j => M j (.inr p)) := by
    ext j k
    by_cases h : k = i <;> simp [replace, h]
  rw [he, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr h)]
  rfl

theorem forward_map (M : Input U P) (c : U → U ⊕ P) :
    toRatFunc ((system false M).submatrix id c).det =
      algebraMap ℚ (RatFunc ℚ) ((M.map (Int.castRingHom ℚ)).submatrix id c).det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  cases h : c j <;> simp [system, power, h]

theorem reverse_map (M : Input U P) (c : U → U ⊕ P) :
    toRatFunc ((system true M).submatrix id c).det =
      ((Paths.rationalSystem (M.map (Int.castRingHom ℚ))).submatrix id c).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  cases h : c j with
  | inr p => simp [system, power, h]
  | inl k =>
    by_cases h' : i = k <;> simp [system, power, h, h', ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]

theorem reverse_unit (M : Input U P) (hm : ∀ i, M i (.inl i) ≠ 0) :
    atZero (toRatFunc (denominator true M)) = 1 := by
  apply atZero_integerUnit
  change Polynomial.evalRingHom (0 : ℤ) ((system true M).submatrix id Sum.inl).det ≠ 0
  rw [RingHom.map_det]
  have he : ((system true M).submatrix id Sum.inl).map (Polynomial.evalRingHom 0) =
      diagonal (fun i => M i (.inl i)) := by
    ext i j
    by_cases h : i = j <;> simp [system, power, h]
  rw [RingHom.mapMatrix_apply, he, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)

variable {W H : Type} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
variable {E : Vertex W H → Vertex W H → Prop}
variable {K : Finset W} {c : W → Bool} {D : Finset H}

noncomputable def polyCopies (F : Input (H ⊕ H) (Port W)) (i : H) : Port W → Polynomial ℤ :=
  numerator false F (.inr i)

noncomputable def polyOriginals (G : Input H (Port W)) : H → Port W → Polynomial ℤ :=
  numerator true G

/-- The polynomial rows test exactly the same separator. No inversion
or knowledge of the active sources or sinks is needed to form them. -/
theorem poly_tests {F : Input (H ⊕ H) (Port W)} {G : Input H (Port W)}
    (hF : Label (Network.forward E) (F.map (Int.castRingHom ℚ)))
    (hG : Label (Network.reverse E) (G.map (Int.castRingHom ℚ)))
    (s : Shape E) (can : Canonical E K c D) :
    ∀ Y ⊆ D, ∃ p q : Port W → RatFunc ℚ,
      (∀ i ∈ Y, atZero (((toRatFunc ∘ polyCopies F i) ⬝ᵥ p) *
        ((toRatFunc ∘ polyOriginals G i) ⬝ᵥ q)) = 1) ∧
      (∀ i ∉ Y, atZero (((toRatFunc ∘ polyCopies F i) ⬝ᵥ p) *
        ((toRatFunc ∘ polyOriginals G i) ⬝ᵥ q)) < 1) := by
  let A := F.map (Int.castRingHom ℚ)
  let B := G.map (Int.castRingHom ℚ)
  let a := toRatFunc (denominator false F)
  let b := toRatFunc (denominator true G)
  have hf := hF.invertible (fun _ => .inl rfl)
  have ha : atZero a = 1 := by
    rw [show a = _ from forward_map F Sum.inl]
    exact atZero_const _ hf
  have hb : atZero b = 1 := reverse_unit G (by
    intro i hi
    have hn := (hG.entry i (.inl i)).mpr (.inl rfl)
    simp [hi] at hn)
  have hg : ((Paths.rationalSystem B).submatrix id Sum.inl).det ≠ 0 := by
    rw [← reverse_map]
    intro h
    change b = 0 at h
    simp [h] at hb
  have hc (i : H) : toRatFunc ∘ polyCopies F i = a • copies A i := by
    funext j
    change toRatFunc (numerator false F (.inr i) j) =
      a * algebraMap ℚ (RatFunc ℚ) (Paths.transfer A (.inr i) j)
    rw [numerator, forward_map, replace_eq _ hf, map_mul,
      show a = _ from forward_map F Sum.inl]
  have ho (i : H) : toRatFunc ∘ polyOriginals G i = b • originals B i := by
    funext j
    change toRatFunc (numerator true G i j) =
      b * Paths.transfer (Paths.rationalSystem B) i j
    rw [numerator, reverse_map, replace_eq _ hg, show b = _ from reverse_map G Sum.inl]
  intro Y hY
  obtain ⟨p, q, hpq⟩ := tests hF hG s can Y hY
  refine ⟨p, q, ?_⟩
  simpa only [hc, ho, smul_dotProduct, smul_eq_mul, map_mul, ha, hb, one_mul] using hpq

end OCT.Transfer
