import OCT.FoldIntervals

/-! A geometric sampling variant of the matching construction of
Kopparty–Saraf and Koana–Kumabe. A matching covering the column vertices
certifies independence of their entire blocks; no matching is needed to
compute the entries. -/

namespace OCT.Fold
open Polynomial Finset Matrix

variable {n t : ℕ}

private noncomputable def factor (n t v : ℕ) : Polynomial ℚ :=
  ∏ i ∈ range (width n t), (X - C (point (v * width n t + i)))

private noncomputable def mult (c : Fin t → ℚ) : Polynomial ℚ :=
  ∑ a, C (c a) * X^a.val

private noncomputable def colPoly (n v : ℕ) (c : Fin t → ℚ) :=
  mult c * factor n t v

private theorem coeff_mult (c : Fin t → ℚ) (a : Fin t) :
    (mult c).coeff a.val = c a := by
  simp [mult, ← Fin.ext_iff]

private theorem colPoly_coeff {v : ℕ} {c : Fin t → ℚ} (h : colPoly n v c = 0)
    (a : Fin t) : c a = 0 := by
  have hf : factor n t v ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (monic_X_sub_C _).ne_zero)
  rw [← coeff_mult c a, (mul_eq_zero.mp h).resolve_right hf, coeff_zero]

private theorem degree_colPoly (v : ℕ) (c : Fin t → ℚ) (ht : 0 < t) :
    (colPoly n v c).natDegree ≤ n*(t+n)+t := by
  have hc : (mult c).natDegree ≤ t-1 := by
    apply natDegree_sum_le_of_forall_le
    exact fun a _ => (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  have hf : (factor n t v).natDegree ≤ width n t := by
    exact (natDegree_prod_le _ _).trans (by simp)
  refine natDegree_mul_le.trans ((Nat.add_le_add hc hf).trans ?_)
  unfold width
  omega

private theorem zero_colPoly (v : ℕ) (c : Fin t → ℚ) {j : ℕ} (hj : j < width n t) :
    (colPoly n v c).eval (point (v * width n t + j)) = 0 := by
  rw [colPoly, eval_mul, factor, eval_prod,
    Finset.prod_eq_zero (mem_range.mpr hj) (by simp), mul_zero]

private theorem eval_colPoly (v u h : ℕ) (c : Fin t → ℚ) :
    (colPoly n v c).eval (point (n * width n t + u * height n t + h)) =
      ∑ a, c a * (entry n t u h v a : ℚ) := by
  simp [colPoly, factor, mult, eval_finsetSum, eval_prod, point, entry, pow_mul,
    Finset.sum_mul, mul_assoc]

variable {U V : Type*} [Fintype V] (t : ℕ) (u : U ↪ Fin n) (v : V ↪ Fin n)
  (E : U → V → Prop) [DecidableRel E]

/-- A matching into the row vertices makes all column blocks independent. -/
theorem independent (f : V ↪ U) (hf : ∀ i, E (f i) i) :
    LinearIndependent ℚ ((matrix t u v E).map (Int.cast : ℤ → ℚ)).col := by
  classical
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨z,a⟩
  let g (i : V) := colPoly n (v i).val (fun a => c (i,a))
  have hr (i : U) (j : Fin (height n t)) :
      (∑ b, if E i b then g b else 0).eval
        (point (n*width n t + (u i).val * height n t + j.val)) = 0 := by
    have h := congrFun hc (i,j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type] at h
    rw [eval_finsetSum, ← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases he : E i b <;> simp [he, g, eval_colPoly, matrix]
  apply colPoly_coeff (n := n) (v := (v z).val) (c := fun a => c (z,a)) _ a
  by_contra hn
  let I := univ.filter (fun i => g i ≠ 0)
  have hz : z ∈ I := mem_filter.mpr ⟨mem_univ _, hn⟩
  let : Nonempty ↥I := ⟨⟨z,hz⟩⟩
  let incl : ↥I ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine impossible (t := t) ((incl.trans f).trans u) (incl.trans v) (g ∘ incl)
    (fun i j => E (f i.val) j.val) (fun i => hf i.val)
    (fun i => degree_colPoly _ _ (Nat.zero_lt_of_lt a.isLt))
    (fun i => (mem_filter.mp i.prop).2)
    (fun i j h => zero_colPoly _ _ h) ?_
  intro i j hj
  change (∑ b : ↥I, if E (f i.val) b.val then g b.val else 0).eval _ = 0
  let r (b : V) := if E (f i.val) b then g b else 0
  have he : (∑ b : ↥I, r b.val) = ∑ b, r b := by
    rw [← Finset.sum_subtype I (fun _ => Iff.rfl)]
    exact Finset.sum_subset (subset_univ _) (fun b _ hb => by
      have hh : g b = 0 := by simpa [I] using hb
      simp [r, hh])
  change (∑ b : ↥I, r b.val).eval _ = 0
  rw [he]
  exact hr (f i.val) ⟨j,hj⟩

/-- Lower rank estimate for a rectangular matrix with a row-covering matching. -/
theorem rank_lower [Fintype U] (f : U ↪ V) (hf : ∀ i, E i (f i)) :
    Fintype.card U * t ≤ ((matrix t u v E).map (Int.cast : ℤ → ℚ)).rank := by
  let M := (matrix t u v E).map (Int.cast : ℤ → ℚ)
  let j (x : U × Fin t) := (f x.1, x.2)
  have hi : LinearIndependent ℚ (M.submatrix id j).col :=
    independent t u (f.trans v) (fun x y => E x (f y)) (Function.Embedding.refl U) hf
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    finrank_span_range_col, Fintype.card_prod, Fintype.card_fin] at hi
  exact hi.le.trans (M.rank_submatrix_le id j)

end OCT.Fold
