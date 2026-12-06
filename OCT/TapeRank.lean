import OCT.TapeDeterminant
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rational rank by the degree of a polynomial determinant over the integers. -/

namespace OCT.Stack

open scoped Matrix BigOperators

/-- For a symmetric rational matrix, the generalized kernel already stabilizes
at the first power. Thus the trailing degree of its characteristic polynomial
is exactly its nullity. -/
private theorem symm_degree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (h : Aᵀ = A) :
    A.charpolyRev.natDegree = A.rank := by
  let f := A.mulVecLin
  have eq2 : LinearMap.ker (f ^ 1) = LinearMap.ker (f ^ 2) := by
    rw [pow_one, pow_two]
    change LinearMap.ker A.mulVecLin = LinearMap.ker (A.mulVecLin.comp A.mulVecLin)
    rw [← Matrix.mulVecLin_mul]
    simpa only [h] using (Matrix.ker_mulVecLin_transpose_mul_self A).symm
  have eqK : Module.End.maxGenEigenspace f 0 = f.ker := by
    rw [← Module.End.iSup_genEigenspace_eq]
    simp only [Module.End.genEigenspace_nat, zero_smul, sub_zero]
    refine le_antisymm (iSup_le ?_) ?_
    · rintro (_ | k)
      · change LinearMap.ker (LinearMap.id : Module.End ℚ _) ≤ _
        simp
      · simpa [Nat.add_comm] using (Module.End.ker_pow_constant eq2 k).ge
    · simpa using le_iSup (fun k : ℕ => LinearMap.ker (f ^ k)) 1
  have ht := LinearMap.finrank_maxGenEigenspace_zero_eq f
  rw [eqK, Matrix.charpoly_mulVecLin] at ht
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at hr
  rw [← Matrix.reverse_charpoly, Polynomial.reverse_natDegree,
    Matrix.charpoly_natDegree_eq_dim, ← ht, ← hr]
  exact Nat.add_sub_cancel _ _

private theorem gram_degree {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (Aᵀ * A).charpolyRev.natDegree = (A.map (Int.cast : ℤ → ℚ)).rank := by
  let f := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  let B := Aᵀ * A
  have E : (B.map f).charpolyRev = B.charpolyRev.map f := by
    simp only [← Matrix.reverse_charpoly, Matrix.charpoly_map]
    ext k
    simp only [Polynomial.coeff_reverse, Polynomial.coeff_map,
      Polynomial.natDegree_map_eq_of_injective hf]
  have hb : B.map f = (A.map f)ᵀ * A.map f := by
    rw [show B = Aᵀ * A from rfl, Matrix.map_mul]
    rfl
  rw [← Polynomial.natDegree_map_eq_of_injective hf, ← E, hb, symm_degree _ (by simp),
    Matrix.rank_transpose_mul_self]
  rfl

variable {X : Type} {src : X → Bits} {r c : X → ℕ}
    {M : (x : X) → Matrix (Fin (r x)) (Fin (c x)) ℤ}

private theorem gramCell
    (hr : Poly src (fun x => unary (r x)))
    (hm : Poly (indexed (indexed src)) (fun z : Index₂ r c => enc (M z.1.1 z.1.2 z.2))) :
    Poly (indexed (indexed src)) (fun z : Index₂ c c =>
      enc (((M z.1.1)ᵀ * M z.1.1) z.1.2 z.2)) := by
  let R := fun z : Index₂ c c => r z.1.1
  let p := fun z : Index R => (⟨⟨z.1.1.1, z.2⟩, z.1.1.2⟩ : Index₂ r c)
  let q := fun z : Index R => (⟨⟨z.1.1.1, z.2⟩, z.1.2⟩ : Index₂ r c)
  have v := Poly.refl (indexed (indexed (indexed src)) : Index R → Bits)
  have a := v.left.left.left.pair v.right
  have b := (a.pair v.left.left.right).trans (hm.reindex p)
  have d := (a.pair v.left.right).trans (hm.reindex q)
  exact hr.underIndex.underIndex.intFinSum
    (f := fun (z : Index₂ c c) k => M z.1.1 k z.1.2 * M z.1.1 k z.2) (b.intMul d)

/-- Unary dimensions and uniformly accessible binary integer cells suffice
to compute the rational rank, including empty rectangular matrices. -/
theorem Poly.matrixRank
    (hr : Poly src (fun x => unary (r x))) (hc : Poly src (fun x => unary (c x)))
    (hm : Poly (indexed (indexed src)) (fun z : Index₂ r c => enc (M z.1.1 z.1.2 z.2))) :
    Poly src (fun x => unary ((M x).map (Int.cast : ℤ → ℚ)).rank) := by
  simp only [← gram_degree, Matrix.charpolyRev]
  apply Poly.natDegree
  apply hc.determinant
  let inp := (indexed (indexed src) : Index₂ c c → Bits)
  have hi := Poly.refl inp
  have eq := hi.left.right.beq hi.right
  have diag := eq.ite (Poly.constant inp (polyCode 1)) (Poly.constant inp (polyCode 0))
  have h : Poly inp (fun z => polyCode (if z.1.2 = z.2 then 1 else 0)) := by
    apply diag.congr (fun _ => rfl)
    intro z
    simp only [beq_iff_eq, Fin.val_inj]
    split <;> rfl
  exact h.polSub ((Poly.constant inp (polyCode Polynomial.X)).polMul (gramCell hr hm).polC)

theorem Poly.matrixRankEquiv {U V : X → Type}
    (er : (x : X) → Fin (r x) ≃ U x) (ec : (x : X) → Fin (c x) ≃ V x)
    {A : (x : X) → Matrix (U x) (V x) ℤ}
    (hr : Poly src (fun x => unary (r x))) (hc : Poly src (fun x => unary (c x)))
    (hm : Poly (indexed (indexed src)) (fun z : Index₂ r c =>
      enc (A z.1.1 (er z.1.1 z.1.2) (ec z.1.1 z.2)))) :
    Poly src (fun x => unary ((A x).map (Int.cast : ℤ → ℚ)).rank) := by
  have h := hr.matrixRank (M := fun x => (A x).submatrix (er x) (ec x)) hc hm
  exact h.congr (fun _ => rfl) fun x =>
    congrArg unary (Matrix.rank_submatrix ((A x).map (Int.cast : ℤ → ℚ)) (er x) (ec x))

end OCT.Stack
