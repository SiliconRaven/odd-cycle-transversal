import OCT.PolyTransfer
import OCT.Determinant

/-! Executable transfer entries, using a bounded dense determinant. -/

namespace OCT.Transfer

open Network

variable {U P W H : Type} {n : ℕ} [DecidableEq U]

def denseSystem (rev : Bool) (M : Input U P) : Matrix U (U ⊕ P) (List ℤ) :=
  fun i j => Dense.store 1 (fun k => if power rev i j = k then M i j else 0)

theorem denseSystem_rep (rev : Bool) (M : Input U P) (i : U) (j : U ⊕ P) :
    Dense.Rep (denseSystem rev M i j) (system rev M i j) :=
  Dense.Rep.store (fun _ _ => Polynomial.coeff_monomial_apply.symm)
    ((Polynomial.natDegree_monomial_le _).trans (power_le rev i j))

def denseNumerator (ρ : Fin n ≃ U) (rev : Bool) (M : Input U P) (i : U) (p : P) : List ℤ :=
  Determinant.det ρ 1 ((denseSystem rev M).submatrix id (replace i p))

theorem denseNumerator_rep [Fintype U] (ρ : Fin n ≃ U) (rev : Bool)
    (M : Input U P) (i : U) (p : P) :
    Dense.Rep (denseNumerator ρ rev M i p) (numerator rev M i p) :=
  Determinant.rep_det ρ (fun j k => denseSystem_rep rev M j (replace i p k))
    (fun j k => (Polynomial.natDegree_monomial_le _).trans (power_le rev j (replace i p k)))

@[simp] theorem denseNumerator_length (ρ : Fin n ≃ U) (rev : Bool)
    (M : Input U P) (i : U) (p : P) : (denseNumerator ρ rev M i p).length = n + 1 := by
  simp [denseNumerator, Determinant.length_det]

variable [DecidableEq H]

def denseCopies (ρ : Fin n ≃ H ⊕ H) (F : Input (H ⊕ H) (Port W)) (i : H) : Port W → List ℤ :=
  denseNumerator ρ false F (.inr i)

def denseOriginals (ρ : Fin n ≃ H) (G : Input H (Port W)) : H → Port W → List ℤ :=
  denseNumerator ρ true G

end OCT.Transfer
