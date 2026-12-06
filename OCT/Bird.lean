module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

public theorem OCT.bird_eq_det {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = BirdDet.Spec.birdDet A :=
  BirdDet.birdDetSpec_eq_det A

