import OCT.Dense
import OCT.Minors
import OCT.Bird

/-! Bird's division-free recurrence on dense integer polynomials. Intermediate
tables and the terms of each sum are stored before they are reused. -/

namespace OCT.Determinant

open Minors
variable {n : ℕ}

abbrev Square (n : ℕ) (α : Type) := Matrix (Fin n) (Fin n) α
abbrev Poly := Polynomial ℤ
abbrev Table (n : ℕ) := Vector (Vector (List ℤ) n) n

def pack (f : Square n (List ℤ)) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def read (A : Table n) : Square n (List ℤ) :=
  fun i j => (A.get i).get j

private theorem get_ofFn {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

@[simp] theorem read_pack (f : Square n (List ℤ)) : read (pack f) = f := by
  ext i j : 1
  simp [read, pack, get_ofFn]

/-- A sum evaluates its terms once each. Products, differences and sums
are truncated at the supplied degree. -/
inductive Expr (n : ℕ)
  | input (i j : Fin n)
  | old (i j : Fin n)
  | mul (p q : Expr n)
  | sub (p q : Expr n)
  | sum (s : Finset (Fin n)) (p : Fin n → Expr n)

def Expr.run (d : ℕ) (A F : Table n) : Expr n → List ℤ
  | .input i j => read A i j
  | .old i j => read F i j
  | .mul p q => Dense.mul d (p.run d A F) (q.run d A F)
  | .sub p q => Dense.sub d (p.run d A F) (q.run d A F)
  | .sum s p =>
    let terms := Vector.ofFn fun k => (p k).run d A F
    Dense.sum d s terms.get

noncomputable def Expr.val (A F : Square n Poly) : Expr n → Poly
  | .input i j => A i j
  | .old i j => F i j
  | .mul p q => p.val A F * q.val A F
  | .sub p q => p.val A F - q.val A F
  | .sum s p => ∑ k ∈ s, (p k).val A F

/-- The predicate holds on every node, including terms computed outside
the summation set. -/
def Expr.all (P : Expr n → Prop) : Expr n → Prop
  | .input i j => P (.input i j)
  | .old i j => P (.old i j)
  | .mul p q => P (.mul p q) ∧ p.all P ∧ q.all P
  | .sub p q => P (.sub p q) ∧ p.all P ∧ q.all P
  | .sum s p => P (.sum s p) ∧ ∀ k, (p k).all P

def Rep (T : Table n) (M : Square n Poly) : Prop :=
  ∀ i j, Dense.Rep (read T i j) (M i j)

theorem Expr.correct {d : ℕ} {A F : Table n} {M N : Square n Poly}
    (hA : Rep A M) (hF : Rep F N) (e : Expr n)
    (hd : e.all (fun x => (x.val M N).natDegree ≤ d)) :
    Dense.Rep (e.run d A F) (e.val M N) := by
  induction e with
  | input i j => exact hA i j
  | old i j => exact hF i j
  | mul p q hp hq => exact (hp hd.2.1).mul (hq hd.2.2) hd.1
  | sub p q hp hq => exact (hp hd.2.1).sub (hq hd.2.2) hd.1
  | sum s p ih =>
    apply Dense.Rep.sum _ hd.1
    intro k _
    simpa only [get_ofFn] using ih k (hd.2 k)

def entry (i j : Fin n) : Expr n :=
  .sum (Finset.Ioi i) fun k =>
    .sub (.mul (.old i k) (.input k j)) (.mul (.old k k) (.input i j))

theorem entry_val (M N : Square n Poly) (i j : Fin n) :
    (entry i j).val M N = BirdDet.Spec.stepEntry M N i j := by
  simp only [entry, Expr.val, BirdDet.Spec.stepEntry, Matrix.of_apply,
    Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]
  rw [sub_eq_add_neg, add_comm]

theorem entry_degree {d f : ℕ} {M N : Square n Poly}
    (hM : ∀ i j, (M i j).natDegree ≤ d) (hN : ∀ i j, (N i j).natDegree ≤ f) (i j : Fin n) :
    (entry i j).all (fun x => (x.val M N).natDegree ≤ f+d) := by
  have mul (u v x y) : (N u v * M x y).natDegree ≤ f+d :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hN _ _) (hM _ _))
  have sub (k) : (N i k * M k j - N k k * M i j).natDegree ≤ f+d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (mul ..) (mul ..))
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => sub k), fun k => ?_⟩
  exact ⟨sub k, ⟨mul .., (hN _ _).trans (by omega), (hM _ _).trans (by omega)⟩,
    ⟨mul .., (hN _ _).trans (by omega), (hM _ _).trans (by omega)⟩⟩

def iterate (d : ℕ) (A : Table n) : ℕ → Table n
  | 0 => A
  | t+1 =>
    let prev := iterate d A t
    pack <| Matrix.of fun i j => (entry i j).run ((t+2)*d) A prev

noncomputable def spec (M : Square n Poly) (t : ℕ) := (BirdDet.Spec.stepEntry M)^[t] M

@[simp] theorem spec_step (M : Square n Poly) (t : ℕ) :
    spec M (t+1) = BirdDet.Spec.stepEntry M (spec M t) := Function.iterate_succ_apply' ..

theorem iterate_correct {d : ℕ} {A : Table n} {M : Square n Poly} (hA : Rep A M)
    (hM : ∀ i j, (M i j).natDegree ≤ d) (t : ℕ) :
    Rep (iterate d A t) (spec M t) ∧ ∀ i j, (spec M t i j).natDegree ≤ (t+1)*d := by
  induction t with
  | zero => exact ⟨hA, by simpa [spec] using hM⟩
  | succ t ih =>
    have he (i j : Fin n) : (entry i j).all
        (fun x => (x.val M (spec M t)).natDegree ≤ (t+2)*d) := by
      rw [show (t+2)*d = (t+1)*d + d by ring]
      exact entry_degree hM ih.2 i j
    rw [spec_step]
    constructor
    · intro i j
      simp only [iterate, read_pack, Matrix.of_apply, ← entry_val]
      exact (entry i j).correct hA ih.1 (he i j)
    · intro i j
      rw [← entry_val]
      exact (he i j).1

def initial (d : ℕ) (A : Square n (List ℤ)) : Table n :=
  pack <| Matrix.of fun i j => Dense.store d (Dense.get (A i j))

theorem initial_correct {d : ℕ} {A : Square n (List ℤ)} {M : Square n Poly}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, (M i j).natDegree ≤ d) :
    Rep (initial d A) M := by
  intro i j
  simp only [initial, read_pack, Matrix.of_apply]
  exact Dense.Rep.store (fun k _ => (hA i j).coeff k) (hM i j)

def detFin (d : ℕ) : {n : ℕ} → Square n (List ℤ) → List ℤ
  | 0, _ => [1]
  | k+1, A =>
    let x := read (iterate d (initial d A) k) 0 0
    if k % 2 = 0 then x else Dense.neg x

theorem rep_detFin_spec {d : ℕ} {A : Square n (List ℤ)} {M : Square n Poly}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, (M i j).natDegree ≤ d) :
    Dense.Rep (detFin d A) (BirdDet.Spec.birdDet M) := by
  cases n with
  | zero => simpa [detFin] using Dense.Rep.C 1
  | succ k =>
    have h := (iterate_correct (initial_correct hA hM) hM k).1 0 0
    rw [BirdDet.Spec.birdDetSpec_succ, neg_one_pow_eq_pow_mod_two]
    by_cases he : k % 2 = 0
    · simpa [detFin, he, spec] using h
    · have ho : k % 2 = 1 := by omega
      simpa [detFin, ho, spec] using h.neg

variable {U : Type}

def det (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List ℤ)) : List ℤ :=
  detFin d (A.submatrix ρ ρ)

theorem iterate_length (d : ℕ) (A : Square n (List ℤ)) (t : ℕ) (i j : Fin n) :
    (read (iterate d (initial d A) t) i j).length = (t+1)*d + 1 := by
  cases t with
  | zero => simp [iterate,initial]
  | succ t => simp [iterate,entry,Expr.run,Dense.sum]

theorem length_det (ρ : Fin n ≃ U) (d : ℕ) (A : Matrix U U (List ℤ)) :
    (det ρ d A).length = n*d+1 := by
  cases n with
  | zero => simp [det,detFin]
  | succ k =>
    by_cases h : k % 2 = 0 <;> simp [det,detFin,h,Dense.neg,iterate_length]

theorem rep_det [Fintype U] [DecidableEq U] (ρ : Fin n ≃ U) {d : ℕ}
    {A : Matrix U U (List ℤ)} {M : Matrix U U Poly}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, (M i j).natDegree ≤ d) :
    Dense.Rep (det ρ d A) M.det := by
  rw [← Matrix.det_submatrix_equiv_self ρ M, OCT.bird_eq_det]
  exact rep_detFin_spec (fun i j => hA (ρ i) (ρ j)) (fun i j => hM (ρ i) (ρ j))

end OCT.Determinant

