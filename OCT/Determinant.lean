import OCT.Dense
import OCT.Minors
import OCT.Bird
import OCT.BitWork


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

/-! Degree and bit growth during the executable recurrence. -/

/-- Increment per layer. Unlike general iterated multiplication, each
product has one operand from the original matrix. -/
def growth (n d b : ℕ) := b + n*d + 1 + n

theorem entry_small {d f b a : ℕ} {M N : Square n Poly}
    (hM : ∀ i j, Small (M i j) d b) (hN : ∀ i j, Small (N i j) f a)
    (h : f+d ≤ n*d) (i j : Fin n) :
    (entry i j).all (fun x => Small (x.val M N) (f+d) (a + growth n d b)) := by
  have mul (u v x y) : Small (N u v * M x y) (f+d) (a+b+(f+d)) :=
    (hN _ _).mul (hM _ _)
  have sub (k) : Small (N i k * M k j - N k k * M i j) (f+d) (a+b+(f+d)+1) :=
    (mul ..).sub (mul ..)
  have card : (Finset.Ioi i).card ≤ 2^n :=
    (by simpa using Finset.card_le_univ (Finset.Ioi i) : _ ≤ n).trans Nat.lt_two_pow_self.le
  have hs := Small.sum (Finset.Ioi i) _ card (fun k _ => sub k)
  unfold growth
  have hm (u v x y) : (Expr.mul (.old u v) (.input x y)).all
      (fun e => Small (e.val M N) (f+d) (a+(b+n*d+1+n))) :=
    ⟨(mul ..).mono le_rfl (by omega),
     (hN u v).mono (by omega) (by omega), (hM x y).mono (by omega) (by omega)⟩
  exact ⟨hs.mono le_rfl (by omega),
    fun k => ⟨(sub k).mono le_rfl (by omega), hm .., hm ..⟩⟩

theorem iterate_small {d b : ℕ} {M : Square n Poly} (hM : ∀ i j, Small (M i j) d b)
    {t : ℕ} (ht : t < n) (i j : Fin n) :
    Small (spec M t i j) ((t+1)*d) (b + t * growth n d b) := by
  induction t generalizing i j with
  | zero => simpa [spec] using hM i j
  | succ t ih =>
    have he := entry_small hM (ih (by omega)) (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right d ht) i j
    rw [spec_step, ← entry_val, Nat.succ_mul, Nat.succ_mul t (growth n d b), ← Nat.add_assoc]
    exact he.1

/-- This bounds all polynomial instructions, including multiplication
and subtraction nodes inside a single table entry. -/
theorem intermediates_small {d b : ℕ} {M : Square n Poly} (hM : ∀ i j, Small (M i j) d b)
    {t : ℕ} (ht : t+1 < n) (i j : Fin n) :
    (entry i j).all (fun e => Small (e.val M (spec M t)) ((t+2)*d)
      (b + (t+1) * growth n d b)) := by
  have hd : (t+1)*d + d ≤ n*d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d ht
  rw [show (t+2)*d = (t+1)*d+d by ring, Nat.succ_mul t (growth n d b), ← Nat.add_assoc]
  exact entry_small hM (iterate_small hM (by omega)) hd i j

private theorem Expr.all_mono {P Q : Expr n → Prop} (e : Expr n)
    (f : ∀ x, P x → Q x) (h : e.all P) : e.all Q := by
  induction e with
  | input i j => exact f _ h
  | old i j => exact f _ h
  | mul p q hp hq | sub p q hp hq => exact ⟨f _ h.1, hp h.2.1, hq h.2.2⟩
  | sum s p ih => exact ⟨f _ h.1, fun k => ih k (h.2 k)⟩

private theorem Expr.all_subtrees {P : Expr n → Prop} (e : Expr n) (h : e.all P) :
    e.all (fun x => P x ∧ x.all P) := by
  induction e with
  | input i j | old i j => exact ⟨h,h⟩
  | mul p q hp hq | sub p q hp hq => exact ⟨⟨h.1,h⟩, hp h.2.1, hq h.2.2⟩
  | sum s p ih => exact ⟨⟨h.1,h⟩, fun k => ih k (h.2 k)⟩

/-- Bound the actual integer lists at every node of a layer. -/
theorem intermediates_bounded {d b : ℕ} {A : Square n (List ℤ)} {M : Square n Poly}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, Small (M i j) d b)
    {t : ℕ} (ht : t+1 < n) (i j : Fin n) :
    (entry i j).all (fun e => ∀ k, |Dense.get
      (e.run ((t+2)*d) (initial d A) (iterate d (initial d A) t)) k| ≤
        (2 : ℤ) ^ (b + (t+1) * growth n d b)) := by
  have hdeg := fun i j => (hM i j).1
  have hi := initial_correct hA hdeg
  have hr := (iterate_correct hi hdeg t).1
  have h := (entry i j).all_subtrees (intermediates_small hM ht i j)
  refine (entry i j).all_mono ?_ h
  intro e he k
  have hd : e.all (fun x => (x.val M (spec M t)).natDegree ≤ (t+2)*d) :=
    e.all_mono (fun _ hx => hx.1) he.2
  rw [(e.correct hi hr hd).coeff]
  exact he.1.2 k

theorem output_bounded [Fintype U] [DecidableEq U] (ρ : Fin n ≃ U) {d b : ℕ}
    {A : Matrix U U (List ℤ)} {M : Matrix U U Poly}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, Small (M i j) d b) (k : ℕ) :
    |Dense.get (det ρ d A) k| ≤ (2 : ℤ) ^ (n*(b+n*d+n)) := by
  rw [(rep_det ρ hA (fun i j => (hM i j).1)).coeff k]
  have h := (Small.det' M hM).2 k
  simpa only [← Fintype.card_congr ρ, Fintype.card_fin] using h

/-- Any partial convolution sum, in any order, obeys the same bit
bound as a full product at a stored coefficient. -/
theorem convolution_partial {A B : List ℤ} {p q : Poly} {d f b a : ℕ}
    (hA : Dense.Rep A p) (hB : Dense.Rep B q) (hp : Small p d b) (hq : Small q f a)
    {k : ℕ} (hk : k ≤ d+f) {s : Finset ℕ} (hs : s ⊆ Finset.range (k+1)) :
    |∑ i ∈ s, Dense.get A i * Dense.get B (k-i)| ≤ (2 : ℤ)^(b+a+(d+f)) := by
  apply Small.sum_abs
  · have hc := Finset.card_le_card hs
    rw [Finset.card_range] at hc
    exact hc.trans ((Nat.succ_le_succ hk).trans Nat.lt_two_pow_self)
  · intro i _
    rw [hA.coeff, hB.coeff, abs_mul, pow_add]
    exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) (pow_nonneg (by decide) _)

theorem sum_partial {p : Fin n → Poly} {d b : ℕ}
    (hp : ∀ i, Small (p i) d b) (s : Finset (Fin n)) :
    Small (∑ i ∈ s, p i) d (b+n) := by
  apply Small.sum _ _ _ (fun i _ => hp i)
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  exact hc.trans Nat.lt_two_pow_self.le

/-! Straight-line arithmetic size. A lookup of an integer coefficient or a
previously stored polynomial, an integer operation, or a write costs one.
This count is separate from indexing and bit costs. -/

/-- Each convolution term reads two coefficients, multiplies and accumulates.
Each coefficient of the product is written once. -/
def mulOps (d : ℕ) := ∑ k ∈ Finset.range (d+1), (4*(k+1)+1)

def Expr.ops (d : ℕ) : Expr n → ℕ
  | .input .. | .old .. => 1
  | .mul p q => p.ops d + q.ops d + mulOps d
  | .sub p q => p.ops d + q.ops d + 4*(d+1)
  | .sum s p => (∑ k, ((p k).ops d + 1)) + (d+1)*(3*s.card+1)

/-- Count the entry computations and one write per table entry. -/
def iterateOps (n d : ℕ) : ℕ → ℕ
  | 0 => n^2 * (2*(d+1)+2)
  | t+1 => iterateOps n d t + ∑ i : Fin n, ∑ j : Fin n, ((entry i j).ops ((t+2)*d) + 1)

def detOps (n d : ℕ) :=
  if n = 0 then 1 else iterateOps n d (n-1) + 1 + 3*(n*d+1)

theorem mulOps_le (d : ℕ) : mulOps d ≤ (d+1)*(4*(d+1)+1) := by
  unfold mulOps
  calc
    _ ≤ ∑ _ ∈ Finset.range (d+1), (4*(d+1)+1) := by
      apply Finset.sum_le_sum
      intro k hk
      have := Finset.mem_range.mp hk
      omega
    _ = _ := by simp

def entryBound (n D : ℕ) :=
  n * (5 + 2*((D+1)*(4*(D+1)+1)) + 4*(D+1)) + (D+1)*(3*n+1) + 1

theorem entryOps_le {d D : ℕ} (hd : d ≤ D) (i j : Fin n) :
    (entry i j).ops d + 1 ≤ entryBound n D := by
  have hc : (Finset.Ioi i).card ≤ n := by simpa using Finset.card_le_univ (Finset.Ioi i)
  have hm : mulOps d ≤ (D+1)*(4*(D+1)+1) :=
    (mulOps_le d).trans (Nat.mul_le_mul (by omega) (by omega))
  simp only [entry, Expr.ops, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, entryBound]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul (by omega) (by omega)

theorem iterateOps_le (n d t : ℕ) (ht : t < n) :
    iterateOps n d t ≤ n^2 * (2*(d+1)+2) + t * n^2 * entryBound n (n*d) := by
  induction t with
  | zero => simp [iterateOps]
  | succ t ih =>
    rw [iterateOps]
    have hd : (t+2)*d ≤ n*d := Nat.mul_le_mul_right d ht
    have hh : (∑ i : Fin n, ∑ j : Fin n, ((entry i j).ops ((t+2)*d) + 1)) ≤
        ∑ _ : Fin n, ∑ _ : Fin n, entryBound n (n*d) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entryOps_le hd i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id] at hh
    apply (Nat.add_le_add (ih (by omega)) hh).trans_eq
    ring

/-- Polynomial arithmetic count on integers of polynomially bounded size. -/
theorem detOps_le (n d : ℕ) : detOps n d ≤
    n^2 * (2*(d+1)+2) + n * n^2 * entryBound n (n*d) + 1 + 3*(n*d+1) := by
  unfold detOps
  split
  · omega
  · have h := iterateOps_le n d (n-1) (by omega)
    have h' : (n-1)*n^2 * entryBound n (n*d) ≤ n*n^2 * entryBound n (n*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega


/-! Fixed-width accounting. All sums and products below are on bounded
integers. Addresses, input enumeration and the initial coefficient table
are assumed available. A scan even of the entire layer is charged at
each access. -/

def width (n d b : ℕ) := 8 + 2*(b+n*growth n d b) + n*(d+1) + 2*n

open BitWork (Fits)

private theorem fits_of_bound {v : ℤ} {u w : ℕ} (h : |v| ≤ 2^u) (hw : u+2 ≤ w) :
    Fits w v := by
  have hh : |v| < (2 : ℤ)^w := h.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  unfold Fits
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem inputs_fit {A : Square n (List ℤ)} {M : Square n Poly} {b d : ℕ}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, Small (M i j) d b)
    (i j : Fin n) (k : ℕ) : Fits (width n d b) (Dense.get (A i j) k) := by
  rw [(hA i j).coeff]
  exact fits_of_bound ((hM i j).2 k) (by unfold width; omega)

theorem intermediates_fit {A : Square n (List ℤ)} {M : Square n Poly} {d b t : ℕ}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, Small (M i j) d b)
    (ht : t+1 < n) (i j : Fin n) :
    (entry i j).all (fun e => ∀ k, Fits (width n d b)
      (Dense.get (e.run ((t+2)*d) (initial d A) (iterate d (initial d A) t)) k)) := by
  refine (entry i j).all_mono ?_ (intermediates_bounded hA hM ht i j)
  intro x hx k
  apply fits_of_bound (hx k)
  have := Nat.mul_le_mul_right (growth n d b) ht.le
  unfold width
  omega

/-- This also covers any partial sum in a convolution or a layer
summation. For the latter one operand is constantly 1. -/
theorem accumulator_fits {α : Type} {d b : ℕ} (s : Finset α) (f g : α → ℤ)
    (hs : s.card ≤ n*(d+1)+1)
    (hf : ∀ i ∈ s, |f i| ≤ 2^(b+n*growth n d b))
    (hg : ∀ i ∈ s, |g i| ≤ 2^(b+n*growth n d b)) :
    Fits (width n d b) (∑ i ∈ s, f i * g i) := by
  have hh : |∑ i ∈ s, f i * g i| ≤ (2 : ℤ)^(2*(b+n*growth n d b)+n*(d+1)) := by
    apply Small.sum_abs s _ (hs.trans Nat.lt_two_pow_self)
    intro i hi
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (hf _ hi) (hg _ hi) (abs_nonneg _) (pow_nonneg (by decide) _)
  exact fits_of_bound hh (by unfold width; omega)

theorem output_fits [Fintype U] [DecidableEq U] (ρ : Fin n ≃ U) {d b : ℕ}
    {A : Matrix U U (List ℤ)} {M : Matrix U U Poly}
    (hA : ∀ i j, Dense.Rep (A i j) (M i j)) (hM : ∀ i j, Small (M i j) d b) (k : ℕ) :
    Fits (width n d b) (Dense.get (det ρ d A) k) := by
  apply fits_of_bound (output_bounded ρ hA hM k)
  have hh : n*(b+n*d+n) ≤ n*growth n d b := Nat.mul_le_mul_left _ (by unfold growth; omega)
  unfold width
  omega

/-- Three tables (input, old, new), a vector of terms and eight scratch
polynomials suffice for one entry at a time. -/
def slots (n d : ℕ) := (3*n^2+n+8)*(n*d+1)

theorem indices_fit (n d b : ℕ) : slots n d < 2^width n d b := by
  have h : 3*n^2+n+8 ≤ 8*(n+1)^2 := by ring_nf; omega
  have hn : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hd : n*d+1 ≤ 2^(n*d) := Nat.lt_two_pow_self
  calc
    _ ≤ 8*(n+1)^2*(n*d+1) := Nat.mul_le_mul_right _ h
    _ ≤ 8*(2^n)^2 * 2^(n*d) := by gcongr
    _ = 2^(3+n*2+n*d) := by simp [pow_add,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold width; rw [Nat.mul_add n d 1]; omega)

/-- A scan of the entire storage and one arithmetic operation per
instruction, at the common width for signed arithmetic and addressing. -/
def wordWork (n d b : ℕ) :=
  BitWork.scan (slots n d) (width n d b) + 8 * BitWork.word (width n d b)

theorem op_cost (o : BitWork.Op) (n d b : ℕ) :
    o.ticks (width n d b) + BitWork.scan (slots n d) (width n d b) ≤ wordWork n d b := by
  have := o.ticks_le (width n d b)
  unfold wordWork
  omega

def bitWork (n d b : ℕ) := detOps n d * wordWork n d b

theorem bitWork_le (n d b : ℕ) : bitWork n d b ≤ (4+n+d+b)^24 := by
  let u := n+d+b
  have hn : n ≤ u := by unfold u; omega
  have hd : d ≤ u := by unfold u; omega
  have hb : b ≤ u := by unfold u; omega
  calc
    _ ≤ (n^2 * (2*(d+1)+2) + n * n^2 * entryBound n (n*d) + 1 + 3*(n*d+1))
        * wordWork n d b := Nat.mul_le_mul_right _ (detOps_le n d)
    _ ≤ (u^2 * (2*(u+1)+2) + u * u^2 * entryBound u (u*u) + 1 + 3*(u*u+1))
        * wordWork u u u := by
      unfold entryBound wordWork BitWork.scan BitWork.word slots width growth
      gcongr
    _ ≤ (4+u)^24 := by
      unfold entryBound wordWork BitWork.scan BitWork.word slots width growth
      ring_nf
      omega
    _ = _ := by simp only [u, Nat.add_assoc]

end OCT.Determinant

