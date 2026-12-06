import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Bounded dense integer polynomial operations. Lists start with the
constant coefficient and are implicitly extended by zero. -/

namespace OCT.Dense

def get (A : List ℤ) (k : ℕ) : ℤ := A[k]?.getD 0

def Rep (A : List ℤ) (p : Polynomial ℤ) : Prop := get A = p.coeff

def store (d : ℕ) (f : ℕ → ℤ) : List ℤ := (List.range (d+1)).map f

@[simp] theorem length_store (d : ℕ) (f : ℕ → ℤ) : (store d f).length = d+1 := by
  simp [store]

private theorem get_prefix (f : ℕ → ℤ) {k n : ℕ} (hk : k < n) :
    get ((List.range n).map f) k = f k := by simp [get, hk]

def add (d : ℕ) (A B : List ℤ) := store d fun k => get A k + get B k

def sub (d : ℕ) (A B : List ℤ) := store d fun k => get A k - get B k

def neg (A : List ℤ) := A.map Neg.neg

def sum {α : Type*} (d : ℕ) (s : Finset α) (f : α → List ℤ) :=
  store d fun k => ∑ i ∈ s, get (f i) k

def conv (A B : List ℤ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), get A i * get B (k-i)

def mul (d : ℕ) (A B : List ℤ) := store d (conv A B)

/-- The first nonzero slot below `n`, or `n` when no such slot exists. -/
def first (A : List ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let i := first A n
    if i < n then i else if get A n = 0 then n+1 else n

/-- Compute consecutive quotient coefficients using the divisor's first
nonzero slot `k`. The already computed prefix is reused. -/
def divide (A B : List ℤ) (k : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 =>
    let Q := divide A B k n
    let s := ∑ i ∈ Finset.range n, get Q i * get B (n+k-i)
    Q ++ [(get A (n+k) - s) / get B k]

def exactDiv (d : ℕ) (A B : List ℤ) :=
  divide A B (first B (d+1)) (d+1)

namespace Rep
variable {A B : List ℤ} {p q : Polynomial ℤ} {d : ℕ}

theorem coeff (h : Rep A p) (k : ℕ) : get A k = p.coeff k := congrFun h k

theorem store {f : ℕ → ℤ} (hf : ∀ k ≤ d, f k = p.coeff k) (hd : p.natDegree ≤ d) :
    Rep (Dense.store d f) p := by
  funext k
  by_cases hk : k ≤ d
  · exact (get_prefix f (by omega)).trans (hf k hk)
  simp [get, show ¬ k < d+1 by omega, Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega)]

theorem C (a : ℤ) : Rep [a] (Polynomial.C a) := by
  funext k
  rw [Polynomial.coeff_C]
  cases k <;> simp [get]

theorem neg (h : Rep A p) : Rep (Dense.neg A) (-p) := by
  funext k
  rw [Polynomial.coeff_neg, ← h.coeff k]
  simp only [Dense.neg, get, List.getElem?_map]
  cases A[k]? <;> simp

theorem add (hA : Rep A p) (hB : Rep B q) (hd : (p+q).natDegree ≤ d) :
    Rep (Dense.add d A B) (p+q) :=
  store (fun k _ => by simp [hA.coeff, hB.coeff]) hd

theorem sub (hA : Rep A p) (hB : Rep B q) (hd : (p-q).natDegree ≤ d) :
    Rep (Dense.sub d A B) (p-q) :=
  store (fun k _ => by simp [hA.coeff, hB.coeff]) hd

theorem sum {α : Type*} {s : Finset α} {f : α → List ℤ} {P : α → Polynomial ℤ}
    (hf : ∀ i ∈ s, Rep (f i) (P i)) (hd : (∑ i ∈ s, P i).natDegree ≤ d) :
    Rep (Dense.sum d s f) (∑ i ∈ s, P i) := by
  refine store (fun k _ => ?_) hd
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).coeff k

theorem conv (hA : Rep A p) (hB : Rep B q) (k : ℕ) : Dense.conv A B k = (p*q).coeff k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Dense.conv, hA.coeff, hB.coeff]

theorem mul (hA : Rep A p) (hB : Rep B q) (hd : (p*q).natDegree ≤ d) :
    Rep (Dense.mul d A B) (p*q) := store (fun k _ => hA.conv hB k) hd

theorem first_zero (h : Rep A (0 : Polynomial ℤ)) (n : ℕ) : first A n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [first, ih, h.coeff]

theorem first_nonzero (h : Rep A p) (hp : p ≠ 0) (n : ℕ) :
    first A n = min n p.natTrailingDegree := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first, ih]
    rcases lt_trichotomy n p.natTrailingDegree with hlt | heq | hgt
    · simp [min_eq_left hlt.le, min_eq_left (Nat.succ_le_of_lt hlt), h.coeff,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt]
    · simp [heq, h.coeff, hp]
    · simp [min_eq_right hgt.le, min_eq_right (show p.natTrailingDegree ≤ n+1 by omega), hgt]

theorem first_eq (h : Rep A p) (hd : p.natDegree ≤ d) (hp : p ≠ 0) :
    first A (d+1) = p.natTrailingDegree := by
  rw [h.first_nonzero hp, min_eq_right]
  have ht := Polynomial.natTrailingDegree_le_natDegree p
  omega

/-- With a known exact quotient, the next unknown coefficient times the
trailing coefficient of the divisor is the remaining convolution term. -/
theorem div_step (p q : Polynomial ℤ) (n : ℕ) :
    let k := q.natTrailingDegree
    (p*q).coeff (n+k) - ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n+k-i) =
      p.coeff n * q.coeff k := by
  let k := q.natTrailingDegree
  have hh : (p*q).coeff (n+k) =
      ∑ i ∈ Finset.range (n+1), p.coeff i * q.coeff (n+k-i) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hni
    simp only [Finset.mem_range] at hi hni
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (show n+k-i < q.natTrailingDegree by omega)]
    exact mul_zero _
  dsimp only
  rw [hh, Finset.sum_range_succ, Nat.add_sub_cancel_left, add_sub_cancel_left]

theorem divide (hA : Rep A (p*q)) (hB : Rep B q) (hq : q ≠ 0) (n : ℕ) :
    Dense.divide A B q.natTrailingDegree n = (List.range n).map p.coeff := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let k := q.natTrailingDegree
    have hs : (∑ i ∈ Finset.range n, get ((List.range n).map p.coeff) i * get B (n+k-i)) =
        ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n+k-i) :=
      Finset.sum_congr rfl fun i hi => by rw [get_prefix _ (Finset.mem_range.mp hi), hB.coeff]
    rw [Dense.divide, ih, List.range_succ, List.map_append, List.map_singleton]
    dsimp only
    rw [hs, hA.coeff, hB.coeff, div_step, Int.mul_ediv_cancel _ (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq)]

theorem exactDiv (hA : Rep A (p*q)) (hB : Rep B q) (hq : q ≠ 0)
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d) :
    Rep (Dense.exactDiv d A B) p := by
  rw [Dense.exactDiv, hB.first_eq hqdeg hq, hA.divide hB hq]
  exact store (fun _ _ => rfl) hpdeg

end Rep

@[simp] theorem length_divide (A B : List ℤ) (k n : ℕ) : (divide A B k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [divide, ih]

@[simp] theorem length_exactDiv (d : ℕ) (A B : List ℤ) : (exactDiv d A B).length = d+1 := by
  simp [exactDiv]

end OCT.Dense
