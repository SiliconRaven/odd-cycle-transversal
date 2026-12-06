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

end Rep
end OCT.Dense
