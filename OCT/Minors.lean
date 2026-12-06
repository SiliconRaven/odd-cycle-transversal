import OCT.Selection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! §6. Exact bordered-minor numerators along the actual pivot recursion. -/

namespace OCT.Minors

open Selection
variable {ι ρ R K Γ₀ : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The ordered pairs identify columns and rows. We take the transpose,
which leaves the determinant unchanged. -/
def block (c : ι → ρ → R) (xs : List (ι × ρ)) : Matrix (Fin xs.length) (Fin xs.length) R :=
  fun i j => c (xs.get i).1 (xs.get j).2

def minor (c : ι → ρ → R) (xs : List (ι × ρ)) : R := (block c xs).det

@[simp] theorem minor_nil (c : ι → ρ → R) : minor c [] = 1 := Matrix.det_fin_zero

@[simp] theorem minor_singleton (c : ι → ρ → R) (p : ι × ρ) :
    minor c [p] = c p.1 p.2 := by
  exact Matrix.det_fin_one _

theorem map_minor (φ : R →+* K) (c : ι → ρ → R) (xs : List (ι × ρ)) :
    φ (minor c xs) = minor (fun i h => φ (c i h)) xs := φ.map_det _

private theorem minor_step (c : ι → ρ → K) (p : ι × ρ) (xs : List (ι × ρ))
    (hn : c p.1 p.2 ≠ 0) :
    minor c (p :: xs) = c p.1 p.2 * minor (residual c p) xs := by
  let A : Matrix (Fin (xs.length + 1)) (Fin (xs.length + 1)) K := block c (p :: xs)
  let m := fun i => if i = 0 then 0 else -(A i 0 / A 0 0)
  let B : Matrix (Fin (xs.length + 1)) (Fin (xs.length + 1)) K :=
    fun i j => A i j + m i * A 0 j
  have he : B.det = A.det := Matrix.det_eq_of_forall_row_eq_smul_add_const m 0
    (by simp [m]) (fun _ _ => rfl)
  have haa : A 0 0 ≠ 0 := hn
  have hb (i : Fin xs.length) : B i.succ 0 = 0 := by simp [B, m, haa]
  have hb' : B.submatrix Fin.succ Fin.succ = block (residual c p) xs := by
    ext i j
    rw [Matrix.submatrix_apply]
    simp [B, m, A, block, residual, sub_eq_add_neg]
  change A.det = _
  rw [← he, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hp : B 0 0 = c p.1 p.2 := by simp [B, m, A, block]
  simp [hp, hb, hb', minor]

section
variable [DecidableEq ι] [DecidableEq ρ] (v : Valuation K Γ₀)

/-- Reachable elimination states, recording the pivot sequence in order. -/
inductive Reached (l₀ : List (ι × ρ)) (c₀ : ι → ρ → K) :
    List (ι × ρ) → List (ι × ρ) → (ι → ρ → K) → Prop
  | init : Reached l₀ c₀ [] l₀ c₀
  | step {xs l c p} (prev : Reached l₀ c₀ xs l c)
      (hp : l.argmax (fun e => v (c e.1 e.2)) = some p) (hn : v (c p.1 p.2) ≠ 0) :
      Reached l₀ c₀ (xs ++ [p]) (remaining l p) (readTable (nextTable l c p))

variable {v} {l₀ xs l : List (ι × ρ)} {c₀ c : ι → ρ → K}

theorem Reached.pivots_eq (st : Reached v l₀ c₀ xs l c) (n : ℕ) :
    pivots v (xs.length + n) l₀ c₀ = (xs.map Prod.fst).toFinset ∪ pivots v n l c := by
  induction st generalizing n with
  | init => simp
  | @step xs l c p prev hp hn ih =>
    rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 n, ih]
    simp [pivots, hp, hn]

/-- A list enumerates a rectangle when it contains every crossed pair. -/
def Rectangle (l : List (ι × ρ)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, (x.1, y.2) ∈ l

omit [DecidableEq ι] [DecidableEq ρ] in
theorem rectangle_entries [Fintype ρ] [LinearOrder ι] [LinearOrder ρ] (s : Finset ι) :
    Rectangle (entries (ρ := ρ) s) := by
  rintro ⟨i, h⟩ hi ⟨j, k⟩ _
  simpa using hi

/-- Every further square restriction has its determinant scaled by the
same, nonzero determinant of the previously chosen pivot block. -/
theorem Reached.invariant (st : Reached v l₀ c₀ xs l c) (rect : Rectangle l₀) :
    Rectangle l ∧ minor c₀ xs ≠ 0 ∧
      ∀ ys : List (ι × ρ), ys ⊆ l →
        minor c₀ (xs ++ ys) = minor c₀ xs * minor c ys := by
  induction st with
  | init => simp [rect]
  | @step xs l c p prev hp hn ih =>
    obtain ⟨hr, hd, him⟩ := ih
    have hpm : p ∈ l := List.argmax_mem (by rw [hp]; simp)
    have hn' : c p.1 p.2 ≠ 0 := v.ne_zero_iff.mp hn
    have he : minor c₀ (xs ++ [p]) = minor c₀ xs * c p.1 p.2 := by
      simpa using him [p] (by simpa using hpm)
    have hrect : Rectangle (remaining l p) := by
      intro x hx y hy
      simp only [remaining, List.mem_filter, decide_eq_true_eq] at hx hy ⊢
      exact ⟨hr x hx.1 y hy.1, hx.2.1, hy.2.2⟩
    refine ⟨hrect, he ▸ mul_ne_zero hd hn', ?_⟩
    intro ys hys
    have hsub : p :: ys ⊆ l := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpm
      · exact (List.mem_filter.mp (hys hx)).1
    have hb : block (readTable (nextTable l c p)) ys = block (residual c p) ys := by
      ext i j
      exact nextTable_apply l c p (hrect _ (hys (ys.get_mem i)) _ (hys (ys.get_mem j)))
    rw [List.append_assoc, List.singleton_append, him _ hsub, minor_step _ _ _ hn', he, mul_assoc]
    simp only [minor, hb]

theorem Reached.ratio (st : Reached v l₀ c₀ xs l c) (hr : Rectangle l₀)
    {p : ι × ρ} (hp : p ∈ l) :
    c p.1 p.2 = minor c₀ (xs ++ [p]) / minor c₀ xs := by
  obtain ⟨_, hd, he⟩ := st.invariant hr
  rw [he _ (by simpa using hp), minor_singleton, mul_div_cancel_left₀ _ hd]

omit [DecidableEq ι] [DecidableEq ρ] in
theorem argmax_congr {α β : Type*} [LinearOrder α] [LinearOrder β]
    (l : List (ι × ρ)) (f : ι × ρ → α) (g : ι × ρ → β)
    (ord : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ g x < g y) :
    l.argmax f = l.argmax g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.argmax_cons, List.argmax_cons,
      ih (fun x hx y hy => ord x (by simp [hx]) y (by simp [hy]))]
    cases h : l.argmax g with
    | none => rfl
    | some p =>
      have hp : p ∈ l := List.argmax_mem (by rw [h]; simp)
      simp only [ord a (by simp) p (by simp [hp])]

/-- Comparing only the numerators preserves both the maximum and tie breaking. -/
theorem Reached.argmax_eq (st : Reached v l₀ c₀ xs l c) (hr : Rectangle l₀) :
    l.argmax (fun e => v (minor c₀ (xs ++ [e]))) =
      l.argmax (fun e => v (c e.1 e.2)) := by
  obtain ⟨_, hd, he⟩ := st.invariant hr
  apply argmax_congr
  intro x hx y hy
  rw [he [x] (by simpa using hx), he [y] (by simpa using hy)]
  simp only [minor_singleton, v.map_mul, mul_lt_mul_iff_right₀ (v.pos_iff.mpr hd)]

theorem Reached.zero_iff (st : Reached v l₀ c₀ xs l c) (hr : Rectangle l₀)
    {p : ι × ρ} (hp : p ∈ l) :
    v (minor c₀ (xs ++ [p])) = 0 ↔ v (c p.1 p.2) = 0 := by
  obtain ⟨_, hd, he⟩ := st.invariant hr
  rw [he [p] (by simpa using hp), minor_singleton]
  simp [hd]

/-- Previously used row labels are distinct and cannot be used again. -/
theorem Reached.rows (st : Reached v l₀ c₀ xs l c) :
    (xs.map Prod.snd).Nodup ∧ ∀ e ∈ l, e.2 ∉ xs.map Prod.snd := by
  induction st with
  | init => simp
  | @step xs l c p prev hp hn ih =>
    have hp' : p ∈ l := List.argmax_mem (by rw [hp]; simp)
    constructor
    · rw [List.map_append, List.nodup_append_comm]
      simp [ih.1, ih.2 p hp']
    intro e he
    simp only [remaining, List.mem_filter, decide_eq_true_eq] at he
    simp [ih.2 e he.1, he.2.2]

theorem Reached.subsets (st : Reached v l₀ c₀ xs l c) : xs ⊆ l₀ ∧ l ⊆ l₀ := by
  induction st with
  | init => simp
  | @step xs l c p prev hp hn ih =>
    have hp' : p ∈ l := List.argmax_mem (by rw [hp]; simp)
    refine ⟨?_, fun _ he => ih.2 (List.mem_filter.mp he).1⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih.1 he
    simpa [List.mem_singleton.mp he] using ih.2 hp'

theorem Reached.size [Fintype ρ] (st : Reached v l₀ c₀ xs l c)
    {e : ι × ρ} (he : e ∈ l) : xs.length + 1 ≤ Fintype.card ρ := by
  have nd : (e.2 :: xs.map Prod.snd).Nodup := List.nodup_cons.mpr ⟨st.rows.2 e he, st.rows.1⟩
  simpa only [List.toFinset_card_of_nodup nd, List.length_cons, List.length_map] using
    (Finset.card_le_univ (e.2 :: xs.map Prod.snd).toFinset)

/-- Bareiss update. In an embedded commutative ring each new numerator
is an exact quotient by the *old* denominator. -/
theorem Reached.bareiss (φ : R →+* K) (inj : Function.Injective φ) (a : ι → ρ → R)
    (st : Reached v l₀ (fun i h => φ (a i h)) xs l c) (hr : Rectangle l₀)
    {p e : ι × ρ} (hp : l.argmax (fun y => v (c y.1 y.2)) = some p)
    (hn : v (c p.1 p.2) ≠ 0) (he : e ∈ remaining l p) :
    minor a (xs ++ [p, e]) * minor a xs =
      minor a (xs ++ [p]) * minor a (xs ++ [e]) -
      minor a (xs ++ [(e.1, p.2)]) * minor a (xs ++ [(p.1, e.2)]) := by
  have hp' : p ∈ l := List.argmax_mem (by rw [hp]; simp)
  have he' := (List.mem_filter.mp he).1
  obtain ⟨rect, _, hx⟩ := st.invariant hr
  have hb (q : ι × ρ) (hq : q ∈ l) := hx [q] (by simpa using hq)
  have hh := hx [p, e] (by simp [hp', he'])
  rw [minor_step _ _ _ (v.ne_zero_iff.mp hn), minor_singleton] at hh
  apply inj
  simp only [map_mul, map_sub, map_minor]
  rw [hh, hb p hp', hb e he', hb _ (rect e he' p hp'), hb _ (rect p hp' e he')]
  simp only [minor_singleton, residual]
  field_simp [v.ne_zero_iff.mp hn]

end
/-! Integer polynomial size. The absolute value convention allows at most
`b+1` magnitude bits, plus a sign bit. -/

def Small (p : Polynomial ℤ) (d b : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ k, |p.coeff k| ≤ (2 : ℤ)^b

namespace Small
variable {p q : Polynomial ℤ} {d e b a : ℕ}

theorem mono (h : Small p d b) (hd : d ≤ e) (hb : b ≤ a) : Small p e a :=
  ⟨h.1.trans hd, fun k => (h.2 k).trans (pow_le_pow_right₀ (by decide) hb)⟩

theorem sub (hp : Small p d b) (hq : Small q d b) : Small (p-q) d (b+1) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun k => ?_⟩
  rw [Polynomial.coeff_sub, pow_succ, mul_two]
  exact (abs_sub _ _).trans (add_le_add (hp.2 k) (hq.2 k))

theorem neg (h : Small p d b) : Small (-p) d b := by simpa [Small] using h

theorem sum_abs {α : Type*} (s : Finset α) (f : α → ℤ) {m : ℕ}
    (hc : s.card ≤ 2^m) (hf : ∀ i ∈ s, |f i| ≤ 2^b) :
    |∑ i ∈ s, f i| ≤ 2^(b+m) := by
  have hc' : (s.card : ℤ) ≤ 2^m := by exact_mod_cast hc
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ (s.card : ℤ) * 2^b := by simpa using Finset.sum_le_sum hf
    _ ≤ 2^m * 2^b := mul_le_mul_of_nonneg_right hc' (pow_nonneg (by decide) _)
    _ = _ := by rw [mul_comm, pow_add]

theorem sum {α : Type*} (s : Finset α) (f : α → Polynomial ℤ) {m : ℕ}
    (hc : s.card ≤ 2^m) (hf : ∀ i ∈ s, Small (f i) d b) :
    Small (∑ i ∈ s, f i) d (b + m) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => (hf i hi).1), fun k => ?_⟩
  rw [Polynomial.finsetSum_coeff]
  exact sum_abs s _ hc fun i hi => (hf i hi).2 k

theorem mul (hp : Small p d b) (hq : Small q e a) :
    Small (p * q) (d+e) (b+a+(d+e)) := by
  have hdeg := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1)
  refine ⟨hdeg, fun k => ?_⟩
  by_cases hk : k ≤ d+e
  · rw [Polynomial.coeff_mul]
    apply sum_abs
    · rw [Finset.Nat.card_antidiagonal]
      exact (Nat.succ_le_succ hk).trans (Nat.lt_two_pow_self (n := d+e))
    intro i hi
    rw [abs_mul, pow_add]
    exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) (pow_nonneg (by decide) _)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_not_ge hk)), abs_zero]
  exact pow_nonneg (by decide) _

theorem det {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℤ))
    (h : ∀ i j, Small (A i j) d b) :
    Small A.det (n*d) (n*(b+n*d+n)) := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero]
    refine ⟨by simp, fun k => ?_⟩
    simp [Polynomial.coeff_one]
    split <;> simp
  | succ n ih =>
    rw [Matrix.det_succ_column_zero]
    let B := b + (n+1)*d + (n+1)
    have hi (i : Fin (n+1)) :
        Small ((-1) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det)
          ((n+1)*d) (b+n*B+(n+1)*d) := by
      have he : Small ((-1) ^ (i : ℕ) * A i 0) d b := by
        rcases neg_one_pow_eq_or (Polynomial ℤ) (i : ℕ) with hs | hs
        · simpa [hs] using h i 0
        · simpa [hs] using (h i 0).neg
      have hs := ih (A.submatrix i.succAbove Fin.succ) (fun j k => h _ _)
      have hB : b+n*d+n ≤ B := by unfold B; rw [Nat.succ_mul]; omega
      have ha := he.mul (hs.mono le_rfl (Nat.mul_le_mul_left n hB))
      simpa [Nat.succ_mul, Nat.add_comm] using ha
    have hcard : (Finset.univ : Finset (Fin (n+1))).card ≤ 2^(n+1) := by
      simpa using (Nat.lt_two_pow_self (n := n+1)).le
    have hh := sum Finset.univ _ hcard (fun i _ => hi i)
    have hbits : b+n*B+(n+1)*d+(n+1) = (n+1)*B := by unfold B; ring
    rw [hbits] at hh
    exact hh

theorem det' {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (Polynomial ℤ)) (h : ∀ i j, Small (A i j) d b) :
    let n := Fintype.card α
    Small A.det (n*d) (n*(b+n*d+n)) := by
  let e := (Fintype.equivFin α).symm
  simpa only [Matrix.det_submatrix_equiv_self] using
    det (A.submatrix e e) (fun i j => h (e i) (e j))

end Small

theorem minor_small (a : ι → ρ → Polynomial ℤ) {d b n : ℕ}
    {l : List (ι × ρ)} (hr : Rectangle l) (ha : ∀ e ∈ l, Small (a e.1 e.2) d b)
    (ys : List (ι × ρ)) (hy : ys ⊆ l) (hn : ys.length ≤ n) :
    Small (minor a ys) (n*d) (n*(b+n*d+n)) := by
  apply (Small.det (block a ys) (fun i j => ha _ (hr _ (hy (ys.get_mem i)) _ (hy (ys.get_mem j))))).mono
  · exact Nat.mul_le_mul_right d hn
  exact Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right d hn) b) hn)

/-- Every live entry in the actual recursion has a bounded numerator
and the same nonzero bounded denominator. -/
theorem Reached.bounded [DecidableEq ι] [DecidableEq ρ] [Fintype ρ]
    {v : Valuation K Γ₀} {l₀ xs l : List (ι × ρ)} {c : ι → ρ → K}
    (φ : Polynomial ℤ →+* K) (a : ι → ρ → Polynomial ℤ) {d b : ℕ}
    (ha : ∀ e ∈ l₀, Small (a e.1 e.2) d b)
    (st : Reached v l₀ (fun i h => φ (a i h)) xs l c) (hr : Rectangle l₀) :
    let n := Fintype.card ρ
    let D := minor a xs
    φ D ≠ 0 ∧ Small D (n*d) (n*(b+n*d+n)) ∧
      ∀ e ∈ l, let N := minor a (xs ++ [e])
        Small N (n*d) (n*(b+n*d+n)) ∧ c e.1 e.2 = φ N / φ D := by
  have hd := (st.invariant hr).2.1
  rw [← map_minor] at hd
  have hk : xs.length ≤ Fintype.card ρ := by
    simpa [List.toFinset_card_of_nodup st.rows.1] using
      (Finset.card_le_univ (xs.map Prod.snd).toFinset)
  refine ⟨hd, minor_small a hr ha xs st.subsets.1 hk, fun e he => ?_⟩
  have hy : xs ++ [e] ⊆ l₀ := List.append_subset.mpr ⟨st.subsets.1, by simpa using st.subsets.2 he⟩
  exact ⟨minor_small a hr ha _ hy (by simpa using st.size he), by simpa [map_minor] using st.ratio hr he⟩

end OCT.Minors
