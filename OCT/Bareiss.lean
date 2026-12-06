import OCT.Minors
import OCT.Dense

/-! §6. Executable fraction-free pivot selection on integer lists. -/

namespace OCT.Bareiss

open Dense Minors
variable {ι ρ K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Nonzero integer polynomials are compared in reverse order of vanishing. -/
def AtZero (v : Valuation K Γ₀) (φ : Polynomial ℤ →+* K) : Prop :=
  ∀ p q : Polynomial ℤ, p ≠ 0 → q ≠ 0 →
    (v (φ p) < v (φ q) ↔ q.natTrailingDegree < p.natTrailingDegree)

def weight (d : ℕ) (A : List ℤ) : OrderDual ℕ := OrderDual.toDual (first A (d+1))

theorem zero_iff {A : List ℤ} {p : Polynomial ℤ} {d : ℕ}
    (h : Rep A p) (hd : p.natDegree ≤ d) : first A (d+1) = d+1 ↔ p = 0 := by
  by_cases hp : p = 0
  · subst p
    simp [h.first_zero]
  rw [h.first_eq hd hp]
  have := Polynomial.natTrailingDegree_le_natDegree p
  simp [hp, show p.natTrailingDegree ≠ d+1 by omega]

theorem weight_lt {A B : List ℤ} {p q : Polynomial ℤ} {d : ℕ}
    {v : Valuation K Γ₀} {φ : Polynomial ℤ →+* K} (inj : Function.Injective φ)
    (hv : AtZero v φ) (ha : Rep A p) (hb : Rep B q)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    weight d A < weight d B ↔ v (φ p) < v (φ q) := by
  change first B (d+1) < first A (d+1) ↔ _
  have ht := Polynomial.natTrailingDegree_le_natDegree p
  have hu := Polynomial.natTrailingDegree_le_natDegree q
  by_cases ep : p = 0
  · subst p
    by_cases eq : q = 0
    · subst q
      simp [ha.first_zero, hb.first_zero]
    rw [ha.first_zero, hb.first_eq hq eq]
    have hn : φ q ≠ 0 := by simpa using inj.ne eq
    simp [show q.natTrailingDegree < d+1 by omega, v.pos_iff.mpr hn]
  by_cases eq : q = 0
  · subst q
    simp [hb.first_zero, ha.first_eq hp ep, show ¬d+1 < p.natTrailingDegree by omega]
  rw [ha.first_eq hp ep, hb.first_eq hq eq, hv p q ep eq]

/-- `D` bounds the degree of each minor. Differences of cross-products
need degree `2*D`; the new minor uses degree `D` again. -/
def update (D : ℕ) (den : List ℤ) (T : ι × ρ → List ℤ) (p e : ι × ρ) : List ℤ :=
  let left := mul (D+D) (T p) (T e)
  let right := mul (D+D) (T (e.1, p.2)) (T (p.1, e.2))
  exactDiv D (sub (D+D) left right) den

section
variable [DecidableEq ι] [DecidableEq ρ]

def table (D : ℕ) (den : List ℤ) (T : ι × ρ → List ℤ) (p : ι × ρ)
    (l : List (ι × ρ)) :=
  (Selection.remaining l p).map fun e => (e, update D den T p e)

def read (t : List ((ι × ρ) × List ℤ)) (e : ι × ρ) := (t.lookup e).getD []

theorem read_table (D : ℕ) (den : List ℤ) (T : ι × ρ → List ℤ) (p : ι × ρ)
    (l : List (ι × ρ)) {e : ι × ρ} (he : e ∈ Selection.remaining l p) :
    read (table D den T p l) e = update D den T p e := by
  unfold read table
  rw [List.lookup_graph (update D den T p) he]
  rfl

/-- No rational-function operations, determinant expansion or GCD. -/
def pivots (D : ℕ) : ℕ → List (ι × ρ) → List ℤ → (ι × ρ → List ℤ) → Finset ι
  | 0, _, _, _ => ∅
  | n+1, l, den, T =>
    match l.argmax (fun e => weight D (T e)) with
    | none => ∅
    | some p =>
      if first (T p) (D+1) = D+1 then ∅ else
        let next := table D den T p l
        insert p.1 (pivots D n (Selection.remaining l p) (T p) (read next))

variable [Fintype ρ] {v : Valuation K Γ₀} {φ : Polynomial ℤ →+* K}
variable {a : ι → ρ → Polynomial ℤ} {l₀ xs l : List (ι × ρ)} {c : ι → ρ → K}
variable {d b : ℕ} {den : List ℤ} {T : ι × ρ → List ℤ}

/-- Each stored polynomial is an actual bordered minor. -/
def Represents (a : ι → ρ → Polynomial ℤ) (xs l : List (ι × ρ))
    (den : List ℤ) (T : ι × ρ → List ℤ) : Prop :=
  Rep den (minor a xs) ∧ ∀ e ∈ l, Rep (T e) (minor a (xs ++ [e]))

theorem Represents.step (inj : Function.Injective φ)
    (ha : ∀ e ∈ l₀, Small (a e.1 e.2) d b)
    (st : Reached v l₀ (fun i h => φ (a i h)) xs l c) (hr : Rectangle l₀)
    (h : Represents a xs l den T) {p : ι × ρ}
    (hp : l.argmax (fun y => v (c y.1 y.2)) = some p) (hn : v (c p.1 p.2) ≠ 0) :
    Represents a (xs ++ [p]) (Selection.remaining l p)
      (T p) (read (table (Fintype.card ρ*d) den T p l)) := by
  have hp' : p ∈ l := List.argmax_mem (by rw [hp]; simp)
  refine ⟨h.2 p hp', fun e he => ?_⟩
  have he' := (List.mem_filter.mp he).1
  have rect := (st.invariant hr).1
  have h₁ := rect e he' p hp'
  have h₂ := rect p hp' e he'
  obtain ⟨hnz, hD, hN⟩ := st.bounded φ a ha hr
  have hQ := ((st.step hp hn).bounded φ a ha hr).2.2 e he
  have eq := st.bareiss φ inj a hr hp hn he
  have hL := (hN p hp').1.mul (hN e he').1
  have hR := (hN _ h₁).1.mul (hN _ h₂).1
  have repL := (h.2 p hp').mul (h.2 e he') hL.1
  have repR := (h.2 _ h₁).mul (h.2 _ h₂) hR.1
  have rep := repL.sub repR (hL.sub hR).1
  rw [← eq] at rep
  rw [read_table _ _ _ _ _ he]
  have hne : minor a xs ≠ 0 := fun hz => hnz (by rw [hz, map_zero])
  simpa [update, List.append_assoc] using
    rep.exactDiv h.1 hne (by simpa [List.append_assoc] using hQ.1.1) hD.1

theorem Represents.scan_eq (inj : Function.Injective φ) (hv : AtZero v φ)
    (ha : ∀ e ∈ l₀, Small (a e.1 e.2) d b) (hr : Rectangle l₀)
    (st : Reached v l₀ (fun i h => φ (a i h)) xs l c) (h : Represents a xs l den T) :
    let D := Fintype.card ρ*d
    l.argmax (fun e => weight D (T e)) = l.argmax (fun e => v (c e.1 e.2)) ∧
      ∀ p ∈ l, first (T p) (D+1) = D+1 ↔ v (c p.1 p.2) = 0 := by
  have hdeg (e : ι × ρ) (he : e ∈ l) :
      (minor a (xs ++ [e])).natDegree ≤ Fintype.card ρ*d := ((st.bounded φ a ha hr).2.2 e he).1.1
  constructor
  · rw [← st.argmax_eq hr]
    apply argmax_congr
    intro x hx y hy
    rw [← map_minor, ← map_minor]
    exact weight_lt inj hv (h.2 x hx) (h.2 y hy) (hdeg x hx) (hdeg y hy)
  intro p hp
  rw [zero_iff (h.2 p hp) (hdeg p hp), ← st.zero_iff hr hp, ← map_minor,
    v.zero_iff, map_eq_zero_iff φ inj]

theorem pivots_eq (inj : Function.Injective φ) (hv : AtZero v φ)
    (ha : ∀ e ∈ l₀, Small (a e.1 e.2) d b) (hr : Rectangle l₀)
    (n : ℕ) (st : Reached v l₀ (fun i h => φ (a i h)) xs l c)
    (h : Represents a xs l den T) :
    pivots (Fintype.card ρ*d) n l den T = Selection.pivots v n l c := by
  induction n generalizing xs l c den T with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ho, hz⟩ := h.scan_eq inj hv ha hr st
    rw [pivots, Selection.pivots, ho]
    cases hp : l.argmax (fun e => v (c e.1 e.2)) with
    | none => rfl
    | some p =>
      have hmem : p ∈ l := List.argmax_mem (by rw [hp]; simp)
      simp only [hz p hmem]
      split
      · rfl
      next hn =>
        rw [ih (st.step hp hn) (h.step inj ha st hr hp hn)]

/-- The caller supplies the row count and entry list. No full finite-type
enumeration is required by this code. -/
def run (n d : ℕ) (l : List (ι × ρ)) (A : ι → ρ → List ℤ) : Finset ι :=
  let data := l.map (fun e => (e, A e.1 e.2))
  pivots (n*d) n l [1] (read data)

omit [Fintype ρ] in
theorem Represents.init {A : ι → ρ → List ℤ} (hA : ∀ e ∈ l, Rep (A e.1 e.2) (a e.1 e.2)) :
    Represents a [] l [1] (read (l.map fun e => (e, A e.1 e.2))) := by
  constructor
  · simpa using Rep.C 1
  intro e he
  rw [List.nil_append, minor_singleton]
  unfold read
  rw [List.lookup_graph (fun e => A e.1 e.2) he]
  exact hA e he

theorem run_eq {n : ℕ} {A : ι → ρ → List ℤ} (inj : Function.Injective φ) (hv : AtZero v φ)
    (hn : n = Fintype.card ρ) (hr : Rectangle l) (ha : ∀ e ∈ l, Small (a e.1 e.2) d b)
    (hA : ∀ e ∈ l, Rep (A e.1 e.2) (a e.1 e.2)) :
    run n d l A = Selection.pivots v n l (fun i h => φ (a i h)) := by
  subst n
  exact pivots_eq inj hv ha hr _ Reached.init (Represents.init hA)

end

/-- Deterministic integer-list selection. The argument `d` bounds the
input degrees; the algorithm never needs a coefficient magnitude bound. -/
def select [LinearOrder ι] [LinearOrder ρ] [Fintype ρ]
    (d : ℕ) (A : ι → ρ → List ℤ) (s : Finset ι) : Finset ι :=
  run (Fintype.card ρ) d (Selection.entries s) A

theorem select_eq [LinearOrder ι] [LinearOrder ρ] [Fintype ρ]
    {v : Valuation K Γ₀} {φ : Polynomial ℤ →+* K}
    (inj : Function.Injective φ) (hv : AtZero v φ)
    {a : ι → ρ → Polynomial ℤ} {A : ι → ρ → List ℤ} {s : Finset ι} {d b : ℕ}
    (ha : ∀ i ∈ s, ∀ h, Small (a i h) d b) (hA : ∀ i ∈ s, ∀ h, Rep (A i h) (a i h)) :
    select d A s = Selection.select v (fun i h => φ (a i h)) s := by
  apply run_eq (b := b) inj hv rfl (rectangle_entries s)
  · rintro ⟨i, h⟩ he
    exact ha i (by simpa using he) h
  rintro ⟨i, h⟩ he
  exact hA i (by simpa using he) h

end OCT.Bareiss
