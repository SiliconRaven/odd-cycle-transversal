import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.List.MinMax
import Mathlib.Data.Finset.Sort

/-! §6. Elimination over a valued field. A maximum multiplicative valuation
is a minimum order at zero. The input enumeration breaks ties. -/

namespace OCT.Selection

variable {K Γ₀ ι ρ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- The original columns indexed by `t` span all input columns over the
valuation ring, on the indicated rows. -/
def Generates (c : ι → ρ → K) (rows : Finset ρ) (s t : Finset ι) : Prop :=
  ∀ i ∈ s, ∃ a : ι → K, (∀ j ∈ t, v (a j) ≤ 1) ∧
    ∀ h ∈ rows, c i h = ∑ j ∈ t, a j * c j h

/-- Subtract the pivot multiple from each column. -/
def residual (c : ι → ρ → K) (p : ι × ρ) (i : ι) (h : ρ) : K :=
  c i h - (c i p.2 / c p.1 p.2) * c p.1 h

section
variable [DecidableEq ι] [DecidableEq ρ]

/-- Delete both pivot indices from the active rectangle. -/
def remaining (l : List (ι × ρ)) (p : ι × ρ) :=
  l.filter fun e => e.1 ≠ p.1 ∧ e.2 ≠ p.2

/-- Look up a stored entry or zero outside the stored rectangle. -/
def readTable (T : List ((ι × ρ) × K)) (i : ι) (h : ρ) :=
  (T.lookup (i, h)).getD 0

/-- Store the entire next rectangle. -/
def nextTable (l : List (ι × ρ)) (c : ι → ρ → K) (p : ι × ρ) :=
  (remaining l p).map (fun e => (e, residual c p e.1 e.2))

theorem nextTable_apply (l : List (ι × ρ)) (c : ι → ρ → K) (p : ι × ρ)
    {i : ι} {h : ρ} (he : (i, h) ∈ remaining l p) :
    readTable (nextTable l c p) i h = residual c p i h := by
  unfold readTable nextTable
  rw [List.lookup_graph (fun e => residual c p e.1 e.2) he]
  rfl

/-- Scan each remaining rectangle for a pivot and tabulate its residual
entries once. Fuel equal to the original row count suffices. -/
def pivots : ℕ → List (ι × ρ) → (ι → ρ → K) → Finset ι
  | 0, _, _ => ∅
  | n + 1, l, c =>
    match l.argmax (fun e => v (c e.1 e.2)) with
    | none => ∅
    | some p =>
      if v (c p.1 p.2) = 0 then ∅ else
        let l' := remaining l p
        let table := nextTable l c p
        insert p.1 (pivots n l' (readTable table))

private theorem lift_step (c : ι → ρ → K) (p : ι × ρ) (r : Finset ρ)
    (s t : Finset ι) (ht : t ⊆ s.erase p.1) (hn : c p.1 p.2 ≠ 0)
    (hm : ∀ i ∈ s, v (c i p.2 / c p.1 p.2) ≤ 1)
    (hg : Generates v (residual c p) (r.erase p.2) (s.erase p.1) t) :
    Generates v c r s (insert p.1 t) := by
  let m : ι → K := fun i => c i p.2 / c p.1 p.2
  have hpt : p.1 ∉ t := fun h => (Finset.mem_erase.mp (ht h)).1 rfl
  intro i hi
  have ha : ∃ a : ι → K, (∀ j ∈ t, v (a j) ≤ 1) ∧
      ∀ h ∈ r.erase p.2, residual c p i h = ∑ j ∈ t, a j * residual c p j h := by
    by_cases he : i = p.1
    · subst i
      exact ⟨fun _ => 0, by simp, by simp [residual, hn]⟩
    · exact hg i (Finset.mem_erase.mpr ⟨he, hi⟩)
  obtain ⟨a, ha, heq⟩ := ha
  let b := m i - ∑ j ∈ t, a j * m j
  have hb : v b ≤ 1 := by
    apply v.map_sub_le (hm i hi)
    apply v.map_sum_le
    intro j hj
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le (ha j hj)).trans (hm j (Finset.mem_erase.mp (ht hj)).2)
  let a' := Function.update a p.1 b
  have he (j : ι) (hj : j ∈ t) : a' j = a j :=
    Function.update_of_ne (Finset.mem_erase.mp (ht hj)).1 _ _
  refine ⟨a', ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa [a'] using hb
    · rw [he j hj]
      exact ha j hj
  intro h hh
  have H : residual c p i h = ∑ j ∈ t, a j * residual c p j h := by
    by_cases h' : h = p.2
    · subst h
      simp [residual, hn]
    · exact heq h (Finset.mem_erase.mpr ⟨h', hh⟩)
  change c i h - m i * c p.1 h = ∑ j ∈ t, a j * (c j h - m j * c p.1 h) at H
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at H
  rw [Finset.sum_insert hpt]
  have hs : (∑ j ∈ t, a' j * c j h) = ∑ j ∈ t, a j * c j h :=
    Finset.sum_congr rfl fun j hj => by rw [he j hj]
  rw [hs, show a' p.1 = b from Function.update_self _ _ _, show b = _ from rfl,
    sub_mul, sub_eq_iff_eq_add.mp H]
  abel

/-- Any enumeration of the rectangle gives original columns spanning every
input column with regular coefficients. -/
theorem pivots_spec (n : ℕ) (l : List (ι × ρ)) (c : ι → ρ → K)
    (r : Finset ρ) (s : Finset ι)
    (hl : ∀ i h, (i, h) ∈ l ↔ i ∈ s ∧ h ∈ r) (hr : r.card = n) :
    let t := pivots v n l c
    t ⊆ s ∧ t.card ≤ n ∧ Generates v c r s t := by
  induction n generalizing l c r s with
  | zero =>
    have : r = ∅ := Finset.card_eq_zero.mp hr
    simp [pivots, Generates, this]
  | succ n ih =>
    let key := fun e : ι × ρ => v (c e.1 e.2)
    have stop (hz : ∀ i ∈ s, ∀ h ∈ r, c i h = 0) :
        (∅ : Finset ι) ⊆ s ∧ (∅ : Finset ι).card ≤ n + 1 ∧ Generates v c r s ∅ := by
      refine ⟨Finset.empty_subset s, Nat.zero_le _, fun i hi => ⟨fun _ => 0, by simp, ?_⟩⟩
      simpa using hz i hi
    cases hx : l.argmax key with
    | none =>
      have he : l = [] := List.argmax_eq_none.mp hx
      unfold key at hx
      simp only [pivots, hx]
      apply stop
      intro i hi h hh
      have := (hl i h).mpr ⟨hi, hh⟩
      simp [he] at this
    | some p =>
      have hp : p ∈ l.argmax key := by simp [hx]
      obtain ⟨hi, hh⟩ := (hl p.1 p.2).mp (List.argmax_mem hp)
      have maxentry (i) (his : i ∈ s) (h) (hhr : h ∈ r) :
          key (i, h) ≤ key p :=
        List.le_of_mem_argmax ((hl i h).mpr ⟨his, hhr⟩) hp
      unfold key at hx
      simp only [pivots, hx]
      split
      next hz =>
        apply stop
        intro i his h hhr
        exact v.zero_iff.mp (le_antisymm ((maxentry i his h hhr).trans_eq hz) zero_le)
      next hn =>
        let l' := remaining l p
        let c' := readTable (nextTable l c p)
        let t := pivots v n l' c'
        have hl' (i) (h) : (i, h) ∈ l' ↔ i ∈ s.erase p.1 ∧ h ∈ r.erase p.2 := by
          simp [l', remaining, hl, and_left_comm, and_assoc, and_comm]
        have hr' : (r.erase p.2).card = n := by rw [Finset.card_erase_of_mem hh, hr]; simp
        obtain ⟨ht, hc, hg⟩ := ih l' c' (r.erase p.2) (s.erase p.1) hl' hr'
        change insert p.1 t ⊆ s ∧ (insert p.1 t).card ≤ n + 1 ∧ Generates v c r s (insert p.1 t)
        refine ⟨Finset.insert_subset hi (ht.trans (Finset.erase_subset _ _)),
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc 1), ?_⟩
        apply lift_step v c p r s t ht (v.ne_zero_iff.mp hn)
        · intro i his
          rw [v.map_div, div_le_one₀ (pos_iff_ne_zero.mpr hn)]
          exact maxentry i his p.2 hh
        have agrees (i) (his : i ∈ s.erase p.1) (h) (hhr : h ∈ r.erase p.2) :
            c' i h = residual c p i h :=
          nextTable_apply l c p ((hl' i h).mpr ⟨his, hhr⟩)
        intro i his
        obtain ⟨a, ha, eq⟩ := hg i his
        refine ⟨a, ha, fun h hhr => ?_⟩
        rw [← agrees i his h hhr, eq h hhr]
        exact Finset.sum_congr rfl fun j hj => by rw [agrees j (ht hj) h hhr]

end

variable [Fintype ρ]

/-- Canonical row and column enumeration for linearly ordered indices. -/
def entries [LinearOrder ι] [LinearOrder ρ] (s : Finset ι) : List (ι × ρ) :=
  s.sort (· ≤ ·) ×ˢ (Finset.univ : Finset ρ).sort (· ≤ ·)

@[simp] theorem mem_entries [LinearOrder ι] [LinearOrder ρ] (s : Finset ι)
    (i : ι) (h : ρ) : (i, h) ∈ entries s ↔ i ∈ s := by simp [entries]

/-- Deterministic finite-set interface to elimination on ordered labels. -/
def select [LinearOrder ι] [LinearOrder ρ] (c : ι → ρ → K) (s : Finset ι) : Finset ι :=
  pivots v (Fintype.card ρ) (entries s) c

theorem select_spec [LinearOrder ι] [LinearOrder ρ] (c : ι → ρ → K) (s : Finset ι) :
    select v c s ⊆ s ∧ (select v c s).card ≤ Fintype.card ρ ∧
      Generates v c Finset.univ s (select v c s) :=
  pivots_spec v _ _ _ _ _ (by simp) rfl

/-- A linear test taking a unit value on one column and values in the
maximal ideal on all the others forces that label to be retained. -/
theorem retained {c : ι → ρ → K} {s t : Finset ι} (ht : t ⊆ s)
    (hg : Generates v c Finset.univ s t) {i : ι} (hi : i ∈ s)
    (f : (ρ → K) →ₗ[K] K) (hu : v (f (c i)) = 1)
    (hz : ∀ j ∈ s, j ≠ i → v (f (c j)) < 1) : i ∈ t := by
  by_contra hin
  obtain ⟨a, ha, heq⟩ := hg i hi
  have hc : c i = ∑ j ∈ t, a j • c j := by
    funext h
    simpa using heq h (Finset.mem_univ h)
  have hb : v (f (c i)) < 1 := by
    rw [hc, map_sum]
    apply v.map_sum_lt one_ne_zero
    intro j hj
    rw [map_smul, smul_eq_mul, v.map_mul]
    exact (mul_le_of_le_one_left zero_le (ha j hj)).trans_lt
      (hz j (ht hj) (fun e => hin (e ▸ hj)))
  exact ne_of_lt hb hu

/-- One selection works for all individually isolating tests simultaneously. -/
theorem exists_selection (c : ι → ρ → K) (s : Finset ι) :
    ∃ t ⊆ s, t.card ≤ Fintype.card ρ ∧
      ∀ i ∈ s, ∀ f : (ρ → K) →ₗ[K] K, v (f (c i)) = 1 →
        (∀ j ∈ s, j ≠ i → v (f (c j)) < 1) → i ∈ t := by
  classical
  let l := (s ×ˢ (Finset.univ : Finset ρ)).toList
  obtain ⟨ht, hc, hg⟩ := pivots_spec v (Fintype.card ρ) l c Finset.univ s
    (by simp [l]) rfl
  exact ⟨_, ht, hc, fun i hi => retained v ht hg hi⟩

end OCT.Selection
