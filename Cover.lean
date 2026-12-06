import Std

/-! Frequency construction in §7. Members are Boolean predicates. Count
vertices on a list enumerating the ground set once. Lists of probes may
contain repeats. Their order does not affect which members survive. -/
namespace OCT.Cover

variable {V : Type}
abbrev Family (V : Type) := List (V → Bool)

def select (F : Family V) (v : V) := F.filter (fun s => s v)

def probe (F : Family V) : List V → Family V
  | [] => F
  | v :: vs => probe (select F v) vs

def frequent (B : Nat) (F : Family V) (v : V) : Bool :=
  decide (F.length ≤ B * (select F v).length)

theorem mem_probe (F : Family V) (J : List V) (s : V → Bool) :
    s ∈ probe F J ↔ s ∈ F ∧ ∀ v ∈ J, s v = true := by
  induction J generalizing F with
  | nil => simp [probe]
  | cons v vs ih => simp [probe, ih, select, and_assoc]

theorem covers (X : V → Prop) (B b : Nat) (F : Family V)
    (small : F.length < B ^ b)
    (extend : ∀ J : List V, J.length ≤ b → (∀ v ∈ J, X v) →
      0 < (probe F J).length) :
    ∃ J : List V, J.length ≤ b ∧ 0 < (probe F J).length ∧
      ∀ v, X v → frequent B (probe F J) v = true := by
  induction b generalizing F with
  | zero =>
    have h := extend [] (by simp) (by simp)
    simp only [probe] at h
    simp only [Nat.pow_zero] at small
    omega
  | succ b ih =>
    by_cases missed : ∃ v, X v ∧ B * (select F v).length < F.length
    · obtain ⟨v, hv, rare⟩ := missed
      have smaller : (select F v).length < B ^ b := by
        apply Classical.byContradiction
        intro hc
        have h := Nat.mul_le_mul_left B (Nat.le_of_not_gt hc)
        rw [Nat.pow_succ, Nat.mul_comm] at small
        omega
      have ext : ∀ J : List V, J.length ≤ b → (∀ u ∈ J, X u) →
          0 < (probe (select F v) J).length := by
        intro J size allIn
        apply extend (v :: J) (by simp [size])
        simpa using And.intro hv allIn
      obtain ⟨J, size, pos, hit⟩ := ih (select F v) smaller ext
      exact ⟨v :: J, by simp [size], pos, hit⟩
    · refine ⟨[], by simp, extend [] (by simp) (by simp), ?_⟩
      intro v hv
      have h : F.length ≤ B * (select F v).length :=
        Nat.le_of_not_gt (fun bad => missed ⟨v, hv, bad⟩)
      simp [probe, frequent, h]

def total {A : Type} (l : List A) (f : A → Nat) := (l.map f).sum
def size (vs : List V) (s : V → Bool) := total vs (fun v => (s v).toNat)

private theorem sum_add {A : Type} (xs : List A) (g h : A → Nat) :
    total xs (fun a => g a + h a) = total xs g + total xs h := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem freq_sum (F : Family V) (v : V) :
    (select F v).length = total F (fun s => (s v).toNat) := by
  induction F with
  | nil => rfl
  | cons s ss ih =>
    simp only [select, total] at *
    cases hv : s v <;> simp [hv, ih, Nat.add_comm]

private theorem mass (vs : List V) (F : Family V) :
    total vs (fun v => (select F v).length) = total F (size vs) := by
  induction vs with
  | nil =>
    change 0 = total F (fun _ => 0)
    induction F with
    | nil => rfl
    | cons s ss ih => simpa [total] using ih
  | cons v vs ih =>
    change (select F v).length + total vs (fun u => (select F u).length) =
      total F (fun s => (s v).toNat + size vs s)
    rw [sum_add, freq_sum, ih]

private theorem mass_bound (vs : List V) (b : Nat) (F : Family V)
    (bounded : ∀ s ∈ F, size vs s ≤ b) : total F (size vs) ≤ F.length * b := by
  induction F with
  | nil => simp [total]
  | cons s ss ih =>
    have h := bounded s (by simp)
    have rest := ih (fun t ht => bounded t (by simp [ht]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

private theorem threshold (vs : List V) (F : Family V) (B : Nat) :
    size vs (frequent B F) * F.length ≤ B * total vs (fun v => (select F v).length) := by
  induction vs with
  | nil => simp [size, total]
  | cons v vs ih =>
    have h : (frequent B F v).toNat * F.length ≤ B * (select F v).length := by
      by_cases ok : F.length ≤ B * (select F v).length <;> simp [frequent, ok]
    simp only [size, total, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add] at *
    exact Nat.add_le_add h ih

theorem region_bound (vs : List V) (B b : Nat) (F : Family V)
    (pos : 0 < F.length) (bounded : ∀ s ∈ F, size vs s ≤ b) :
    size vs (frequent B F) ≤ B * b := by
  have h := threshold vs F B
  rw [mass] at h
  have h' := Nat.le_trans h (Nat.mul_le_mul_left B (mass_bound vs b F bounded))
  rw [Nat.mul_comm F.length b, ← Nat.mul_assoc] at h'
  exact Nat.le_of_mul_le_mul_right h' pos

theorem small_cover (vs : List V) (X : V → Prop) (B b : Nat) (F : Family V)
    (bounded : ∀ s ∈ F, size vs s ≤ b)
    (small : F.length < B ^ b)
    (extend : ∀ J : List V, J.length ≤ b → (∀ v ∈ J, X v) →
      0 < (probe F J).length) :
    ∃ J : List V, J.length ≤ b ∧ 0 < (probe F J).length ∧
      (∀ v, X v → frequent B (probe F J) v = true) ∧
      size vs (frequent B (probe F J)) ≤ B * b := by
  obtain ⟨J, len, pos, hit⟩ := covers X B b F small extend
  exact ⟨J, len, pos, hit, region_bound vs B b _ pos
    (fun s hs => bounded s ((mem_probe F J s).mp hs).1)⟩

#print axioms small_cover
end OCT.Cover
