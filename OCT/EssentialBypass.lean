import OCT.Essential
import Mathlib.Data.Finset.Sort

/-! A single bypass frees one nonterminal in every active cut problem.
Recomputing the shortlist after each bypass preserves a minimum cut. -/
namespace OCT.Essential

open Closure Preprocess

variable {n : ℕ} {E : Table n} {A B X S T : Finset (Fin n)} {v : Fin n}

/-- The indices remain fixed throughout the algorithm. Isolate the
pivot and add one edge for each two-step walk through it. -/
def bypass (E : Table n) (v : Fin n) : Table n :=
  tabulate fun i j => decide (i ≠ v) && decide (j ≠ v) &&
    (read E i j || (read E i v && read E v j))

@[simp] theorem read_bypass (E : Table n) (v i j : Fin n) :
    read (bypass E v) i j = true ↔
      i ≠ v ∧ j ≠ v ∧ (read E i j = true ∨ read E i v = true ∧ read E v j = true) := by
  simp [bypass, and_assoc]

theorem cut_bypass (ha : v ∉ A) (hb : v ∉ B) (hx : v ∉ X) :
    Cut (bypass E v) A B X ↔ Cut E A B X := by
  constructor
  · intro h
    have shorten : ∀ i, Reach E A X i →
        (i ≠ v ∧ Reach (bypass E v) A X i) ∨
        (i = v ∧ ∃ j, j ≠ v ∧ Reach (bypass E v) A X j ∧ read E j v = true) := by
      intro i r
      induction r with
      | start hs hd => exact .inl ⟨fun eq => ha (eq ▸ hs), .start hs hd⟩
      | @step i j _ e hd ih =>
        by_cases hj : j = v
        · subst j
          rcases ih with ⟨hi,ri⟩ | ⟨_,prev⟩
          · exact .inr ⟨rfl, i, hi, ri, e⟩
          · exact .inr ⟨rfl,prev⟩
        refine .inl ⟨hj,?_⟩
        rcases ih with ⟨hi,ri⟩ | ⟨rfl,k,hk,rk,ek⟩
        · exact .step ri ((read_bypass ..).mpr ⟨hi,hj,.inl e⟩) hd
        · exact .step rk ((read_bypass ..).mpr ⟨hk,hj,.inr ⟨ek,e⟩⟩) hd
    intro i r hi
    rcases shorten i r with ⟨_,r'⟩ | ⟨eq,_⟩
    · exact h i r' hi
    · exact hb (eq ▸ hi)
  · intro h i r
    apply h i
    induction r with
    | start hs hd => exact .start hs hd
    | step _ e hd ih =>
      rcases ((read_bypass ..).mp e).2.2 with e | ⟨e₁,e₂⟩
      · exact .step ih e hd
      · exact .step (.step ih e₁ hx) e₂ hd

/-- A minimum cut cannot spend any vertex outside the live set. -/
theorem Minimum.live (h : Minimum E A B X) {L : Finset (Fin n)} (ha : A ⊆ L)
    (he : ∀ i j, read E i j = true → j ∈ L) : X ⊆ L := by
  have hc : Cut E A B (X ∩ L) := by
    intro i r
    apply h.1 i
    induction r with
    | start hs hd => exact .start hs (fun hx => hd (Finset.mem_inter.mpr ⟨hx,ha hs⟩))
    | step _ e hd ih => exact .step ih e (fun hx => hd (Finset.mem_inter.mpr ⟨hx,he _ _ e⟩))
  rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left (h.2 _ hc)]
  exact Finset.inter_subset_right

/-- Any minimum cut in the bypassed graph lifts, with unchanged size. -/
theorem Minimum.lift (h : Minimum (bypass E v) A B X)
    (ha : v ∉ A) (hb : v ∉ B) (hf : ¬ Forced E A B v) : Minimum E A B X := by
  have sub : X ⊆ Finset.univ.erase v := h.live
    (fun i hi => Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hi),Finset.mem_univ _⟩)
    (fun _ _ e => Finset.mem_erase.mpr ⟨((read_bypass ..).mp e).2.1,Finset.mem_univ _⟩)
  have hx : v ∉ X := fun hv => (Finset.mem_erase.mp (sub hv)).1 rfl
  simp only [Forced, not_forall] at hf
  obtain ⟨Y,hy,hv⟩ := hf
  exact ⟨(cut_bypass ha hb hx).mp h.1,
    fun Z hz => (h.2 Y ((cut_bypass ha hb hv).mpr hy.1)).trans (hy.2 Z hz)⟩

abbrev State (n : ℕ) := Table n × Finset (Fin n)

def candidates (f : Shortlist) (S T : Finset (Fin n)) (d : State n) :=
  ((d.2 \ S) \ T) \ f d.1 S T

def step (f : Shortlist) (S T : Finset (Fin n)) (d : State n) : State n :=
  match ((candidates f S T d).sort (· ≤ ·)).head? with
  | none => d
  | some v => (bypass d.1 v, d.2.erase v)

/-- At most n rounds suffice because an unsuccessful search leaves a
fixed point and a successful search reduces the number of live vertices. -/
def cover (f : Shortlist) (E : Table n) (S T : Finset (Fin n)) :=
  ((step f S T)^[n] (E,Finset.univ)).2

private def Supported (S T : Finset (Fin n)) (d : State n) :=
  S ∪ T ⊆ d.2 ∧ ∀ i j, read d.1 i j = true → j ∈ d.2

private theorem Supported.bypass {d : State n} (h : Supported S T d) (hv : v ∉ S ∪ T) :
    Supported S T (Essential.bypass d.1 v,d.2.erase v) := by
  constructor
  · exact fun i hi => Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hi),h.1 hi⟩
  · intro i j e
    obtain ⟨_,hj,e⟩ := (read_bypass ..).mp e
    exact Finset.mem_erase.mpr ⟨hj, e.elim (h.2 i j) (fun w => h.2 v j w.2)⟩

def Covers (E : Table n) (S T Z : Finset (Fin n)) : Prop :=
  S ∪ T ⊆ Z ∧ Z.card ≤ 3*(S.card+T.card)^3 ∧
    ∀ A ⊆ S, ∀ B ⊆ T, ∃ X ⊆ Z, Minimum E A B X

private theorem supported_covers {d : State n} (h : Supported S T d)
    (bound : d.2.card ≤ 3*(S.card+T.card)^3) : Covers d.1 S T d.2 := by
  refine ⟨h.1, bound, fun A ha B _ => ?_⟩
  obtain ⟨X,hx⟩ := exists_minimum d.1 A B
  exact ⟨X,hx.live (ha.trans (Finset.subset_union_left.trans h.1)) h.2,hx⟩

private theorem iterate_covers {f : Shortlist} (hf : f.Correct) (k : ℕ) (d : State n)
    (h : Supported S T d) (size : d.2.card ≤ k) :
    Covers d.1 S T ((step f S T)^[k] d).2 := by
  induction k generalizing d with
  | zero => exact supported_covers h (by omega)
  | succ k ih =>
    cases eq : (candidates f S T d).sort (· ≤ ·) with
    | nil =>
      have fix : step f S T d = d := by simp [step,eq]
      rw [Function.iterate_fixed fix]
      apply supported_covers h
      have sub : d.2 ⊆ S ∪ T ∪ f d.1 S T := by
        intro i hi
        have : i ∉ candidates f S T d := by
          rw [← Finset.mem_sort (· ≤ ·),eq]
          simp
        simp only [candidates, Finset.mem_sdiff, Finset.mem_union] at *
        tauto
      have := Finset.card_le_card sub
      have := Finset.card_union_le (S ∪ T) (f d.1 S T)
      have := Finset.card_union_le S T
      have := (hf d.1 S T).1
      have : S.card + T.card ≤ (S.card+T.card)^3 := Nat.le_self_pow (by decide) _
      omega
    | cons v vs =>
      have mem : v ∈ candidates f S T d :=
        (Finset.mem_sort (· ≤ ·)).mp (by simp [eq])
      simp only [candidates,Finset.mem_sdiff] at mem
      obtain ⟨⟨⟨hl,hs⟩,ht⟩,hn⟩ := mem
      have hv : v ∉ S ∪ T := by simp [hs,ht]
      have less := Finset.card_erase_add_one hl
      have next := ih (bypass d.1 v,d.2.erase v) (h.bypass hv)
        (show (d.2.erase v).card ≤ k by omega)
      have update : step f S T d = (bypass d.1 v,d.2.erase v) := by simp [step,eq]
      rw [Function.iterate_succ_apply, update]
      refine ⟨next.1, next.2.1, fun A ha B hb => ?_⟩
      obtain ⟨X,hz,hx⟩ := next.2.2 A ha B hb
      exact ⟨X,hz,hx.lift (fun hh => hs (ha hh)) (fun hh => ht (hb hh))
        (fun hh => hn ((hf d.1 S T).2 v hv ⟨A,ha,B,hb,hh⟩))⟩

theorem cover_correct {f : Shortlist} (hf : f.Correct) (E : Table n) (S T : Finset (Fin n)) :
    Covers E S T (cover f E S T) :=
  iterate_covers hf n (E,Finset.univ) ⟨Finset.subset_univ _,fun _ _ _ => Finset.mem_univ _⟩
    (by simp)

end OCT.Essential
