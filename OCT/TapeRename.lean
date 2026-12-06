import OCT.Stack

/-! Fixed register renamings preserve transition counts. Registers outside
the image keep their initial contents, so programs can share a data register
while using disjoint scratch space. -/
namespace OCT.Stack

variable {R S W : Type}

def rename (p : Cmd R) (e : R → S) : Cmd S :=
  match p with
  | .skip => .skip
  | .push i b => .push (e i) b
  | .pop i => .pop (e i)
  | .seq a b => .seq (rename a e) (rename b e)
  | .branch i a b c => .branch (e i) (rename a e) (rename b e) (rename c e)
  | .loop i a => .loop (e i) (rename a e)

private theorem rename_pick (q : Option Bool) (a b c : Cmd R) (e : R → S) :
    rename (pick q a b c) e = pick q (rename a e) (rename b e) (rename c e) := by
  cases q with
  | none => rfl
  | some d => cases d <;> rfl

variable {e : R → S} {p : Cmd R}
  {s t : Store R} {s' t' : Store S} {n : ℕ}

private theorem extend_eq (he : Function.Injective e) (ht : ∀ i, t' (e i) = t i)
    (frame : ∀ j, (∀ i, e i ≠ j) → t' j = s' j) :
    Function.extend e t s' = t' := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [he.extend_apply, ht]
  · rw [Function.extend_apply' _ _ j hj, frame j (fun i h => hj ⟨i, h⟩)]

variable [DecidableEq R] [DecidableEq S]

private theorem extend_put (he : Function.Injective e) (s : Store R) (u : Store S)
    (i : R) (a : Bits) :
    Function.extend e (put s i a) u = put (Function.extend e s u) (e i) a := by
  apply extend_eq he
  · intro j
    simp [put, Function.update_apply, he.eq_iff, he.extend_apply]
  · intro j hj
    rw [put, Function.update_of_ne (hj i).symm]
    exact Function.extend_apply' _ _ j (by simpa using hj)

private theorem exec_extend (h : Exec p s t n) (he : Function.Injective e) (u : Store S) :
    Exec (rename p e) (Function.extend e s u) (Function.extend e t u) n := by
  induction h with
  | skip => exact .skip _
  | push s i b =>
    simpa [rename, extend_put he, he.extend_apply] using Exec.push (Function.extend e s u) (e i) b
  | pop s i =>
    simpa [rename, extend_put he, he.extend_apply] using Exec.pop (Function.extend e s u) (e i)
  | seq _ _ ih ig => exact .seq ih ig
  | branch _ ih =>
    apply Exec.branch
    simpa [he.extend_apply, rename_pick] using ih
  | done hi => exact .done (by simpa [he.extend_apply] using hi)
  | more hi _ _ ih ig => exact .more (by simpa [he.extend_apply] using hi) ih ig

theorem Exec.rename (h : Exec p s t n) (he : Function.Injective e)
    (hs : ∀ i, s' (e i) = s i) (ht : ∀ i, t' (e i) = t i)
    (frame : ∀ j, (∀ i, e i ≠ j) → t' j = s' j) :
    Exec (Stack.rename p e) s' t' n := by
  have run := exec_extend h he s'
  rw [extend_eq he hs (fun _ _ => rfl), extend_eq he ht frame] at run
  exact run

theorem Within.rename (h : Within p s t n) (he : Function.Injective e)
    (hs : ∀ i, s' (e i) = s i) (ht : ∀ i, t' (e i) = t i)
    (frame : ∀ j, (∀ i, e i ≠ j) → t' j = s' j) :
    Within (Stack.rename p e) s' t' n := by
  obtain ⟨k, hk, run⟩ := h
  exact ⟨k, hk, run.rename he hs ht frame⟩

theorem Within.inl [DecidableEq W] (h : Within p s t n) (u : Store W) :
    Within (Stack.rename p Sum.inl) (Sum.elim s u) (Sum.elim t u) n := by
  refine h.rename Sum.inl_injective (fun _ => rfl) (fun _ => rfl) ?_
  rintro (i | j) hj
  · exact (hj i rfl).elim
  · rfl

theorem Within.rename_solo {r : R} {a b : Bits} (h : Within p (solo r a) (solo r b) n)
    (he : Function.Injective e) (ha : s' (e r) = a) (hempty : ∀ i, i ≠ r → s' (e i) = []) :
    Within (Stack.rename p e) s' (put s' (e r) b) n := by
  apply h.rename he
  · intro i
    by_cases hi : i = r <;> simp [solo, put, hi, ha, hempty]
  · intro i
    by_cases hi : i = r <;> simp [solo, put, hi, he.eq_iff, hempty]
  · intro j hj
    exact Function.update_of_ne (hj r).symm _ _

/-- Route the input/output register to an existing target and reserve the
right summand for this program's scratch registers. -/
def embedAt (r : R) (target : W) (i : R) : W ⊕ R :=
  if i = r then .inl target else .inr i

@[simp] theorem embedAt_self (r : R) (target : W) : embedAt r target r = .inl target := by
  simp [embedAt]

theorem embedAt_injective (r : R) (target : W) : Function.Injective (embedAt r target) := by
  intro i j
  by_cases hi : i = r <;> by_cases hj : j = r <;> simp [embedAt, hi, hj]

theorem Within.embedAt [DecidableEq W] {r : R} {target : W} {u : Store (W ⊕ R)}
    {a b : Bits} (h : Within p (solo r a) (solo r b) n)
    (ha : u (.inl target) = a) (hempty : ∀ i, u (.inr i) = []) :
    Within (Stack.rename p (Stack.embedAt r target)) u (put u (.inl target) b) n := by
  rw [← embedAt_self r target] at ha ⊢
  apply h.rename_solo (embedAt_injective r target) ha
  intro i hi
  simp [Stack.embedAt, hi, hempty]

theorem Exec.length_le (h : Exec p s t n) (i : R) : (t i).length ≤ (s i).length + n := by
  induction h with
  | skip => simp
  | push s j b => by_cases hij : i = j <;> simp [put, hij]
  | pop s j =>
    by_cases hij : i = j <;> simp [put, hij, List.length_tail]
    omega
  | seq _ _ ih ig => omega
  | branch _ ih => omega
  | done => omega
  | more _ _ _ ih ig => omega

theorem Within.length_le (h : Within p s t n) (i : R) : (t i).length ≤ (s i).length + n := by
  obtain ⟨k, hk, run⟩ := h
  exact (run.length_le i).trans (Nat.add_le_add_left hk _)

end OCT.Stack
