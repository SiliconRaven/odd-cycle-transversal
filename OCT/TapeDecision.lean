import OCT.OracleMachine

/-! Turn the last emitted bit into the halt answer, without introducing
any extra transitions. An empty output gives a negative answer. -/
namespace OCT.OracleMachine
open Function

private def states (P : Program) :
    Bool × Fin (P.extraStates+1) ≃ Fin (2*P.extraStates+1+1) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem states_zero (P : Program) : states P (false, 0) = 0 := by
  apply Fin.ext
  simp [states, finProdFinEquiv, finTwoEquiv]

private def mapTests {α β : Type} (f : α → β) : Tests α k → Tests β k
  | .leaf a => .leaf (f a)
  | .test a b c => .test (mapTests f a) (mapTests f b) (mapTests f c)

private theorem lookup_map {α β : Type} (f : α → β) (r : Tests α k) (s : List Symbol) :
    (mapTests f r).lookup s = f (r.lookup s) := by
  induction r generalizing s with
  | leaf => rfl
  | test a b c ha hb hc =>
    simp only [mapTests, Tests.lookup]
    rcases s.headD none with _ | (_ | _) <;> simp only [ha, hb, hc]

private def mark (P : Program) (b : Bool) (r : Rule (P.extraStates+1) (P.extraTapes+1)) :
    Rule (2*P.extraStates+1+1) (P.extraTapes+1) :=
  ⟨states P (r.emit.getD b,r.next),r.ops,r.emit⟩

/-- Two copies of each state remember the last emission. -/
def decision (P : Program) : Program where
  extraStates := 2*P.extraStates+1
  extraTapes := P.extraTapes
  halted := Vector.ofFn fun q =>
    let pair := (states P).symm q
    (P.halted.get pair.2).map (fun _ => pair.1)
  table := Vector.ofFn fun q =>
    let pair := (states P).symm q
    mapTests (mark P pair.1) (P.table.get pair.2)

private def lift (P : Program) (s : Config P) : Config (decision P) :=
  ⟨states P (s.emitted.headD false,s.state),s.tapes,s.emitted⟩

private theorem lift_start (P : Program) (xs : Bits) :
    lift P (start P xs) = start (decision P) xs := by
  simp only [lift, start, List.headD_nil, states_zero, decision]
  rfl

private theorem getVec {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn _

private theorem lift_step (P : Program) (s : Config P) :
    step (decision P) (lift P s) = lift P (step P s) := by
  simp only [lift, step, decision, getVec, Equiv.symm_apply_apply, lookup_map, mark]
  cases ((P.table.get s.state).lookup (s.tapes.toList.map Tape.head)).emit <;> rfl

private theorem lift_run (P : Program) (xs : Bits) (t : ℕ) :
    (step (decision P))^[t] (start (decision P) xs) = lift P ((step P)^[t] (start P xs)) := by
  induction t with
  | zero => exact (lift_start P xs).symm
  | succ t ih => rw [iterate_succ_apply', ih, lift_step, iterate_succ_apply']

private theorem lift_observe (P : Program) (s : Config P) :
    (decision P).halted.get (lift P s).state =
      (P.halted.get s.state).map (fun _ => s.emitted.headD false) := by
  simp only [decision, lift, getVec, Equiv.symm_apply_apply]

theorem decision_first {P : Program} {xs bs : Bits} {t : ℕ} {b : Bool}
    (h : Clock.First (motor P) (start P xs) t b)
    (he : ((step P)^[t] (start P xs)).emitted = bs) :
    Clock.First (motor (decision P)) (start (decision P) xs) t (bs.headD false) ∧
      ((step (decision P))^[t] (start (decision P) xs)).emitted = bs := by
  simp only [Clock.First, motor] at h ⊢
  refine ⟨⟨?_,fun j hj => ?_⟩,?_⟩
  · rw [lift_run, lift_observe, h.1, he]; rfl
  · rw [lift_run, lift_observe, h.2 j hj]; rfl
  · rw [lift_run]; exact he

end OCT.OracleMachine
