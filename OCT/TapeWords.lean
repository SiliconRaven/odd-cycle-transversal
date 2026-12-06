import OCT.TapeLoop

/-! Polynomial-time word and unary scalar operations by fixed stack programs. -/
namespace OCT.Stack

abbrev unary (n : ℕ) : Bits := List.replicate n true

private abbrev Reg := Fin 3
private def regs (a b : Bits) : Store Reg := put (solo 0 a) 1 b

@[local simp] private theorem regs_zero (a b) : regs a b 0 = a := by
  simp [regs, solo, put]
@[local simp] private theorem regs_one (a b) : regs a b 1 = b := by
  simp [regs, solo, put]
@[local simp] private theorem regs_two (a b) : regs a b 2 = [] := by
  simp [regs, solo, put]
@[local simp] private theorem put_zero (a b c) : put (regs a b) 0 c = regs c b := by
  simp only [regs, solo, put, Function.update_comm (by decide : (1 : Reg) ≠ 0),
    Function.update_idem]
@[local simp] private theorem put_one (a b c) : put (regs a b) 1 c = regs a c := by
  simp [regs, put, Function.update_idem]
private theorem regs_solo (a) : regs a [] = solo 0 a := by
  simp [regs, solo, put, Function.update_comm (by decide : (0 : Reg) ≠ 1)]

private def dropCmd : Cmd Reg := .loop 1 (.seq (.pop 1) (.pop 0))

private theorem drop_exec (a b : Bits) :
    Exec dropCmd (regs a b) (regs (a.drop b.length) []) (3*b.length+1) := by
  induction b generalizing a with
  | nil => simpa [dropCmd] using Exec.done (i := 1) (body := .seq (.pop 1) (.pop 0))
              (s := regs a []) (by simp)
  | cons bit b ih =>
    have h : Exec (.pop 1) (regs a (bit :: b)) (regs a b) 1 := by
      simpa using Exec.pop (regs a (bit :: b)) 1
    have g : Exec (.pop 0) (regs a b) (regs a.tail b) 1 := by
      simpa using Exec.pop (regs a b) 0
    have step := Exec.more (i := 1) (by simp) (h.seq g) (ih a.tail)
    have hd : a.tail.drop b.length = a.drop (b.length+1) := by
      cases a <;> simp
    simpa [dropCmd, hd, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step

private def countCmd (v : Bool) : Cmd Reg := .loop 1 (.seq (.pop 1) (.push 0 v))

private theorem count_exec (v : Bool) (a b : Bits) :
    Exec (countCmd v) (regs a b) (regs (List.replicate b.length v ++ a) []) (4*b.length+1) := by
  induction b generalizing a with
  | nil => simpa [countCmd] using Exec.done (i := 1) (body := .seq (.pop 1) (.push 0 v))
              (s := regs a []) (by simp)
  | cons bit b ih =>
    have h : Exec (.pop 1) (regs a (bit :: b)) (regs a b) 1 := by
      simpa using Exec.pop (regs a (bit :: b)) 1
    have g : Exec (.push 0 v) (regs a b) (regs (v :: a) b) 2 := by
      simpa using Exec.push (regs a b) 0 v
    have step := Exec.more (i := 1) (by simp) (h.seq g) (ih (v :: a))
    have hc : List.replicate (b.length+1) v ++ a = List.replicate b.length v ++ v :: a := by
      simp [List.replicate_add]
    simpa [countCmd, hc, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using step


variable {X : Type} {src a b dst : X → Bits} {i j : X → ℕ} {p q : X → Bool}

/-- Split the inputs of a linear-time binary operation into registers 0 and 1. -/
private theorem binary (ha : Poly src a) (hb : Poly src b) (op : Cmd Reg)
    (run : ∀ x, Within op (regs (a x) (b x)) (regs (dst x) [])
      (10*((a x).length+(b x).length+1))) : Poly src dst := by
  apply (ha.pair hb).trans
  have h : Computes (fun x => pack (a x) (b x)) dst
      (fun x => 50*((a x).length+(b x).length+1)) := by
    refine ⟨Reg, inferInstance, inferInstance, 0, .seq (split 0 1 2) op, fun x => ?_⟩
    have unpacked := split_run (regs (pack (a x) (b x)) []) (i := 0) (j := 1) (h := 2)
      (by decide) (by decide) (by decide) (by simp) (by simp) (regs_zero _ _)
    simp only [put_zero, put_one] at unpacked
    rw [← regs_solo, ← regs_solo]
    exact (unpacked.seq (run x)).mono (by dsimp; omega)
  exact h.poly (c := 50) (d := 1) (by intro x; simp [pack_length]; omega)

theorem Poly.append (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => a x ++ b x) := by
  apply binary hb ha (move 1 0 2)
  intro x
  have moved := move_run (regs (b x) (a x)) (i := 1) (j := 0) (h := 2)
    (by decide) (by decide) (by decide) (by simp)
  simp only [regs_one, regs_zero, put_zero, put_one] at moved
  exact moved.mono (by omega)

theorem Poly.cons (hp : Poly src (fun x => [p x])) (ha : Poly src a) :
    Poly src (fun x => p x :: a x) := hp.append ha

theorem Poly.drop (ha : Poly src a) (hi : Poly src (fun x => unary (i x))) :
    Poly src (fun x => (a x).drop (i x)) := by
  apply binary ha hi dropCmd
  intro x
  have h := drop_exec (a x) (unary (i x))
  simp only [unary, List.length_replicate] at h ⊢
  exact ⟨_, by omega, h⟩

theorem Poly.tail (ha : Poly src a) : Poly src (fun x => (a x).tail) := by
  simpa using ha.drop (Poly.constant src (unary 1))

theorem Poly.reverse (ha : Poly src a) : Poly src (fun x => (a x).reverse) := by
  apply binary (Poly.constant src []) ha (rev 1 0)
  intro x
  have moved := rev_run (regs [] (a x)) (i := 1) (j := 0) (by decide)
  simp only [regs_one, regs_zero, put_zero, put_one, List.append_nil] at moved
  exact moved.mono (by omega)

private theorem count (v : Bool) (ha : Poly src a) :
    Poly src (fun x => List.replicate (a x).length v) := by
  apply binary (Poly.constant src []) ha (countCmd v)
  intro x
  have h := count_exec v [] (a x)
  simp only [List.append_nil] at h
  exact ⟨_, by omega, h⟩

theorem Poly.length (ha : Poly src a) : Poly src (fun x => unary (a x).length) :=
  count true ha

theorem Poly.replicate (v : Bool) (hi : Poly src (fun x => unary (i x))) :
    Poly src (fun x => List.replicate (i x) v) := by
  simpa [unary] using count v hi

theorem Poly.add (hi : Poly src (fun x => unary (i x))) (hj : Poly src (fun x => unary (j x))) :
    Poly src (fun x => unary (i x + j x)) := by
  simpa only [unary, List.replicate_add] using hi.append hj

theorem Poly.sub (hi : Poly src (fun x => unary (i x))) (hj : Poly src (fun x => unary (j x))) :
    Poly src (fun x => unary (i x - j x)) := by
  simpa only [unary, List.drop_replicate] using hi.drop hj

theorem Poly.succ (hi : Poly src (fun x => unary (i x))) : Poly src (fun x => unary (i x+1)) :=
  hi.add (Poly.constant src (unary 1))

theorem Poly.pred (hi : Poly src (fun x => unary (i x))) : Poly src (fun x => unary (i x-1)) :=
  hi.sub (Poly.constant src (unary 1))

/-- A test of the top cell compiles to three statically chosen branches. -/
private def keepCmd (test : Option Bool → Bool) : Cmd Reg :=
  let act := fun v => if test v then Cmd.skip else clear 0
  .seq (.branch 1 (act none) (act (some false)) (act (some true))) (clear 1)

private theorem keep (test : Option Bool → Bool) (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => if test (b x).head? then a x else []) := by
  apply binary ha hb (keepCmd test)
  intro x
  let s := regs (a x) (b x)
  let v := (b x).head?
  let out := if test v then a x else []
  let act : Option Bool → Cmd Reg := fun w => if test w then .skip else clear 0
  have h : Within (act v) s (regs out (b x)) (2*(a x).length+1) := by
    by_cases e : test v = true
    · simp only [act, out, ite_eq_left e]
      exact ⟨0, Nat.zero_le _, .skip s⟩
    · simpa [act, out, s, e] using clear_run s 0
  have choose : pick (s 1).head? (act none) (act (some false)) (act (some true)) = act v := by
    simp only [s, regs_one, v]
    cases (b x).head? with
    | none => rfl
    | some bit => cases bit <;> rfl
  obtain ⟨n, hn, run⟩ := h
  rw [← choose] at run
  have g := clear_run (regs out (b x)) 1
  simp only [regs_one, put_one] at g
  obtain ⟨m, hm, finish⟩ := g
  exact ⟨1+n+m, by omega, (Exec.branch run).seq finish⟩

theorem Poly.chooseWord (test : Option Bool → Bool) {w : X → Bits}
    (hw : Poly src w) (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => if test (w x).head? then a x else b x) := by
  have h := (keep test ha hw).append (keep (fun v => !test v) hb hw)
  convert h using 1
  funext x
  cases test (w x).head? <;> simp

theorem Poly.ite (hp : Poly src (fun x => [p x])) (ha : Poly src a) (hb : Poly src b) :
    Poly src (fun x => if p x then a x else b x) :=
  Poly.chooseWord (fun v => v.getD false) hp ha hb

theorem Poly.classify (test : Option Bool → Bool) (ha : Poly src a) :
    Poly src (fun x => [test (a x).head?]) := by
  have h := Poly.chooseWord test ha (Poly.constant src [true]) (Poly.constant src [false])
  convert h using 1
  funext x
  cases test (a x).head? <;> rfl

theorem Poly.getD (ha : Poly src a) (hi : Poly src (fun x => unary (i x))) :
    Poly src (fun x => [(a x).getD (i x) false]) := by
  simpa only [List.getD_eq_getElem?_getD, List.head?_drop] using
    Poly.classify (fun v => v.getD false) (ha.drop hi)

theorem Poly.not (hp : Poly src (fun x => [p x])) : Poly src (fun x => [!p x]) :=
  Poly.classify (fun v => !(v.getD false)) hp

theorem Poly.and (hp : Poly src (fun x => [p x])) (hq : Poly src (fun x => [q x])) :
    Poly src (fun x => [p x && q x]) := by
  convert hp.ite hq (Poly.constant src [false]) using 1
  funext x
  cases p x <;> rfl

theorem Poly.or (hp : Poly src (fun x => [p x])) (hq : Poly src (fun x => [q x])) :
    Poly src (fun x => [p x || q x]) := by
  convert hp.ite (Poly.constant src [true]) hq using 1
  funext x
  cases p x <;> rfl

theorem Poly.le (hi : Poly src (fun x => unary (i x))) (hj : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [decide (i x ≤ j x)]) := by
  convert Poly.classify Option.isNone (hi.sub hj) using 1
  funext x
  apply congrArg (fun bit => [bit])
  apply Bool.eq_iff_iff.mpr
  simp [unary, Nat.sub_eq_zero_iff_le]

theorem Poly.beq (hi : Poly src (fun x => unary (i x))) (hj : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [i x == j x]) := by
  convert (hi.le hj).and (hj.le hi) using 1
  funext x
  apply congrArg (fun bit => [bit])
  apply Bool.eq_iff_iff.mpr
  simp [Nat.le_antisymm_iff]

/-- Count the first factor down, retaining the second and the running sum. -/
theorem Poly.mul (hi : Poly src (fun x => unary (i x))) (hj : Poly src (fun x => unary (j x))) :
    Poly src (fun x => unary (i x * j x)) := by
  apply (hi.pair hj).trans
  let input := fun x => pack (unary (i x)) (unary (j x))
  let acc := fun x k => pack (unary (j x)) (unary (k * j x))
  have init : Poly input (fun x => pack (unary (i x)) (acc x 0)) := by
    have h := Poly.refl input
    simpa [acc] using h.left.pair (h.right.pair (Poly.constant input (unary 0)))
  let current := fun z : LoopIndex i => acc z.val.1 z.val.2
  have step : Poly current (fun z => acc z.val.1 (z.val.2+1)) := by
    have h := Poly.refl current
    simpa [acc, Nat.add_mul] using h.left.pair (h.right.add h.left)
  have size (x) (k) (hk : k < i x) : (acc x k).length ≤ ((input x).length+2)^2 := by
    simp only [acc, input, pack_length, unary, List.length_replicate, Nat.pow_two]
    calc
      _ ≤ (k+2)*(j x+1) := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  exact (Poly.iterate (F := acc) init step size).right

end OCT.Stack
