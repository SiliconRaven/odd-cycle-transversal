import OCT.TapeArith

/-! Schoolbook multiplication and restoring division. Both loops read
the first word from high to low. Each round widens the accumulator and
zero-extends the second word before running the fixed ripple program. -/
namespace OCT.Stack

@[simp] theorem value_zeroes (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

@[simp] theorem value_extend (xs : Bits) : value (xs ++ [false]) = value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [value, ih]

namespace Binary

structure Stage where
  p : Bits
  y : Bits
  q : Bits

def keep (div b f : Bool) := if div then f else !b

def step (div b : Bool) (u : Stage) : Stage :=
  let p := (div && b) :: u.p
  let y := u.y ++ [false]
  let z := ripple div p y false
  ⟨if keep div b z.2 then p else z.1, y, if div then (!z.2) :: u.q else u.q⟩

def start (ys : Bits) : Stage := ⟨List.replicate ys.length false, ys, []⟩

def calcBits (div : Bool) (xs ys : Bits) := xs.foldr (step div) (start ys)

theorem step_width (div b : Bool) (u : Stage) (h : u.p.length = u.y.length) :
    (step div b u).p.length = u.p.length + 1 ∧
    (step div b u).y.length = u.y.length + 1 := by
  have hl := ripple_length div ((div && b) :: u.p) (u.y ++ [false]) false (by simp [h])
  unfold step
  dsimp only
  split <;> simp [hl]

theorem shape (div : Bool) (xs ys : Bits) :
    let u := calcBits div xs ys
    u.p.length = xs.length + ys.length ∧ u.y.length = xs.length + ys.length ∧
    u.q.length = (if div then xs.length else 0) ∧ value u.y = value ys := by
  induction xs with
  | nil => simp [calcBits, start]
  | cons b xs ih =>
    let u := calcBits div xs ys
    change (step div b u).p.length = _ ∧ (step div b u).y.length = _ ∧
      (step div b u).q.length = _ ∧ value (step div b u).y = _
    obtain ⟨hp, hy, hq, hv⟩ := ih
    obtain ⟨wp, wy⟩ := step_width div b u (hp.trans hy.symm)
    refine ⟨by rw [wp, hp]; simp; omega, by rw [wy, hy]; simp; omega, ?_, ?_⟩
    · cases div <;> simp [step, u, hq]
    · exact (value_extend _).trans hv

private theorem add_low (ps ys : Bits) (h : ps.length = ys.length)
    (ht : value ps + value ys < 2 ^ ps.length) :
    value (ripple false ps ys false).1 = value ps + value ys := by
  have he := ripple_plus ps ys false h
  rw [BitWork.plus_spec _ _ _ _ (value_lt _) (by rw [h]; exact value_lt _) (by decide)] at he
  cases hf : (ripple false ps ys false).2 <;> simp [hf] at he <;> omega

theorem mul_val (xs ys : Bits) :
    value (calcBits false xs ys).p = value xs * value ys := by
  induction xs with
  | nil => simp [calcBits, start, value]
  | cons b xs ih =>
    let u := calcBits false xs ys
    obtain ⟨hp, hy, _, hv⟩ := shape false xs ys
    change value (step false b u).p = _
    cases b with
    | false => simp [step, keep, value, u, ih, mul_assoc]
    | true =>
      have ht : value (false :: u.p) + value (u.y ++ [false]) =
          value (true :: xs) * value ys := by
        simp [value, u, ih, hv, add_mul, mul_assoc]
      change value (ripple false (false :: u.p) (u.y ++ [false]) false).1 = _
      rw [add_low _ _ (by simp [u, hp, hy]), ht]
      rw [ht, List.length_cons, hp, show xs.length + ys.length + 1 =
        (true :: xs).length + ys.length by simp; omega, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (value_lt _) (value_lt _)

private theorem sub_low (ps ys : Bits) (h : ps.length = ys.length) :
    let z := ripple true ps ys false
    (z.2 = false ↔ value ys ≤ value ps) ∧
    (z.2 = false → value z.1 = value ps - value ys) := by
  have he := ripple_minus ps ys false h
  have hb := BitWork.trySub_spec ps.length (value ps) (value ys)
    (value_lt _) (by rw [h]; exact value_lt _)
  dsimp only at he hb ⊢
  change _ = BitWork.minus _ _ _ 0 at he
  rw [← he] at hb
  cases hf : (ripple true ps ys false).2 <;> simpa [hf] using hb

theorem div_inv (xs ys : Bits) (hy : 0 < value ys) :
    let u := calcBits true xs ys
    value u.p + value ys * value u.q = value xs ∧ value u.p < value ys := by
  induction xs with
  | nil => simp [calcBits, start, value, hy]
  | cons b xs ih =>
    let u := calcBits true xs ys
    obtain ⟨hp, hw, _, hv⟩ := shape true xs ys
    change value u.p + value ys * value u.q = value xs ∧ value u.p < value ys at ih
    let ps := b :: u.p
    let z := ripple true ps (u.y ++ [false]) false
    have he : value ps + 2 * (value ys * value u.q) = value (b :: xs) := by
      simp only [ps, value]; omega
    have hb : value ps < 2 * value ys := by
      have : b.toNat < 2 := by cases b <;> decide
      simp only [ps, value]; omega
    have hc := sub_low ps (u.y ++ [false]) (by simp [ps, u, hp, hw])
    rw [value_extend, hv] at hc
    change (z.2 = false ↔ value ys ≤ value ps) ∧
      (z.2 = false → value z.1 = value ps - value ys) at hc
    change value (if z.2 then ps else z.1) + value ys * value ((!z.2) :: u.q) =
      value (b :: xs) ∧ value (if z.2 then ps else z.1) < value ys
    cases hf : z.2 with
    | false =>
      have := hc.1.mp hf
      change value z.1 + value ys * (2 * value u.q + 1) = _ ∧ value z.1 < _
      rw [hc.2 hf, mul_add, mul_one, mul_left_comm (value ys) 2]
      omega
    | true =>
      have : ¬ value ys ≤ value ps := by intro e; simp [hc.1.mpr e] at hf
      change value ps + value ys * (2 * value u.q) = _ ∧ value ps < _
      rw [mul_left_comm (value ys) 2]
      omega

end Binary

def timesBits (xs ys : Bits) := (Binary.calcBits false xs ys).p

def divBits (xs ys : Bits) :=
  let u := Binary.calcBits true xs ys
  (u.q, u.p)

@[simp] theorem timesBits_length (xs ys : Bits) :
    (timesBits xs ys).length = xs.length + ys.length := (Binary.shape false xs ys).1

@[simp] theorem divBits_length (xs ys : Bits) :
    (divBits xs ys).1.length = xs.length ∧
    (divBits xs ys).2.length = xs.length + ys.length :=
  ⟨(Binary.shape true xs ys).2.2.1, (Binary.shape true xs ys).1⟩

theorem timesBits_spec (xs ys : Bits) :
    value (timesBits xs ys) = value xs * value ys := Binary.mul_val xs ys

theorem divBits_spec (xs ys : Bits) (h : 0 < value ys) :
    (value (divBits xs ys).1, value (divBits xs ys).2) =
      (value xs / value ys, value xs % value ys) := by
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique h).mpr (Binary.div_inv xs ys h)
  exact Prod.ext hq.symm hr.symm

theorem timesBits_bitWork (xs ys : Bits) :
    value (timesBits xs ys) = BitWork.times ys.length xs.length (value xs) (value ys) :=
  (timesBits_spec xs ys).trans (BitWork.times_spec _ _ _ _ (value_lt _) (value_lt _)).1.symm

theorem divBits_bitWork (xs ys : Bits) (h : 0 < value ys) :
    (value (divBits xs ys).1, value (divBits xs ys).2) =
      BitWork.divide ys.length xs.length (value xs) (value ys) :=
  (divBits_spec xs ys h).trans (BitWork.divide_spec _ _ _ _ (value_lt _) (value_lt _) h).symm

namespace Binary
open Reg

private def regs (p y q a r f c t : Bits) : Store Reg
  | lhs => p
  | aux => y
  | quot => q
  | arg => a
  | rhs => r
  | flag => f
  | acc => c
  | tmp => t

@[simp] private theorem put_regs (p y q a r f c t v : Bits) (i : Reg) :
    put (regs p y q a r f c t) i v =
      match i with
      | lhs => regs v y q a r f c t
      | aux => regs p v q a r f c t
      | quot => regs p y v a r f c t
      | arg => regs p y q v r f c t
      | rhs => regs p y q a v f c t
      | flag => regs p y q a r v c t
      | acc => regs p y q a r f v t
      | tmp => regs p y q a r f c v := by
  funext j; cases i <;> cases j <;> rfl

@[simp] private theorem st_regs (p y q a r f c t x z b u : Bits) :
    st x z b u (regs p y q a r f c t) = regs x y q a z b u t := by
  funext i; cases i <;> rfl

private theorem pushW (s : Store Reg) (i : Reg) (b : Bool) :
    Within (.push i b) s (put s i (b :: s i)) 2 := ⟨2, le_rfl, .push _ _ _⟩

private theorem popW (s : Store Reg) (i : Reg) :
    Within (.pop i) s (put s i (s i).tail) 1 := ⟨1, le_rfl, .pop _ _⟩

private theorem readW {i : Reg} {k : Bool → Cmd Reg} {s t : Store Reg} {b n}
    (h : (s i).head? = some b) (run : Within (k b) s t n) :
    Within (read i k) s t (1 + n) := by
  obtain ⟨m, hm, r⟩ := run
  exact ⟨1 + m, by omega, read_run h r⟩

private def setup : Cmd Reg :=
  .seq (unpack aux lhs tmp) (.seq (rev lhs arg) (.seq (copy aux rhs tmp)
    (.loop rhs (.seq (.pop rhs) (.push lhs false)))))

private theorem zero_run (r p a y : Bits) :
    Exec (.loop rhs (.seq (.pop rhs) (.push lhs false)))
      (regs p y [] a r [] [] []) (regs (List.replicate r.length false ++ p) y [] a [] [] [] [])
      (4*r.length+1) := by
  induction r generalizing p with
  | nil => exact .done rfl
  | cons b r ih =>
    have h₁ := Exec.pop (regs p y [] a (b::r) [] [] []) rhs
    have h₂ := Exec.push (regs p y [] a r [] [] []) lhs false
    simp [regs] at h₁ h₂
    have h := Exec.more (i := rhs) (by simp [regs]) (h₁.seq h₂) (ih (false :: p))
    simpa [List.replicate_succ', Nat.mul_succ, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using h

private def state (u : Stage) (a : Bits) := regs u.p u.y u.q a [] [] [] []

@[simp] private theorem solo_aux (x : Bits) : solo aux x = regs [] x [] [] [] [] [] [] := by
  funext i; cases i <;> rfl

private theorem setup_run (xs ys : Bits) :
    Within setup (solo aux (pack xs ys)) (state (start ys) xs.reverse)
      (20 * (xs.length + ys.length + 1)) := by
  have h₁ := unpack_run (solo aux (pack xs ys)) (show aux ≠ lhs by decide)
    (show aux ≠ tmp by decide) (show lhs ≠ tmp by decide) rfl rfl (a := xs) (b := ys) rfl
  have h₂ := rev_run (regs xs ys [] [] [] [] [] []) (show lhs ≠ arg by decide)
  have h₃ := copy_run (regs [] ys [] xs.reverse [] [] [] []) (show aux ≠ rhs by decide)
    (show aux ≠ tmp by decide) (show rhs ≠ tmp by decide) rfl
  have h₄ : Within _ _ _ _ := ⟨_, le_rfl, zero_run ys [] xs.reverse ys⟩
  simp [regs] at h₁ h₂ h₃ h₄
  rw [solo_aux]
  exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega)

private def trial (div b : Bool) : Cmd Reg :=
  .seq (.pop arg) (.seq (.push lhs (div && b))
    (.seq (rev aux tmp) (.seq (.push tmp false) (.seq (rev tmp aux)
      (.seq (copy aux rhs tmp) (.seq (copy lhs tmp acc)
        (.seq (.push flag false) (.loop lhs (cell div)))))))))

private theorem trial_run (div b : Bool) (u : Stage) (a : Bits) (h : u.p.length = u.y.length) :
    let p := (div && b) :: u.p
    let y := u.y ++ [false]
    let z := ripple div p y false
    Within (trial div b) (state u (b :: a)) (regs [] y u.q a [] [z.2] z.1.reverse p)
      (60 * (u.p.length + 1)) := by
  let p := (div && b) :: u.p
  let y := u.y ++ [false]
  have h₀ := popW (state u (b::a)) arg
  have h₁ := pushW (state u a) lhs (div && b)
  have h₂ := rev_run (regs p u.y u.q a [] [] [] []) (show aux ≠ tmp by decide)
  have h₃ := pushW (regs p [] u.q a [] [] [] u.y.reverse) tmp false
  have h₄ := rev_run (regs p [] u.q a [] [] [] (false :: u.y.reverse))
    (show tmp ≠ aux by decide)
  have h₅ := copy_run (regs p y u.q a [] [] [] []) (show aux ≠ rhs by decide)
    (show aux ≠ tmp by decide) (show rhs ≠ tmp by decide) rfl
  have h₆ := copy_run (regs p y u.q a y [] [] []) (show lhs ≠ tmp by decide)
    (show lhs ≠ acc by decide) (show tmp ≠ acc by decide) rfl
  have h₇ := pushW (regs p y u.q a y [] [] p) flag false
  have h₈ : Within _ _ _ _ := ⟨_, le_rfl, ripple_run div p y (by simp [p, y, h])
    false [] (regs p y u.q a y [false] [] p)⟩
  simp [regs, state, List.reverse_cons] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  refine (h₀.seq (h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq h₈)))))))).mono ?_
  simp only [p, y, List.length_cons, List.length_append, List.length_nil]
  omega

/-- Select the original shifted word on a zero multiplier bit or a borrow. -/
private def selectWord (save : Bool) : Cmd Reg :=
  if save then .seq (clear acc) (.seq (rev tmp acc) (rev acc lhs))
  else .seq (clear tmp) (rev acc lhs)

private theorem select_run (save : Bool) (p y q a z : Bits) (hl : z.length = p.length) :
    Within (selectWord save) (regs [] y q a [] [] z.reverse p)
      (regs (if save then p else z) y q a [] [] [] []) (12 * p.length + 3) := by
  cases save with
  | false =>
    have h₁ := clear_run (regs [] y q a [] [] z.reverse p) tmp
    have h₂ := rev_run (regs [] y q a [] [] z.reverse []) (show acc ≠ lhs by decide)
    simp [regs] at h₁ h₂
    exact (h₁.seq h₂).mono (by omega)
  | true =>
    have h₁ := clear_run (regs [] y q a [] [] z.reverse p) acc
    have h₂ := rev_run (regs [] y q a [] [] [] p) (show tmp ≠ acc by decide)
    have h₃ := rev_run (regs [] y q a [] [] p.reverse []) (show acc ≠ lhs by decide)
    simp [regs] at h₁ h₂ h₃
    exact (h₁.seq (h₂.seq h₃)).mono (by omega)

private def settle (div b f : Bool) : Cmd Reg :=
  .seq (.pop flag) (.seq (selectWord (keep div b f)) (if div then .push quot (!f) else .skip))

private theorem settle_run (div b f : Bool) (p y q a z : Bits) (hl : z.length = p.length) :
    Within (settle div b f) (regs [] y q a [] [f] z.reverse p)
      (regs (if keep div b f then p else z) y (if div then (!f) :: q else q) a [] [] [] [])
      (12 * p.length + 6) := by
  let v := if keep div b f then p else z
  have h₁ := popW (regs [] y q a [] [f] z.reverse p) flag
  have h₂ := select_run (keep div b f) p y q a z hl
  have h₃ : Within (if div then .push quot (!f) else .skip) (regs v y q a [] [] [] [])
      (regs v y (if div then (!f) :: q else q) a [] [] [] []) 2 := by
    cases div with
    | false => exact ⟨0, by decide, .skip _⟩
    | true => simpa [regs] using pushW (regs v y q a [] [] [] []) quot (!f)
  simp [regs] at h₁
  exact (h₁.seq (h₂.seq h₃)).mono (by omega)

private def round (div : Bool) :=
  read arg fun b => .seq (trial div b) (read flag (settle div b))

private theorem round_run (div b : Bool) (u : Stage) (a : Bits) (h : u.p.length = u.y.length) :
    Within (round div) (state u (b :: a)) (state (step div b u) a)
      (80 * (u.p.length + 1)) := by
  let p := (div && b) :: u.p
  let y := u.y ++ [false]
  let z := ripple div p y false
  have h₁ := trial_run div b u a h
  have h₂ := settle_run div b z.2 p y u.q a z.1 (ripple_length _ _ _ _ (by simp [p, y, h]))
  have h₃ := h₁.seq (readW (i := flag) (k := settle div b) rfl h₂)
  refine (readW (i := arg) (k := fun bit => .seq (trial div bit) (read flag (settle div bit)))
    (b := b) rfl h₃).mono ?_
  simp only [p, List.length_cons]
  omega

private theorem rounds_run (div : Bool) (a : Bits) (u : Stage) (k : ℕ)
    (h : u.p.length = u.y.length) (hk : u.p.length + a.length ≤ k) :
    Within (.loop arg (round div)) (state u a)
      (state (a.foldl (fun v b => step div b v) u) []) ((80*k+1)*a.length+1) := by
  induction a generalizing u with
  | nil => exact ⟨1, by simp, .done rfl⟩
  | cons b a ih =>
    obtain ⟨hp, hy⟩ := step_width div b u h
    obtain ⟨n, hn, h₁⟩ := round_run div b u a h
    simp only [List.length_cons] at hk
    obtain ⟨m, hm, h₂⟩ := ih (step div b u) (by omega) (by omega)
    exact ⟨_, by rw [List.length_cons, Nat.mul_succ]; omega,
      .more (by simp [state, regs]) h₁ h₂⟩

private theorem main_run (div : Bool) (xs ys : Bits) :
    Within (.loop arg (round div)) (state (start ys) xs.reverse)
      (state (calcBits div xs ys) []) ((80*(xs.length + ys.length)+1)*xs.length+1) := by
  have h := rounds_run div xs.reverse (start ys) (xs.length + ys.length)
    (by simp [start]) (by simp [start, Nat.add_comm])
  simpa [calcBits, List.foldl_reverse] using h

private def finish (div : Bool) : Cmd Reg :=
  .seq (clear aux) (.seq (rev lhs tmp) (.seq (rev tmp aux)
    (if div then wrap quot aux tmp else clear quot)))

private def answer (div : Bool) (u : Stage) : Bits := if div then pack u.q u.p else u.p

private theorem finish_run (div : Bool) (u : Stage) :
    Within (finish div) (state u []) (solo aux (answer div u))
      (2*u.y.length + 10*u.p.length + 12*u.q.length + 7) := by
  have h₁ := clear_run (state u []) aux
  have h₂ := rev_run (regs u.p [] u.q [] [] [] [] []) (show lhs ≠ tmp by decide)
  have h₃ := rev_run (regs [] [] u.q [] [] [] [] u.p.reverse) (show tmp ≠ aux by decide)
  simp [regs, state] at h₁ h₂ h₃
  cases div with
  | false =>
    have h₄ := clear_run (regs [] u.p u.q [] [] [] [] []) quot
    simp [regs] at h₄
    rw [solo_aux]
    exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega)
  | true =>
    have h₄ := wrap_run (regs [] u.p u.q [] [] [] [] []) (show quot ≠ aux by decide)
      (show quot ≠ tmp by decide) (show aux ≠ tmp by decide) rfl
    simp [regs] at h₄
    rw [solo_aux]
    exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by omega)

def schoolbook (div : Bool) := Cmd.seq setup (.seq (.loop arg (round div)) (finish div))

/-- The same allowance covers multiplication and both outputs of division,
even including input decoding, output encoding and clearing scratch tapes. -/
theorem schoolbook_run (div : Bool) (xs ys : Bits) (w : ℕ)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    Within (schoolbook div) (solo aux (pack xs ys))
      (solo aux (if div then pack (divBits xs ys).1 (divBits xs ys).2 else timesBits xs ys))
      ((if div then BitWork.Op.quot else .times).ticks w) := by
  have run := (setup_run xs ys).seq ((main_run div xs ys).seq
    (finish_run div (calcBits div xs ys)))
  have out : answer div (calcBits div xs ys) =
      if div then pack (divBits xs ys).1 (divBits xs ys).2 else timesBits xs ys := by
    cases div <;> rfl
  rw [out] at run
  refine run.mono ?_
  obtain ⟨hp, he, hq, _⟩ := shape div xs ys
  rw [hp, he, hq]
  have hm : (80*(xs.length+ys.length)+1)*xs.length ≤ (160*w+1)*w :=
    Nat.mul_le_mul (by omega) hx
  have ht : (if div then BitWork.Op.quot else .times).ticks w =
      (160*w+1)*w + 96*w^2 + 767*w + 512 := by
    cases div <;> simp [BitWork.Op.ticks, BitWork.sweep] <;> ring
  rw [ht]
  split <;> omega

theorem poly_schoolbook {X : Type} (div : Bool) (xs ys : X → Bits) :
    Poly (fun x => pack (xs x) (ys x)) (fun x =>
      if div then pack (divBits (xs x) (ys x)).1 (divBits (xs x) (ys x)).2
      else timesBits (xs x) (ys x)) := by
  let op := if div then BitWork.Op.quot else .times
  let w := fun x => (pack (xs x) (ys x)).length
  apply Computes.poly (c := 1024) (d := 2) (b := fun x => op.ticks (w x))
  · exact ⟨Reg, inferInstance, inferInstance, aux, schoolbook div,
      fun x => schoolbook_run div (xs x) (ys x) (w x) (by simp [w]; omega) (by simp [w])⟩
  · intro x
    refine (op.ticks_le (w x)).trans ?_
    unfold BitWork.word
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (by decide : 1 ≤ 2) _) _)

end Binary

theorem poly_timesBits {X : Type} (xs ys : X → Bits) :
    Poly (fun x => pack (xs x) (ys x)) (fun x => timesBits (xs x) (ys x)) :=
  Binary.poly_schoolbook false xs ys

theorem poly_divBits {X : Type} (xs ys : X → Bits) :
    Poly (fun x => pack (xs x) (ys x)) (fun x =>
      pack (divBits (xs x) (ys x)).1 (divBits (xs x) (ys x)).2) :=
  Binary.poly_schoolbook true xs ys

end OCT.Stack
