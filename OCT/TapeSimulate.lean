import OCT.OracleMachine
import OCT.TapeWords

/-! A fixed finite multitape table can itself be run by a bit-stack
program, with polynomial cost in the input length and the unary timeout. -/
namespace OCT.Stack
open OracleMachine (Symbol Move Tape Program Config Rule start step motor)
open Function

namespace MachineCode

variable {P : Program}
abbrev State (P : Program) := Fin (P.extraStates+1)
abbrev Slot (P : Program) := Fin (P.extraTapes+1)

/-- The lists on either side of a tape head use two bits per symbol,
preserving internal blanks. The trailing bit also allows a simple load. -/
def digit (a : Symbol) : Bits := [a.isSome, a.getD false]
def word (xs : List Symbol) := xs.flatMap digit ++ [false]
def tape (s : Tape) := pack (word s.left) (pack s.head.toList (word s.right))

def slots {α : Type} (is : List α) (f : α → Bits) := is.foldr (fun i b => pack (f i) b) []

def code (s : Config P) :=
  pack (List.replicate s.state.val true)
    (pack s.emitted (slots (List.finRange _) (fun i => tape (s.tapes.get i))))

@[simp] theorem word_cons (a : Symbol) (xs : List Symbol) :
    word (a :: xs) = digit a ++ word xs := by simp [word, List.append_assoc]

@[simp] theorem word_map (xs : Bits) : word (xs.map some) = pack xs [] := by
  induction xs <;> simp_all [digit, word, pack]

theorem word_length (xs : List Symbol) : (word xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [digit, ih]; omega

theorem tape_growth (s : Tape) (v : Symbol × Move) :
    (tape (s.apply v)).length ≤ (tape s).length + 6 := by
  have hd (a : Symbol) : a.toList.length ≤ 1 := by cases a <;> simp
  have := hd (s.apply v).head
  rcases v with ⟨a, _ | _ | _⟩ <;>
    simp only [tape, pack_length, Tape.apply, word_length, List.length_tail,
      List.length_cons] at * <;> omega

theorem slots_growth {α : Type} (is : List α) (f g : α → Bits) (m : ℕ)
    (h : ∀ i, (g i).length ≤ (f i).length + m) :
    (slots is g).length ≤ (slots is f).length + is.length * (2*m) := by
  induction is with
  | nil => simp [slots]
  | cons i is ih =>
    have hi := h i
    change (pack (g i) (slots is g)).length ≤ (pack (f i) (slots is f)).length + _
    rw [pack_length, pack_length, List.length_cons, Nat.add_mul]
    omega

def growth (P : Program) := 2 * P.extraStates + 2 + (P.extraTapes+1)*12

@[simp] private theorem getVec {α : Type} {n} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn _

theorem step_growth (s : Config P) :
    (code (step P s)).length ≤ (code s).length + growth P := by
  let rule := (P.table.get s.state).lookup (s.tapes.toList.map Tape.head)
  have te (i : Slot P) : (step P s).tapes.get i = (s.tapes.get i).apply (rule.ops.get i) := by
    simp only [step, rule, getVec]
  have out : (step P s).emitted.length ≤ s.emitted.length+1 := by
    unfold step
    dsimp only
    split <;> simp
  have b := slots_growth (List.finRange (P.extraTapes+1))
    (fun i => tape (s.tapes.get i)) (fun i => tape ((step P s).tapes.get i)) 6
    (by intro i; rw [te]; exact tape_growth _ _)
  have q := (step P s).state.isLt
  simp only [List.length_finRange] at b
  simp only [growth, code, pack_length, List.length_replicate]
  omega

abbrev tick (P : Program) : Config P → Config P := Clock.tick (motor P)

theorem tick_growth (s : Config P) :
    (code (tick P s)).length ≤ (code s).length + growth P := by
  unfold tick Clock.tick motor
  split
  · exact step_growth s
  · exact Nat.le_add_right ..

theorem iter_growth (s : Config P) (i : ℕ) :
    (code ((tick P)^[i] s)).length ≤ (code s).length + growth P * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', Nat.mul_succ]
    have := tick_growth ((tick P)^[i] s)
    omega


variable {X α : Type} {src : X → Bits}

theorem slots_build (is : List α) (f : X → α → Bits)
    (h : ∀ i, Poly src (fun x => f x i)) : Poly src (fun x => slots is (f x)) := by
  induction is with
  | nil => exact Poly.constant src []
  | cons i is ih => exact (h i).pair ih

theorem slots_get (is : List α) (f : X → α → Bits)
    (h : Poly src (fun x => slots is (f x))) (i : α) (hi : i ∈ is) :
    Poly src (fun x => f x i) := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    change Poly src (fun x => pack (f x j) (slots is (f x))) at h
    rcases List.mem_cons.mp hi with e|hi
    · subst i; exact h.left
    · exact ih h.right hi

theorem tape_get {s : X → Config P} (h : Poly src (fun x => code (s x))) (i : Slot P) :
    Poly src (fun x => tape ((s x).tapes.get i)) := by
  unfold code at h
  exact slots_get _ _ h.right.right i (List.mem_finRange i)

theorem word_tail {s : X → List Symbol} (h : Poly src (fun x => word (s x))) :
    Poly src (fun x => word (s x).tail) := by
  have g := Poly.chooseWord Option.isNone h.tail (Poly.constant src [false]) h.tail.tail
  refine g.congr (fun _ => rfl) (fun x => ?_)
  cases s x <;> simp [word, digit]

theorem word_head {s : X → List Symbol} (h : Poly src (fun x => word (s x))) :
    Poly src (fun x => ((s x).headD none).toList) := by
  have g := Poly.chooseWord (·.getD false) h (Poly.classify (·.getD false) h.tail)
    (Poly.constant src [])
  refine g.congr (fun _ => rfl) (fun x => ?_)
  rcases s x with _ | ⟨_ | b, xs⟩ <;> simp [word, digit]

theorem word_push {s : X → List Symbol} (h : Poly src (fun x => word (s x))) (a : Symbol) :
    Poly src (fun x => word (a :: s x)) := by
  simpa only [word_cons] using (Poly.constant src (digit a)).append h

theorem tape_apply {s : X → Tape} (h : Poly src (fun x => tape (s x))) (op : Symbol × Move) :
    Poly src (fun x => tape ((s x).apply op)) := by
  unfold tape at h ⊢
  have l := h.left
  have r := h.right.right
  rcases op with ⟨a, _ | _ | _⟩
  · exact (word_tail l).pair ((word_head l).pair (word_push r a))
  · exact l.pair ((Poly.constant src a.toList).pair r)
  · exact (word_push l a).pair ((word_head r).pair (word_tail r))

theorem tape_load {xs : X → Bits} (h : Poly src xs) :
    Poly src (fun x => tape (Tape.load (xs x))) := by
  have hd := Poly.chooseWord Option.isNone h (Poly.constant src []) (Poly.classify (·.getD false) h)
  have head : Poly src (fun x => (xs x).head?.toList) := by
    refine hd.congr (fun _ => rfl) (fun x => ?_)
    cases xs x <;> simp
  simp only [tape, Tape.load, word_map]
  exact (Poly.constant src (word [])).pair (head.pair (h.tail.pair (Poly.constant src [])))

theorem code_start {xs : X → Bits} (h : Poly src xs) (P : Program) :
    Poly src (fun x => code (start P (xs x))) := by
  simp only [code, start, getVec]
  apply (Poly.constant src []).pair
  apply (Poly.constant src []).pair
  apply slots_build
  intro i
  by_cases he : i.val = 0
  · simpa [he] using tape_load h
  · simpa [he] using Poly.constant src (tape (Tape.load []))

/-- The finite control can be expanded at compile time. -/
theorem select_state {n : ℕ} {q : X → Fin n}
    (h : Poly src (fun x => unary (q x).val))
    (f : Fin n → X → Bits) (hf : ∀ i, Poly src (f i)) :
    Poly src (fun x => f (q x) x) := by
  have go (is : List (Fin n)) :
      ∃ dst, Poly src dst ∧ ∀ x, q x ∈ is → dst x = f (q x) x := by
    induction is with
    | nil => exact ⟨_, Poly.constant src [], by simp⟩
    | cons i is ih =>
      obtain ⟨d,hd,ok⟩ := ih
      have test := h.beq (Poly.constant src (unary i.val))
      refine ⟨_, test.ite (hf i) hd, fun x hx => ?_⟩
      by_cases e : q x = i
      · simp [e]
      · have ne : (q x).val ≠ i.val := fun hy => e (Fin.ext hy)
        simpa [ne] using ok x ((List.mem_cons.mp hx).resolve_left e)
  obtain ⟨d,hd,ok⟩ := go (List.finRange n)
  exact hd.congr (fun _ => rfl) (fun x => ok x (List.mem_finRange _))

theorem select_tests {β : Type} {n : ℕ} (table : OracleMachine.Tests α n)
    (is : List β) (heads : X → β → Symbol)
    (hs : ∀ i, Poly src (fun x => (heads x i).toList))
    (f : α → X → Bits) (hf : ∀ a, Poly src (f a)) :
    Poly src (fun x => f (table.lookup (is.map (heads x))) x) := by
  induction table generalizing is with
  | leaf a => exact hf a
  | test e z o he hz ho =>
    cases is with
    | nil => exact he []
    | cons i is =>
      have nonempty := Poly.chooseWord (·.getD false) (hs i) (ho is) (hz is)
      have h := Poly.chooseWord Option.isNone (hs i) (he is) nonempty
      refine h.congr (fun _ => rfl) (fun x => ?_)
      simp only [List.map_cons, OracleMachine.Tests.lookup, List.headD_cons, List.tail_cons]
      rcases heads x i with _ | (_ | _) <;> rfl

def applyRule (r : Rule (P.extraStates+1) (P.extraTapes+1)) (s : Config P) : Config P :=
  ⟨r.next, Vector.ofFn fun i => (s.tapes.get i).apply (r.ops.get i),
    r.emit.toList ++ s.emitted⟩

theorem apply_poly (r : Rule (P.extraStates+1) (P.extraTapes+1)) :
    Poly (@code P) (fun s => code (applyRule r s)) := by
  have h := Poly.refl (@code P)
  have out : Poly (@code P) (fun s => s.emitted) := h.right.left
  simp only [applyRule, code, getVec]
  apply (Poly.constant _ (unary r.next.val)).pair
  apply ((Poly.constant _ r.emit.toList).append out).pair
  apply slots_build
  exact fun i => tape_apply (tape_get h i) (r.ops.get i)

theorem heads_eq (s : Config P) :
    (List.finRange (P.extraTapes+1)).map (fun i => (s.tapes.get i).head) =
      s.tapes.toList.map Tape.head := by
  have he : Vector.ofFn s.tapes.get = s.tapes := by
    apply Vector.ext
    intro i hi
    exact Vector.getElem_ofFn hi
  conv_rhs => rw [← he, Vector.toList_ofFn, List.map_ofFn, List.ofFn_eq_map]
  rfl

theorem step_poly (P : Program) : Poly (@code P) (fun s => code (step P s)) := by
  let heads := fun (s : Config P) i => (s.tapes.get i).head
  have h := Poly.refl (@code P)
  have hh (i) : Poly (@code P) (fun s => (heads s i).toList) := (tape_get h i).right.left
  have choose (q : State P) := select_tests (P.table.get q) (List.finRange _) heads hh
    (fun r s => code (applyRule r s)) apply_poly
  have g := select_state h.left _ choose
  refine g.congr (fun _ => rfl) (fun s => ?_)
  dsimp only [heads]
  rw [heads_eq]
  unfold step applyRule
  dsimp only
  cases ((P.table.get s.state).lookup (s.tapes.toList.map Tape.head)).emit <;> rfl

theorem status_poly (P : Program) :
    Poly (@code P) (fun s => (P.halted.get s.state).toList) :=
  select_state (Poly.refl (@code P)).left (fun q _ => (P.halted.get q).toList)
    (fun _ => Poly.constant _ _)

theorem tick_poly (P : Program) : Poly (@code P) (fun s => code (tick P s)) := by
  have h := Poly.chooseWord Option.isNone (status_poly P) (step_poly P) (Poly.refl (@code P))
  refine h.congr (fun _ => rfl) (fun s => ?_)
  unfold tick Clock.tick motor
  cases e : P.halted.get s.state <;> simp [e]

theorem run_poly (P : Program) {xs : X → Bits} {t : X → ℕ}
    (ht : Poly src (fun x => unary (t x))) (hi : Poly src xs) :
    Poly src (fun x => code ((tick P)^[t x] (start P (xs x)))) := by
  let F (x : X) (i : ℕ) := code ((tick P)^[i] (start P (xs x)))
  have init := code_start hi P
  have next := (tick_poly P).reindex
    (fun z : LoopIndex t => (tick P)^[z.val.2] (start P (xs z.val.1)))
  have go : Poly (fun z : LoopIndex t => F z.val.1 z.val.2)
      (fun z => F z.val.1 (z.val.2+1)) := by
    simpa only [F, iterate_succ_apply'] using next
  obtain ⟨d,hd⟩ := init.size
  obtain ⟨e,he⟩ := ht.size
  let c := Nat.log 2 (growth P) + 1
  apply Poly.iterate (F := F) (ht.pair init) go (d := max d (c+e)+1)
  intro x i lt
  let q := (src x).length+2
  have hq : 2 ≤ q := by unfold q; omega
  have a : Resources.Within q d (code (start P (xs x))).length :=
    (Nat.le_add_right _ 2).trans (hd x)
  have g := Resources.Within.constant hq (growth P)
  have b : Resources.Within q e i := by
    have h := he x
    simp only [unary, List.length_replicate] at h
    exact (show i ≤ t x + 2 by omega).trans h
  exact (iter_growth _ _).trans (a.add (g.mul b) hq)

end MachineCode

variable {X : Type} {src dst : X → Bits}

/-- First component is empty on timeout, or the singleton Boolean answer.
Second is the emitted stream in the machine's stored (reversed) order. -/
theorem Poly.simulate (P : Program) {t : X → ℕ} {xs : X → Bits}
    (ht : Poly src (fun x => unary (t x))) (hi : Poly src xs) :
    Poly src (fun x =>
      let s := start P (xs x)
      let r := Clock.simulate (motor P) (t x) s
      pack r.answer.toList ((step P)^[r.steps] s).emitted) := by
  let state := fun x => (MachineCode.tick P)^[t x] (start P (xs x))
  have h := MachineCode.run_poly P ht hi
  have ans := h.trans ((MachineCode.status_poly P).reindex state)
  refine (ans.pair h.right.left).congr (fun _ => rfl) (fun x => ?_)
  obtain ⟨eq,ok⟩ := Clock.simulate_tick (motor P) (t x) (start P (xs x))
  exact congrArg₂ pack (congrArg Option.toList ok.symm) (congrArg Config.emitted eq.symm)

/-- A polynomial bound for a fixed machine is sufficient to implement its
entire output as a polynomial-time stack computation. -/
theorem Poly.of_machine (P : Program) (e : ℕ)
    (run : ∀ x, ∃ k ≤ ((src x).length+2)^e, ∃ b,
      Clock.First (motor P) (start P (src x)) k b ∧
      ((step P)^[k] (start P (src x))).emitted = (dst x).reverse) : Poly src dst := by
  have fuel (d : ℕ) : Poly src (fun x => unary (((src x).length+2)^d)) := by
    induction d with
    | zero => exact Poly.constant src (unary 1)
    | succ d ih =>
      simpa only [pow_succ] using ih.mul ((Poly.refl src).length.add (Poly.constant src (unary 2)))
  have h := Poly.simulate P (fuel e) (Poly.refl src)
  refine h.right.reverse.congr (fun _ => rfl) (fun x => ?_)
  obtain ⟨k,hk,b,first,emit⟩ := run x
  simp only [Clock.simulate_first _ first, hk, ↓reduceIte, emit, List.reverse_reverse]

end OCT.Stack
