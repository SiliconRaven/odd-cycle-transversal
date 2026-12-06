import OCT.Theorem

/-! Finite binary multitape programs for the two external algorithms.
The transition table contains data only. A transition consults the control
and one symbol per tape, and can emit at most one bit. -/

namespace OCT.OracleMachine

open SatSearch (Formula Covers)
open Function

abbrev Bits := List Bool
abbrev Symbol := Option Bool

inductive Move | left | stay | right

structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol

def Tape.load (xs : Bits) : Tape :=
  ⟨[], xs.head?, xs.tail.map some⟩

def Tape.apply (s : Tape) (op : Symbol × Move) : Tape :=
  match op.2 with
  | .left => ⟨s.left.tail, s.left.headD none, op.1 :: s.right⟩
  | .stay => ⟨s.left, op.1, s.right⟩
  | .right => ⟨op.1 :: s.left, s.right.headD none, s.right.tail⟩

/-- Three branches per tape: blank, zero and one. -/
inductive Tests (α : Type) : Nat → Type
  | leaf : α → Tests α 0
  | test : Tests α k → Tests α k → Tests α k → Tests α (k+1)

def Tests.lookup {α} : Tests α k → List Symbol → α
  | .leaf a, _ => a
  | .test blank zero one, xs => match xs.headD none with
    | none => blank.lookup xs.tail
    | some false => zero.lookup xs.tail
    | some true => one.lookup xs.tail

def Tests.entries {α} : Tests α k → Nat
  | .leaf _ => 1
  | .test a b c => a.entries + b.entries + c.entries

theorem Tests.entries_eq {α} (t : Tests α k) : t.entries = 3^k := by
  induction t with
  | leaf => rfl
  | test a b c ha hb hc => simp only [entries, ha, hb, hc, pow_succ]; omega

structure Rule (q k : Nat) where
  next : Fin q
  ops : Vector (Symbol × Move) k
  emit : Option Bool

structure Program where
  extraStates : Nat
  extraTapes : Nat
  halted : Vector (Option Bool) (extraStates+1)
  table : Vector (Tests (Rule (extraStates+1) (extraTapes+1)) (extraTapes+1)) (extraStates+1)

structure Config (P : Program) where
  state : Fin (P.extraStates+1)
  tapes : Vector Tape (P.extraTapes+1)
  emitted : Bits

def start (P : Program) (xs : Bits) : Config P :=
  ⟨0, Vector.ofFn (fun i => Tape.load (if i.val = 0 then xs else [])), []⟩

def step (P : Program) (s : Config P) : Config P :=
  let r := (P.table.get s.state).lookup (s.tapes.toList.map Tape.head)
  ⟨r.next, Vector.ofFn fun i => (s.tapes.get i).apply (r.ops.get i),
    match r.emit with | none => s.emitted | some b => b :: s.emitted⟩

def motor (P : Program) : Clock.Motor Bool :=
  ⟨Config P, step P, fun s => P.halted.get s.state⟩

/-- A one-bit delimiter follows each unary integer. Sequences carry a
length header; their elements are themselves self-delimiting. -/
def unary (n : Nat) : Bits := List.replicate n true ++ [false]

def seq {α : Type} (f : α → Bits) (xs : List α) : Bits :=
  unary xs.length ++ xs.flatMap f

private def Code {α : Type} (f : α → Bits) : Prop :=
  ∀ a b s t, f a ++ s = f b ++ t → a = b ∧ s = t

private theorem unary_code : Code unary := by
  intro a b s t h
  induction a generalizing b with
  | zero => cases b <;> simp_all [unary, List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [unary, List.replicate_succ] at h
    | succ b =>
      have h' : unary a ++ s = unary b ++ t := List.cons.inj h |>.2
      obtain ⟨rfl,rfl⟩ := ih _ h'
      exact ⟨rfl,rfl⟩

private theorem seq_code {α : Type} {f : α → Bits} (hf : Code f) : Code (seq f) := by
  intro xs ys s t h
  simp only [seq, List.append_assoc] at h
  obtain ⟨len,eq⟩ := unary_code _ _ _ _ h
  clear h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at eq
      obtain ⟨rfl, tailEq⟩ := hf _ _ _ _ eq
      obtain ⟨rfl,rfl⟩ := ih _ (Nat.succ.inj len) tailEq
      exact ⟨rfl,rfl⟩

private theorem Code.inj {α : Type} {f : α → Bits} (hf : Code f) : Injective f :=
  fun _ _ h => (hf _ _ [] [] (congrArg (· ++ []) h)).1

private theorem seq_bound {α : Type} (f : α → Bits) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ b) :
    (seq f xs).length ≤ xs.length*(b+1)+1 := by
  have flat : (xs.flatMap f).length ≤ xs.length*b := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have a := h x (List.mem_cons_self ..)
      have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  simp only [seq, unary, List.length_append, List.length_replicate, List.length_singleton,
    Nat.mul_succ]
  omega

def literal {n} (x : Fin n × Bool) : Bits := unary x.1.val ++ [x.2]

private theorem literal_code {n} : Code (@literal n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ s t h
  simp only [literal, List.append_assoc, List.singleton_append] at h
  obtain ⟨e,h'⟩ := unary_code _ _ _ _ h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h'
  exact ⟨Prod.ext (Fin.ext e) rfl,rfl⟩

def satInput (n : Nat) (F : Formula n) := unary n ++ seq (seq literal) F

theorem satInput_injective : Injective (fun x : Σ n, Formula n => satInput x.1 x.2) := by
  rintro ⟨n,F⟩ ⟨m,G⟩ h
  obtain ⟨rfl,e⟩ := unary_code _ _ _ _ h
  obtain rfl := (seq_code (seq_code literal_code)).inj e
  rfl

private theorem sat_linear {n : Nat} (F : Formula n) (hw : Counter.Width3 F) :
    (satInput n F).length ≤ n+2 + F.length*(3*(n+2)+1+1) := by
  have lit (x : Fin n × Bool) : (literal x).length ≤ n+1 := by
    simp only [literal, unary, List.length_append, List.length_singleton, List.length_replicate]
    have := x.1.isLt
    omega
  have clause (c) (hc : c ∈ F) : (seq literal c).length ≤ 3*(n+2)+1 :=
    (seq_bound _ _ _ (fun x _ => lit x)).trans (by gcongr; exact hw c hc)
  have a := seq_bound _ F _ clause
  simp only [satInput, unary, List.length_append, List.length_singleton, List.length_replicate]
  omega

theorem satInput_length {n : Nat} (F : Formula n) (hw : Counter.Width3 F) :
    (satInput n F).length+2 ≤ (n+F.length+2)^4 := by
  have h := sat_linear F hw
  ring_nf at h ⊢
  omega

/-- Allow for constructing headers, copying bits in the literal, clause
and formula sequences, and loading the tape. -/
theorem satCharge_le {n : Nat} (F : Formula n) (hw : Counter.Width3 F) :
    8*(satInput n F).length ≤ Fuel.inputCharge n F.length := by
  have h := sat_linear F hw
  unfold Fuel.inputCharge
  ring_nf at h ⊢
  omega

def mask {n} (S : Finset (Fin n)) := List.ofFn (fun i => decide (i ∈ S))
def rows {n} (E : Closure.Table n) := List.ofFn (fun i => List.ofFn (Closure.read E i))

/-- Emissions are kept in reverse order. Read at most n bits even if the
program is malformed. Valid halts have emitted exactly n bits. -/
def decode (n : Nat) (ys : Bits) : Finset (Fin n) :=
  let xs := (ys.take n).reverse
  Finset.univ.filter (fun i => xs[i.val]? = some true)

@[simp] theorem decode_mask {n} (S : Finset (Fin n)) : decode n (mask S).reverse = S := by
  have len : (mask S).reverse.length = n := by simp [mask]
  have e : (mask S).reverse.take n = (mask S).reverse := List.take_of_length_le len.le
  ext i
  simp only [decode, e, List.reverse_reverse, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [mask]

private theorem mask_inj {n} : Injective (@mask n) := by
  intro S T h
  simpa using congrArg (fun ys : Bits => decode n ys.reverse) h

private theorem rows_inj {n} : Injective (@rows n) := by
  intro E F h
  have he := List.ofFn_injective h
  apply Vector.ext
  intro i hi
  have hi' := List.ofFn_injective (congrFun he ⟨i,hi⟩)
  apply Vector.ext
  intro j hj
  exact congrFun hi' ⟨j,hj⟩

def bits (xs : Bits) := unary xs.length ++ xs

private theorem bits_code : Code bits := by
  intro a b s t h
  simp only [bits, List.append_assoc] at h
  obtain ⟨len,he⟩ := unary_code _ _ _ _ h
  exact List.append_inj he len

abbrev Directed (n : Nat) := Closure.Table n × Finset (Fin n) × Finset (Fin n)

def coverInput (n : Nat) (E : Closure.Table n) (S T : Finset (Fin n)) : Bits :=
  unary n ++ (seq bits (rows E) ++ (bits (mask S) ++ bits (mask T)))

theorem coverInput_injective : Injective (fun x : Σ n, Directed n =>
    coverInput x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rintro ⟨n,E,S,T⟩ ⟨m,F,A,B⟩ h
  change coverInput n E S T = coverInput m F A B at h
  obtain ⟨rfl,h₁⟩ := unary_code _ _ _ _ h
  obtain ⟨ef,h₂⟩ := seq_code bits_code _ _ _ _ h₁
  obtain ⟨sa,tb⟩ := bits_code _ _ _ _ h₂
  have e := rows_inj ef
  have a := mask_inj sa
  have b := mask_inj (bits_code.inj tb)
  subst F; subst A; subst B
  rfl

private theorem cover_quadratic {n} (E : Closure.Table n) (S T : Finset (Fin n)) :
    (coverInput n E S T).length ≤ (n+1) + (n*(2*n+1+1)+1) + 2*(2*n+1) := by
  have len (xs : Bits) : (bits xs).length = 2*xs.length+1 := by simp [bits, unary]; omega
  have rlen : (rows E).length = n := List.length_ofFn
  have row (r) (h : r ∈ rows E) : (bits r).length ≤ 2*n+1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [len]
  have total := seq_bound bits (rows E) _ row
  rw [rlen] at total
  simp only [coverInput, unary, List.length_append, List.length_replicate,
    List.length_singleton, len, mask, List.length_ofFn]
  omega

theorem coverInput_length {n} (E : Closure.Table n) (S T : Finset (Fin n)) :
    (coverInput n E S T).length+2 ≤ (2+n)^4 := by
  have h := cover_quadratic E S T
  ring_nf at h ⊢
  omega

/-- Copy the graph input and allow quadratic scans for both terminal masks
and for indexing the returned output bits. -/
theorem coverCharge_le {n} (E : Closure.Table n) (S T : Finset (Fin n)) :
    8*(coverInput n E S T).length + 16*(n+1)^2 ≤ Preprocess.codecCharge n := by
  have h := cover_quadratic E S T
  unfold Preprocess.codecCharge
  ring_nf at h ⊢
  omega

def sat (P : Program) : TimedSAT.Machine :=
  ⟨motor P, fun n F => start P (satInput n F)⟩

/-- The saved input size is used only at the final output conversion.
It is invisible to the control table and cannot affect a transition. -/
abbrev cover (P : Program) : TimedCover.Machine where
  State := Nat × Config P
  init n E S T := (n, start P (coverInput n E S T))
  step s := (s.1, step P s.2)
  observe s := (P.halted.get s.2.state).map (fun _ => ⟨s.1,decode s.1 s.2.emitted⟩)

private theorem cover_iterate (P : Program) (n k : Nat) (s : Config P) :
    (cover P).step^[k] (n,s) = (n, (step P)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']

theorem cover_first (P : Program) (n k : Nat) (s : Config P) (b : Bool) (Z : Finset (Fin n))
    (h : Clock.First (motor P) s k b) (he : ((step P)^[k] s).emitted = (mask Z).reverse) :
    Clock.First (cover P).toMotor (n,s) k ⟨n,Z⟩ := by
  constructor
  · rw [cover_iterate]
    change (P.halted.get ((step P)^[k] s).state).map _ = _
    have yes : P.halted.get ((step P)^[k] s).state = some b := h.1
    simp [yes,he]
  · intro j hj
    rw [cover_iterate]
    change (P.halted.get ((step P)^[j] s).state).map _ = _
    have no : P.halted.get ((step P)^[j] s).state = none := h.2 j hj
    simp [no]

/-- A SAT premise about an ordinary binary machine and the actual bit
length of its input. Ticks and the answer are existential witnesses.
The machine receives neither of them. -/
def SatBound (P : Program) (f : Nat → ℝ) (e : Nat) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∀ n (F : Formula n), ∃ k b, Counter.Width3 F → Covers F →
    Clock.First (motor P) (start P (satInput n F)) k b ∧
    (b = true ↔ ∃ a, Counter.Sat F a) ∧
    (k : ℝ) ≤ ((satInput n F).length + 2 : ℝ)^e * (2 : ℝ)^f n

/-- One deterministic machine produces the characteristic bits of a
single set covering all pairs of active subsets. Terminal vertices may
themselves be deleted. The only inputs are the graph and both full
terminal sets. -/
def CoverBound (P : Program) (c a : Nat) : Prop :=
  ∀ n E S T, ∃ (k : Nat) (b : Bool) (Z : Finset (Fin n)), Preprocess.Loopless E → Disjoint S T →
    let s := start P (coverInput n E S T)
    Clock.First (motor P) s k b ∧ ((step P)^[k] s).emitted = (mask Z).reverse ∧
    k ≤ (2+n)^a ∧ S ∪ T ⊆ Z ∧ Z.card ≤ c*(S.card+T.card)^3 ∧
    ∀ A ⊆ S, ∀ B ⊆ T, ∃ X ⊆ Z, Preprocess.Cut E A B X ∧
      ∀ Y, Preprocess.Cut E A B Y → X.card ≤ Y.card

/-- Instantiate the public OCT theorem without infinite transition tables
or arbitrary initialization and observation functions. Classical choices
provide proof witnesses only. -/
theorem external {Q P : Program} {c a e : Nat} {f : Nat → ℝ}
    (hc : CoverBound Q c a) (hs : SatBound P f e) :
    External (cover Q) (sat P) c a f := by
  classical
  constructor
  · unfold CoverBound at hc
    choose ticks b p h using hc
    refine ⟨p,ticks,?_,?_,?_⟩
    · intro n E S T hl hd
      obtain ⟨first,out,_⟩ := h n E S T hl hd
      exact ⟨_,le_rfl,cover_first Q n _ _ _ _ first out⟩
    · exact fun n E S T hl hd => (h n E S T hl hd).2.2.2
    · exact fun n E S T hl hd => (h n E S T hl hd).2.2.1
  · obtain ⟨nonneg,hs⟩ := hs
    choose ticks dec h using hs
    refine ⟨dec,ticks,4*e,?_,?_⟩
    · intro n F hw hc
      exact ⟨_,le_rfl,(h n F hw hc).1⟩
    · apply Premises.Solver.of_binary (fun n F hw hc => (h n F hw hc).2.1) nonneg
      intro n F hw hc
      have len : ((satInput n F).length + 2 : ℝ) ≤ (n + F.length + 2 : ℝ)^4 := by
        exact_mod_cast satInput_length F hw
      calc
        _ ≤ ((satInput n F).length + 2 : ℝ)^e * (2 : ℝ)^f n := (h n F hw hc).2.2
        _ ≤ ((n + F.length + 2 : ℝ)^4)^e * (2 : ℝ)^f n := by gcongr
        _ = _ := by rw [pow_mul]

end OCT.OracleMachine
