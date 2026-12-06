import OCT.Fuel
import OCT.Preprocess
import Mathlib.Logic.Function.Iterate

/-! Give both external procedures ordinary deterministic transition
semantics. Their first terminal observation specifies the answer.
Nothing is assumed about transitions after termination. -/

namespace OCT.Clock

open Function

structure Motor (α : Type) where
  State : Type
  step : State → State
  observe : State → Option α

variable {α : Type} (M : Motor α)

def First (s : M.State) (k : Nat) (b : α) : Prop :=
  M.observe (M.step^[k] s) = some b ∧ ∀ j < k, M.observe (M.step^[j] s) = none

structure Slice (α : Type) where
  answer : Option α
  steps : Nat
  checks : Nat

private def loop : Nat → Nat → M.State → Slice α
  | 0, i, s => ⟨M.observe s, i, i+1⟩
  | t+1, i, s => match M.observe s with
    | some b => ⟨some b, i, i+1⟩
    | none => loop t (i+1) (M.step s)

/-- Observe before every step and once at the deadline. -/
def simulate (t : Nat) (s : M.State) := loop M t 0 s

theorem simulate_bound (t : Nat) (s : M.State) :
    let r := simulate M t s
    r.steps ≤ t ∧ r.checks = r.steps+1 := by
  have bound (t i : Nat) (s : M.State) :
      let r := loop M t i s
      r.steps ≤ i+t ∧ r.checks = r.steps+1 := by
    induction t generalizing s i with
    | zero => simp [loop]
    | succ t ih =>
      cases e : M.observe s
      · obtain ⟨a,b⟩ := ih (i+1) (M.step s)
        simp only [loop, e]
        omega
      · simp [loop, e]
  simpa only [simulate, Nat.zero_add] using bound t 0 s

private theorem loop_first {k : Nat} {b : α} {s : M.State} (h : First M s k b) (t i : Nat) :
    loop M t i s = if k ≤ t then ⟨some b,i+k,i+k+1⟩ else ⟨none,i+t,i+t+1⟩ := by
  induction k generalizing t s i with
  | zero =>
    have e : M.observe s = some b := h.1
    cases t <;> simp [loop, e]
  | succ k ih =>
    have e : M.observe s = none := h.2 0 (by omega)
    have next : First M (M.step s) k b := by
      constructor
      · simpa only [iterate_succ_apply] using h.1
      · intro j hj
        simpa only [iterate_succ_apply] using h.2 (j+1) (by omega)
    cases t with
    | zero => simp [loop, e]
    | succ t =>
      simp only [loop, e, ih next, Nat.succ_le_succ_iff,
        show i+1+k = i+(k+1) by omega, show i+1+t = i+(t+1) by omega]

theorem simulate_first {k : Nat} {b : α} {s : M.State} (h : First M s k b) (t : Nat) :
    simulate M t s = if k ≤ t then ⟨some b,k,k+1⟩ else ⟨none,t,t+1⟩ := by
  simpa only [simulate, Nat.zero_add] using loop_first M h t 0

/-- Freeze the entire configuration on halt, including the output tape. -/
def tick (s : M.State) := if M.observe s = none then M.step s else s

theorem simulate_tick (t : Nat) (s : M.State) :
    let r := simulate M t s
    M.step^[r.steps] s = (tick M)^[t] s ∧ r.answer = M.observe ((tick M)^[t] s) := by
  have go (t i : Nat) (s : M.State) :
      ∃ j, (loop M t i s).steps = i+j ∧ M.step^[j] s = (tick M)^[t] s ∧
        (loop M t i s).answer = M.observe ((tick M)^[t] s) := by
    induction t generalizing i s with
    | zero => exact ⟨0, rfl, rfl, rfl⟩
    | succ t ih =>
      cases e : M.observe s with
      | some b =>
        have stay : tick M s = s := by simp [tick, e]
        refine ⟨0, ?_⟩
        simp [loop, e, iterate_fixed stay]
      | none =>
        obtain ⟨j, hj, run, ans⟩ := ih (i+1) (M.step s)
        have next : tick M s = M.step s := by simp [tick, e]
        refine ⟨j+1, ?_⟩
        simp only [loop, e, iterate_succ_apply, next]
        exact ⟨by omega, run, ans⟩
  obtain ⟨j, hj, run, ans⟩ := go t 0 s
  simpa only [simulate, hj, Nat.zero_add] using And.intro run ans

end OCT.Clock

namespace OCT.TimedSAT

open SatSearch (Formula SAT Covers)
open RegionSearch (Cost)

structure Machine extends Clock.Motor Bool where
  init : (n : Nat) → Formula n → State

variable (M : Machine)

abbrev First := Clock.First M.toMotor
/-- The external SAT program supplies the reference decisions. Its
time bound can be exact or can overestimate its first halt time. -/
def Runs (dec : SAT) (ticks : Cost) : Prop :=
  ∀ n F, Counter.Width3 F → Covers F →
    ∃ k ≤ ticks n F, First M (M.init n F) k (dec n F)

/-- Only the initial state, transition, observation and time slice are
evaluated. Neither the exact answer nor a running-time bound is queried. -/
def limited : Fuel.Limited := fun t n F => (Clock.simulate M.toMotor t (M.init n F)).answer

theorem spec {M : Machine} {dec : SAT} {ticks : Cost} (h : Runs M dec ticks) :
    Fuel.Spec (limited M) dec ticks := by
  constructor
  · intro t n F hw hc b hb
    obtain ⟨k,_,first⟩ := h n F hw hc
    unfold limited at hb
    rw [Clock.simulate_first _ first] at hb
    split at hb
    · exact (Option.some.inj hb).symm
    · contradiction
  · intro t n F hw hc ht
    obtain ⟨k,hk,first⟩ := h n F hw hc
    simp [limited, Clock.simulate_first _ first, hk.trans ht]

end OCT.TimedSAT

namespace OCT.TimedCover

/-- One machine for every input size. Its observation includes the size
along with the vertex set so that decoding is independent of proofs. -/
structure Machine extends Clock.Motor (Σ n, Finset (Fin n)) where
  init : (n : Nat) → Closure.Table n → Finset (Fin n) → Finset (Fin n) → State

variable (M : Machine)

def Runs (p : Preprocess.Procedure) (ticks : Preprocess.Cost) : Prop :=
  ∀ n E S T, Preprocess.Loopless E → Disjoint S T →
    ∃ k ≤ ticks n E S T, Clock.First M.toMotor (M.init n E S T) k ⟨n, p n E S T⟩

def execute (a n : Nat) (E : Closure.Table n) (S T : Finset (Fin n)) :=
  Clock.simulate M.toMotor ((2+n)^a) (M.init n E S T)

def procedure (a : Nat) : Preprocess.Procedure := fun n E S T =>
  match (execute M a n E S T).answer with
  | none => ∅
  | some ⟨m,Z⟩ => if h : m = n then h ▸ Z else ∅

theorem procedure_eq {M : Machine} {p : Preprocess.Procedure} {ticks : Preprocess.Cost} {a : Nat}
    (hr : Runs M p ticks) (ht : Preprocess.Polynomial ticks a)
    {n} (E : Closure.Table n) (S T : Finset (Fin n)) (hl : Preprocess.Loopless E)
    (hd : Disjoint S T) : procedure M a n E S T = p n E S T := by
  obtain ⟨k,hk,first⟩ := hr n E S T hl hd
  have h := hk.trans (ht n E S T hl hd)
  simp [procedure, execute, Clock.simulate_first _ first, h]

theorem spec {M : Machine} {p : Preprocess.Procedure} {ticks : Preprocess.Cost} {a c : Nat}
    (hr : Runs M p ticks) (hp : Preprocess.Spec p c) (ht : Preprocess.Polynomial ticks a) :
    Preprocess.Spec (procedure M a) c := by
  intro n E S T hl hd
  rw [procedure_eq hr ht E S T hl hd]
  exact hp n E S T hl hd

/-- Count steps and observations on the same run used by procedure.
Allow a multiplications to form the time limit and n cells to read the
returned set, plus initialization and the arity check. -/
def cost (a : Nat) : Preprocess.Cost := fun n E S T =>
  let r := execute M a n E S T
  r.steps + r.checks + a + n + 2

theorem polynomial (a : Nat) : Preprocess.Polynomial (cost M a) (a+3) := by
  intro n E S T _ _
  have bound := Clock.simulate_bound M.toMotor ((2+n)^a) (M.init n E S T)
  let x := 2+n
  have hx : 2 ≤ x := by omega
  have ha : a < x^a := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx _)
  have h : 1 ≤ x^a := Nat.one_le_pow _ _ (by omega)
  have big : 3 + x ≤ x^3 := by
    have four : 4 ≤ x^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hx _)
    have := Nat.mul_le_mul_right x four
    rw [← pow_succ] at this
    change 4*x ≤ x^3 at this
    omega
  have e : x ≤ x^a*x := Nat.le_mul_of_pos_left _ h
  change (execute M a n E S T).steps ≤ x^a ∧
    (execute M a n E S T).checks = (execute M a n E S T).steps+1 at bound
  calc
    cost M a n E S T ≤ 3*x^a + x := by dsimp only [cost]; omega
    _ ≤ x^a*(3+x) := by rw [mul_add]; omega
    _ ≤ x^a*x^3 := Nat.mul_le_mul_left _ big
    _ = _ := (pow_add x a 3).symm

end OCT.TimedCover
