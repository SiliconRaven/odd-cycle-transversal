import IOCT.Clique
import IOCT.Encode
import IOCT.EffectiveRate
import OCT.TapeDecision

/-! An unconditional implication between two algorithm-existence
statements. No separation of complexity classes is assumed or proved. -/
namespace IOCT
open OCT OracleMachine Stack Filter
open scoped Asymptotics

def TimeBound (P : Program) (d : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ n (x : GraphInput n) k, ∃ (t : ℕ) (b : Bool),
    Clock.First (motor P) (start P (OCT.Tape.input x k)) t b ∧
    (b = true ↔ Feasible x.graph k) ∧ (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k

/-- Restrict Clique to its nontrivial input range. Outside this range
the decision is immediate by comparing r with n and zero. -/
def CliqueTime (P : Program) (a : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ n (x : GraphInput n) r, 0 < n → r ≤ n → ∃ (t : ℕ) (b : Bool),
    Clock.First (motor P) (start P (OCT.Tape.input x r)) t b ∧
    (b = true ↔ Clique.Has x.graph r) ∧ t ≤ F r * (n+2)^a

def CliqueFPT := ∃ P a F, Computable F ∧ CliqueTime P a F

theorem encoded_iff {n r : ℕ} (x : GraphInput n) (hn : 0 < n) :
    Feasible (Encode.gadget (Clique.clash (r := r) x.graph hn)).graph
      (Selector.budget r (Nat.clog 2 n)) ↔ Clique.Has x.graph r := by
  rw [Encode.gadget_graph, feasible_comap]
  exact Clique.graph_iff x.graph hn

theorem recode {X : Type} {src dst : X → List Bool} (P : Program) (h : Poly src dst) :
    ∃ (M : Program) (d : ℕ), ∀ x t b, Clock.First (motor P) (start P (dst x)) t b →
      ∃ u ≤ ((src x).length+t+2)^d, Clock.First (motor M) (start M (src x)) u b := by
  let test (x : X) (j : ℕ) := (Clock.simulate (motor P) j (start P (dst x))).answer.toList
  have trial : Poly (fun z : X × ℕ => pack (src z.1) (Stack.unary z.2))
      (fun z => test z.1 z.2) := by
    have idp := Poly.refl (fun z : X × ℕ => pack (src z.1) (Stack.unary z.2))
    exact (Poly.simulate P idp.right (idp.left.trans (h.reindex Prod.fst))).left
  obtain ⟨M,d,run⟩ := Poly.search_machine trial
  refine ⟨decision M,d,fun x t b first => ?_⟩
  have out (j) : test x j = if t ≤ j then [b] else [] := by
    unfold test
    rw [Clock.simulate_first _ first]
    split <;> rfl
  obtain ⟨j,_,done,u,lim,ok,emit⟩ := run x t (by simp [out])
  have ht : t ≤ j := by by_contra no; simp [out,no] at done
  rw [out,ite_eq_left ht] at emit
  exact ⟨u,lim,(decision_first ok emit).1⟩

structure Query where
  n : ℕ
  graph : GraphInput n
  r : ℕ
  pos : 0 < n
  small : r ≤ n

theorem input_bound {n : ℕ} (x : GraphInput n) {r : ℕ} (hr : r ≤ n) (t : ℕ) :
    Resources.Within (n+t+2) 5 ((OCT.Tape.input x r).length+t+2) := by
  have sz : inputSize n r ≤ (n+t+2)^2 := by
    have h := Nat.log_le_self 2 r
    calc
      _ ≤ (n+2)^2 := by unfold inputSize; nlinarith only [h,hr]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  have nbig : 2 ≤ n+t+2 := by omega
  have w : Resources.Within (n+t+2) 4 (OCT.Tape.input x r).length := by
    have c : Resources.Within (n+t+2) 2 4 := Nat.pow_le_pow_left nbig 2
    exact (OCT.Tape.input_length x r).trans (c.mul sz)
  rw [add_assoc (OCT.Tape.input x r).length]
  exact w.add (Resources.Within.linear (show t+2 ≤ n+t+2 by omega)) nbig

variable {P : Program} {d : ℕ} {g : ℕ → ℝ}

theorem clique_clock {D : ℕ → ℕ} (io : TimeBound P d g) (cut : CliqueBound.Cutoff g D) :
    ∃ M a b e, CliqueTime M a (CliqueBound.multiplier D b e) := by
  obtain ⟨M,j,run⟩ := recode P (Encode.gadget_poly Query.graph Query.pos Query.small)
  obtain ⟨b,hb⟩ := CliqueBound.slowdown cut
  refine ⟨M, (5*d+1)*(5*j), b, 5*j, fun n x r hn hr => ?_⟩
  let y := Encode.gadget (Clique.clash (r := r) x.graph hn)
  let k := Selector.budget r (Nat.clog 2 n)
  obtain ⟨t,bit,ok,ans,tm⟩ := io _ y k
  obtain ⟨u,hu,first⟩ := run ⟨n,x,r,hn,hr⟩ t bit ok
  have length := input_bound x hr t
  refine ⟨u,bit,first,ans.trans (encoded_iff x hn), (hu.trans (length.pow j)).trans ?_⟩
  exact hb r n _ t 5 d (5*j) (Encode.order_bound hn hr) tm

/-- No computability of the multiplier follows from this hypothesis. -/
theorem weak_clique (io : TimeBound P d g)
    (sub : Tendsto (fun k => g k / k) atTop (nhds 0)) : ∃ M a F, CliqueTime M a F := by
  obtain ⟨D,h⟩ := CliqueBound.exists_cutoff sub
  obtain ⟨M,a,_,_,go⟩ := clique_clock io h
  exact ⟨M,a,_,go⟩

theorem effective_clique (io : TimeBound P d g) (D : ℕ → ℕ)
    (comp : Computable D) (cut : CliqueBound.Cutoff g D) : CliqueFPT := by
  obtain ⟨M,a,b,e,run⟩ := clique_clock io cut
  exact ⟨M,a,_,CliqueBound.multiplier_computable comp b e,run⟩

/-- In particular, transferring the unconditional OCT rate to IOCT
would give a fixed-parameter algorithm for Clique. -/
theorem oct_rate_implies_clique (io : TimeBound P d g)
    (rate : g =O[atTop] InterpolationRate.octRate) : CliqueFPT := by
  obtain ⟨D,comp,cut⟩ := CliqueBound.octRate_cutoff rate
  exact effective_clique io D comp cut

end IOCT
