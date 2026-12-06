import IOCT.ReverseEncode
import IOCT.RestartBound
import OCT.Unconditional

/-! Obtain an ordinary OCT and a proper coloring from its actual emitted
certificate. Restart both simulations with the same increasing unary fuel. -/
namespace IOCT
open OCT Stack Filter Function
open OCT.OracleMachine (Program start step motor decision decision_first)
open OCT.Tape (input)

private theorem feasible_min {n : ℕ} (x : GraphInput n) (k : ℕ) :
    Feasible x.graph (min k n) ↔ Feasible x.graph k := by
  have small (s : Finset (Fin n)) : s.card ≤ n := by simpa using Finset.card_le_univ s
  simp only [Feasible, le_min_iff, small, and_true]

/-- A run record indexes the correctness proof. The source tape contains
only the graph and budget. -/
private structure Request (M : Program) where
  n : ℕ
  x : GraphInput n
  k : ℕ
  t : ℕ
  b : Bool
  a : Iterative.Solution (Fin n)
  first : Clock.First (motor M) (start M (input x k)) t b
  out : b = true →
    ((step M)^[t] (start M (input x k))).emitted = true :: pack (OCT.Tape.mask a.1) (List.ofFn a.2)

private def code {M : Program} (z : Request M) := input z.x z.k

private def tick {M : Program} (u : Request M × ℕ) := pack (code u.1) (Stack.unary u.2)

private theorem capped_poly {M : Program} :
    Poly (@code M) (fun z => input z.x (min z.k z.n)) := by
  have h := Poly.refl (@code M)
  have n : Poly (@code M) (fun z => enc (z.n : ℤ)) := h.left.left.intNatCast
  have k : Poly (@code M) (fun z => enc (z.k : ℤ)) := h.right
  have cmp : Poly (@code M) (fun z => [decide (z.k < z.n)]) := by simpa using k.intLt n
  refine (h.left.pair (cmp.ite k n)).congr (fun _ => rfl) ?_
  intro z
  by_cases sm : z.k < z.n
  · simp only [sm, decide_true, ↓reduceIte, min_eq_left sm.le]; rfl
  · simp only [sm, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_right (le_of_not_gt sm)]
    rfl

private def query {M : Program} (z : Request M) :=
  let k := min z.k z.n
  input (ReverseEncode.gadget z.x z.a.1 z.a.2 k) (Reverse.budget z.a.1 k)

private def trial {M : Program} (P : Program) (z : Request M) (j : ℕ) :=
  if z.t ≤ j then
    if z.b then (Clock.simulate (motor P) j (start P (query z))).answer.toList else [false]
  else []

private theorem trial_poly {M : Program} (P : Program) :
    Poly (@tick M) (fun u => trial P u.1 u.2) := by
  have h := Poly.refl (@tick M)
  have sim := Poly.simulate M h.right h.left
  have test : Poly (@tick M) (fun u => [decide (u.1.t ≤ u.2 ∧ u.1.b = true)]) := by
    refine (Poly.classify (·.getD false) sim.left).congr (fun _ => rfl) ?_
    rintro ⟨z,j⟩
    by_cases ht : z.t ≤ j <;> simp [code, Clock.simulate_first _ z.first, ht]
  apply test.branch
  · let S := {u : Request M × ℕ // u.1.t ≤ u.2 ∧ u.1.b = true}
    let src := fun u : S => tick u.val
    let z := fun u : S => u.val.1
    have cert : Poly src (fun u => pack (OCT.Tape.mask (z u).a.1) (List.ofFn (z u).a.2)) := by
      refine (sim.right.tail.reindex (fun u : S => u.val)).congr (fun _ => rfl) ?_
      rintro ⟨⟨v,j⟩, ht, hb⟩
      simp [z, code, Clock.simulate_first _ v.first, ht, v.out hb]
    have head := (Poly.refl src).left.trans (capped_poly.reindex z)
    have enc := ReverseEncode.gadget_poly (fun u => (z u).x) (fun u => (z u).a.1)
      (fun u => (z u).a.2) (fun u => min_le_right (z u).k (z u).n)
    have q : Poly src (fun u => query (z u)) := (head.pair cert).trans enc
    refine (Poly.simulate P (Poly.refl src).right q).left.congr (fun _ => rfl) ?_
    intro u
    simp only [trial, u.property.1, u.property.2, ↓reduceIte]
    rfl
  · refine (sim.left.reindex Subtype.val).congr (fun _ => rfl) ?_
    rintro ⟨⟨z,j⟩,hno⟩
    by_cases ht : z.t ≤ j
    · have hb : z.b = false := Bool.eq_false_iff.mpr (fun hb => hno ⟨ht,hb⟩)
      simp [trial, code, Clock.simulate_first _ z.first, ht, hb]
    · simp [trial, code, Clock.simulate_first _ z.first, ht]

variable {P : Program} {d : ℕ} {g : ℕ → ℝ}

/-- On an ordinary no-instance, reject immediately. Otherwise the ordinary
certificate gives a bipartite pinned query of budget at most `6*k`. -/
theorem of_pinned_sublinear (run : Pinned.TimeBound P d g) (sub : Rates.Sublinear g) :
    ∃ (M : Program) (e : ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) ∧
      Tendsto (fun k => f k / k) atTop (nhds 0) ∧ TimeBound M e f := by
  obtain ⟨A,c,h,_,hs,_,oct⟩ := OCT.vertex_subexponential
  obtain ⟨M,e,go⟩ := Poly.search_machine (trial_poly (M := A) P)
  let w (k : ℕ) := max (h k) (g k)
  have sw : Rates.Sublinear w := by
    intro ε he
    filter_upwards [Premises.of_limit hs ε he, sub ε he] with k h₁ h₂
    exact max_le h₁ h₂
  let p := max c (8*d)
  obtain ⟨a,f,pos,lim,slow⟩ := restart_sublinear sw p e
  have finish (z : Request A) (b : Bool) (T : ℕ)
      (ok : b = true ↔ Feasible z.x.graph z.k)
      (tm : (↑(((code z).length+T+2)^e : ℕ) : ℝ) ≤ ((z.n : ℝ)+2)^a * (2 : ℝ)^f z.k)
      (out : ∀ j, trial P z j = if T ≤ j then [b] else []) :
      ∃ (u : ℕ) (v : Bool), Clock.First (motor (decision M)) (start (decision M) (code z)) u v ∧
        (v = true ↔ Feasible z.x.graph z.k) ∧ (u : ℝ) ≤ ((z.n : ℝ)+2)^a * (2 : ℝ)^f z.k := by
    obtain ⟨j,_,hit,u,hu,first,emit⟩ := go z T (by simp [out])
    have hj : T ≤ j := by by_contra hn; simp [out,hn] at hit
    rw [out,ite_eq_left hj] at emit
    exact ⟨u,b,(decision_first first emit).1,ok,(Nat.cast_le.mpr hu).trans tm⟩
  refine ⟨decision M, a, f, pos, lim, fun n x k => ?_⟩
  obtain ⟨t,b,first,ans,cert,bd⟩ := oct n x k
  have hz : 1 ≤ (n : ℝ)+2 := by linarith
  have bt := slow n x k k t (by omega) (bd.trans (mul_le_mul
    (pow_le_pow_right₀ hz (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _))
    (by positivity) (by positivity)))
  cases b
  · let z : Request A := ⟨n,x,k,t,false,⟨∅,fun _ => false⟩,first,by simp⟩
    refine finish z false t ?_ bt (fun j => by simp [trial,z])
    constructor
    · intro impossible; cases impossible
    · rintro ⟨W,hW,_,hb⟩
      exact ans.mpr ⟨W,hW,hb⟩
  · have notneg := mt cert.negative.mp (not_not.mpr (ans.mp rfl))
    rcases cert with ⟨neg,_⟩ | ⟨s,valid,emit⟩
    · exact (notneg neg).elim
    let z : Request A := ⟨n,x,k,t,true,s,first,fun _ => emit⟩
    let K := Reverse.budget s.1 (min k n)
    let y := ReverseEncode.gadget x s.1 s.2 (min k n)
    obtain ⟨u,v,halt,ok,hu⟩ := run _ y _ _ K (ReverseEncode.source_val n K)
      (ReverseEncode.sink_val n K) (ReverseEncode.bipartite x s.1 s.2 (min k n))
    have col := fun i j hij => valid.2.2 i j hij (Finset.mem_univ i) (Finset.mem_univ j)
    have ans' := (ok.trans (ReverseEncode.encoded_iff x s.1 s.2 (min k n) col)).trans
      (feasible_min x k)
    have small : K ≤ 6*k := by
      have := valid.2.1
      unfold K Reverse.budget
      omega
    have poly : (ReverseEncode.order n K : ℝ)+2 ≤ ((n : ℝ)+2)^8 := by
      exact_mod_cast ReverseEncode.order_bound s.1 (min_le_right k n)
    have bound : (u : ℝ) ≤ ((n : ℝ)+2)^p * (2 : ℝ)^w K := calc
      _ ≤ (((n : ℝ)+2)^8)^d * (2 : ℝ)^g K := hu.trans (by gcongr)
      _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ hz (le_max_right _ _))
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _))
          (by positivity) (by positivity)
    have bu := slow n x k K u (by omega) bound
    refine finish z v (max t u) ans' ?_ ?_
    · rcases le_total t u with le | le
      · rw [max_eq_right le]; exact bu
      · rw [max_eq_left le]; exact bt
    · intro j
      change Clock.First (motor P) (start P (query z)) _ _ at halt
      change (if t ≤ j then (Clock.simulate (motor P) j (start P (query z))).answer.toList
        else []) = _
      by_cases ht : t ≤ j <;> by_cases hj : u ≤ j <;>
        simp [Clock.simulate_first _ halt, max_le_iff, ht, hj]

/-- A uniform subexponential pinned solver implies one for all IOCT inputs. -/
theorem of_pinned (run : Pinned.TimeBound P d g)
    (sub : Tendsto (fun k => g k / k) atTop (nhds 0)) :
    ∃ (M : Program) (e : ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) ∧
      Tendsto (fun k => f k / k) atTop (nhds 0) ∧ TimeBound M e f :=
  of_pinned_sublinear run (Premises.of_limit sub)

end IOCT
