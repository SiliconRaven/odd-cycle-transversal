import OCT.TapeEdgeModelPoly
import OCT.TapeSimulate
import OCT.InterpolationRate

/-! Edge bipartization on finite binary tapes. A bounded simulation
restarts with increasing fuel, without reading a complexity bound. -/
namespace OCT.Tape
open Stack EdgeModel Function Filter
open scoped Asymptotics
open OracleMachine (Program motor step start)

private structure Problem where
  n : ℕ
  graph : GraphInput n
  k : ℕ

private def data (x : Problem) := input x.graph x.k
private def tickInput (z : Problem × ℕ) := pack (data z.1) (unary z.2)

private def edgeTrial (P : Program) (x : Problem) (t : ℕ) : Bits :=
  if x.k < x.n*x.n then
    let s := start P (input (gadget x.graph x.k) x.k)
    let r := Clock.simulate (motor P) t s
    if r.answer.toList.head?.isSome then decode x.graph x.k ((step P)^[r.steps] s).emitted else []
  else true :: matrix (Closure.read x.graph.edges)

private theorem edgeTrial_poly (P : Program) : Poly tickInput (fun z => edgeTrial P z.1 z.2) := by
  have src := Poly.refl tickInput
  have hn : Poly tickInput (fun z => unary z.1.n) := src.left.left.left
  have hk : Poly tickInput (fun z => enc (z.1.k : ℤ)) := src.left.right
  have test : Poly tickInput (fun z => [decide (z.1.k < z.1.n*z.1.n)]) := by
    simpa only [Nat.cast_lt] using hk.intLt (hn.mul hn).intNatCast
  apply test.branch
  · let S := {z : Problem × ℕ // z.1.k < z.1.n*z.1.n}
    let inp := fun z : S => tickInput z.val
    have h := Poly.refl inp
    have n : Poly inp (fun z => unary z.val.1.n) := h.left.left.left
    have k : Poly inp (fun z => unary z.val.1.k) := by
      refine (n.mul n).of_lt_test (fun z : S => z.property.le) ?_
      intro Y u f j hx hj
      have bin := hx.trans (hk.reindex (fun y => (f y).val))
      simpa using hj.intNatCast.intLt bin
    have adj := h.left.left.right
    have sim := Poly.simulate P h.right (gadget_poly n k adj)
    have result := decode_poly n k adj sim.right
    apply (Poly.chooseWord Option.isSome sim.left result (Poly.constant inp [])).congr (fun _ => rfl)
    exact fun z => (ite_eq_left z.property).symm
  · have all := (Poly.constant tickInput [true]).cons src.left.left.right
    apply (all.reindex (fun z : {z : Problem × ℕ // ¬ z.1.k < z.1.n*z.1.n} => z.val)).congr
      (fun _ => rfl)
    exact fun z => (ite_eq_right z.property).symm

private theorem size_bound {n k : ℕ} (hk : k < n*n) :
    inputSize (order n k) k + 2 ≤ (inputSize n k + 2)^8 := by
  let q := inputSize n k+2
  have hq : 2 ≤ q := by unfold q; omega
  have hn : Resources.Within q 1 n := Resources.Within.linear (by unfold q inputSize; omega)
  have hm : Resources.Within q 1 (k+1) := Resources.Within.linear (by unfold q inputSize; omega)
  have hx : Resources.Within q 3 (order n k) := (hn.mul hm).add (hn.mul hn) hq
  have hh : Resources.Within q 1 (4 + Nat.log 2 k) :=
    Resources.Within.linear (by unfold q inputSize; omega)
  have h := ((hx.mul hx).add hx hq).add hh hq
  unfold Resources.Within q at h
  change order n k * order n k + order n k + (4 + Nat.log 2 k) ≤ (inputSize n k + 2)^8 at h
  unfold inputSize at h ⊢
  omega

variable {P : Program} {d : ℕ} {f g : ℕ → ℝ}

private theorem edgeTrial_hit
    (run : ∀ n (x : GraphInput n) k, ∃ t, Clock.First (motor P) (start P (input x k)) t true ∧
      ValidOutput x k ((step P)^[t] (start P (input x k))).emitted ∧
      (t : ℝ) ≤ (inputSize n k + 2 : ℝ)^d * (2 : ℝ)^g k)
    (x : Problem) :
    ∃ T : ℕ, (T : ℝ) ≤ (inputSize x.n x.k + 2 : ℝ)^(8*d) * (2 : ℝ)^g x.k ∧
      edgeTrial P x T ≠ [] ∧ ∀ j, edgeTrial P x j ≠ [] → EdgeValidOutput x.graph x.k (edgeTrial P x j) := by
  by_cases hk : x.k < x.n*x.n
  swap
  · refine ⟨0, by simp; positivity, by simp [edgeTrial, hk], fun _ _ => ?_⟩
    simpa [edgeTrial, hk] using all_valid x.graph (Nat.le_of_not_gt hk)
  obtain ⟨T,first,ok,lim⟩ := run _ (gadget x.graph x.k) x.k
  let out := ((step P)^[T] (start P (input (gadget x.graph x.k) x.k))).emitted
  have eq (j : ℕ) : edgeTrial P x j = if T ≤ j then decode x.graph x.k out else [] := by
    by_cases hj : T ≤ j <;> simp [edgeTrial, hk, Clock.simulate_first _ first, hj, out]
  have good := decode_valid x.graph x.k out ok
  refine ⟨T, lim.trans ?_, ?_, fun j hj => ?_⟩
  · rw [pow_mul]
    gcongr
    exact_mod_cast size_bound hk
  · rw [eq, ite_eq_left le_rfl, decode]
    split <;> simp
  · rw [eq] at hj ⊢
    split
    · exact good
    · simp_all

/-- A uniform finite edge solver with the same qualitative and quantitative
rates as the vertex solver. The output describes actual unordered edges. -/
theorem edge_machine (hn : ∀ k, 0 ≤ g k)
    (hs : Tendsto (fun k : ℕ => g k / k) atTop (nhds 0))
    (hq : f =O[atTop] Rates.satRate → g =O[atTop] Rates.octRate)
    (hinterp : InterpolationRate.Rate f g)
    (run : ∀ n (x : GraphInput n) k, ∃ t, Clock.First (motor P) (start P (input x k)) t true ∧
      ValidOutput x k ((step P)^[t] (start P (input x k))).emitted ∧
      (t : ℝ) ≤ (inputSize n k + 2 : ℝ)^d * (2 : ℝ)^g k) :
    ∃ (Q : Program) (e : ℕ) (r : ℕ → ℝ), (∀ k, 0 ≤ r k) ∧
      Tendsto (fun k : ℕ => r k / k) atTop (nhds 0) ∧
      (f =O[atTop] Rates.satRate → r =O[atTop] Rates.octRate) ∧
      InterpolationRate.Rate f r ∧
      ∀ n (x : GraphInput n) k, ∃ s, Clock.First (motor Q) (start Q (input x k)) s true ∧
        EdgeValidOutput x k ((step Q)^[s] (start Q (input x k))).emitted ∧
        (s : ℝ) ≤ (inputSize n k + 2 : ℝ)^e * (2 : ℝ)^r k := by
  obtain ⟨Q, a, go⟩ := Poly.search_machine (src := data)
    (test := fun x j => (edgeTrial P x j).reverse) (edgeTrial_poly P).reverse
  let b := 2*a
  refine ⟨Q,(8*d+2)*b, fun k => (b:ℝ)*g k, fun k => mul_nonneg (by positivity) (hn k),
    Premises.scaled_tendsto hs b, fun h => (hq h).const_mul_left b, hinterp.scale b, fun n x k => ?_⟩
  let z := Problem.mk n x k
  obtain ⟨T,lim,hit,valid⟩ := edgeTrial_hit run z
  obtain ⟨j,_,hj,s,bnd,first,out⟩ := go z T (by simpa using hit)
  rw [List.reverse_reverse] at out
  refine ⟨s,first,?_,?_⟩
  · change EdgeValidOutput z.graph z.k ((step Q)^[s] (start Q (data z))).emitted
    rw [out]
    exact valid j (by simpa using hj)
  · let q := inputSize n k+T+2
    have h4 : 4 ≤ q := by unfold q inputSize; omega
    have hlen : (data z).length+T+2 ≤ 4*q := by
      have := input_length x k
      change (input x k).length+T+2 ≤ 4*(inputSize n k+T+2)
      omega
    have upper : Resources.Within q 2 ((data z).length+T+2) := by
      rw [Resources.Within, pow_two]
      exact hlen.trans (Nat.mul_le_mul_right _ h4)
    exact (Nat.cast_le.mpr (bnd.trans (upper.pow a))).trans (Premises.slowdown (hn k) lim)

end OCT.Tape
