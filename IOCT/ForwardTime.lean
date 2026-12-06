import IOCT.Forward
import IOCT.ForwardEncode
import IOCT.PinnedBarrier
import IOCT.RestartBound

/-! A uniform machine for pinned bipartite cuts from a uniform IOCT machine. -/
namespace IOCT.Forward

open OCT OracleMachine Stack Filter

theorem encoded_iff {n : ℕ} (x : GraphInput n) (s t : Fin n) (k : ℕ)
    (hx : x.graph.IsBipartite) :
    Feasible (gadget x s t).graph (min k n + 1) ↔ Pinned.Feasible x.graph s t k := by
  rw [gadget_graph,feasible_comap]
  exact graph_iff _ _ _ _ hx

private structure Input where
  n : ℕ
  x : GraphInput n
  s : Fin n
  t : Fin n
  k : ℕ
  low : s.val = 0
  high : t.val = 1

private theorem growth (n : ℕ) : order n + 2 ≤ (n+2)^3 := by
  have h : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 2
  calc
    _ = 4 * (n+2) := by unfold order; omega
    _ ≤ (n+2)^2 * (n+2) := Nat.mul_le_mul_right _ h
    _ = _ := (pow_succ _ _).symm

theorem subexponential {P : Program} {d : ℕ} {g : ℕ → ℝ}
    (io : TimeBound P d g) (sub : Tendsto (fun k => g k / k) atTop (nhds 0)) :
    ∃ M a f, Pinned.TimeBound M a f ∧ Tendsto (fun k => f k / k) atTop (nhds 0) := by
  obtain ⟨M,e,run⟩ := recode P (gadget_poly (k := Input.k) Input.x Input.s Input.t Input.low Input.high)
  obtain ⟨a,f,_,hf,slow⟩ := restart_bound sub (3*d) e
  refine ⟨M,a,f,?_,hf⟩
  intro n x s t k hs ht hx
  let j := min k n + 1
  obtain ⟨l,b,first,ans,tm⟩ := io _ (gadget x s t) j
  obtain ⟨u,hu,ok⟩ := run ⟨n,x,s,t,k,hs,ht⟩ l b first
  refine ⟨u,b,ok,ans.trans (encoded_iff x s t k hx), (Nat.cast_le.mpr hu).trans ?_⟩
  apply slow n x k j l (by unfold j; omega)
  refine tm.trans ?_
  rw [pow_mul]
  gcongr
  exact_mod_cast growth n

end IOCT.Forward
