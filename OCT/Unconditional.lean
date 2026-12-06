import OCT.Result
import OCT.Cubic
import OCT.SatBridge

/-! Closed bounds on the first halt time of a fixed deterministic multitape
machine. The SAT and cut-cover machines are supplied by proved existence
theorems. The only remaining axioms are checked in OCT.lean. -/
namespace OCT

open OracleMachine Function Filter Tape
open scoped Asymptotics

private theorem sat_program : ∃ (P : Program) (f : ℕ → ℝ) (e : ℕ),
    SatBound P f e ∧ Tendsto (fun n => f n / n) atTop (nhds 0) ∧
    f =O[atTop] InterpolationRate.satRate := by
  obtain ⟨P,A,e,h⟩ := SatBridge.exists_interpolation
  let f := fun n => (A : ℝ)*InterpolationRate.satRate n
  have hr : f =O[atTop] InterpolationRate.satRate :=
    (Asymptotics.isBigO_refl _ _).const_mul_left _
  exact ⟨P,f,e,h,(InterpolationRate.sublinear hr).tendsto (Eventually.of_forall h.1),hr⟩

theorem vertex_subexponential :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      g =O[atTop] InterpolationRate.octRate ∧
      ∀ n (x : GraphInput n) k, ∃ (t : ℕ) (yes : Bool),
        Clock.First (motor M) (start M (input x k)) t yes ∧
        (yes = true ↔ ∃ D : Finset (Fin n), D.card ≤ k ∧
          (x.graph.induce {v | v ∉ D}).IsBipartite) ∧
        ValidOutput x k ((step M)^[t] (start M (input x k))).emitted ∧
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k := by
  obtain ⟨Q,a,cover⟩ := Cubic.exists_cover
  obtain ⟨P,f,e,sat,lim,rate⟩ := sat_program
  obtain ⟨M,d,g,nonneg,sub,_,interp,run⟩ := Tape.vertex_time cover sat (.inl lim)
  exact ⟨M,d,g,nonneg,sub,interp rate,run⟩

theorem edge_subexponential :
    ∃ (M : Program) (d : ℕ) (g : ℕ → ℝ), (∀ k, 0 ≤ g k) ∧
      Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      g =O[atTop] InterpolationRate.octRate ∧
      ∀ n (x : GraphInput n) k, ∃ (t : ℕ) (yes : Bool),
        Clock.First (motor M) (start M (input x k)) t yes ∧
        (yes = true ↔ ∃ D : Finset x.graph.edgeSet, D.card ≤ k ∧
          (x.graph.deleteEdges (EdgeTheorem.removed _ D)).IsBipartite) ∧
        EdgeValidOutput x k ((step M)^[t] (start M (input x k))).emitted ∧
        (t : ℝ) ≤ ((n : ℝ)+2)^d * (2 : ℝ)^g k := by
  obtain ⟨Q,a,cover⟩ := Cubic.exists_cover
  obtain ⟨P,f,e,sat,lim,rate⟩ := sat_program
  obtain ⟨M,d,g,nonneg,sub,_,interp,run⟩ := Tape.edge_time cover sat (.inl lim)
  exact ⟨M,d,g,nonneg,sub,interp rate,run⟩

end OCT
