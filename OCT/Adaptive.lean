import OCT.Solver
import OCT.Premises
import OCT.Fuel
import OCT.Race
import OCT.Preflight

/-! Adaptive compression. A failed timed call returns none. A completed
negative decision returns some none. The program needs only the limited
SAT procedure, never the exponent in a running-time bound. -/

namespace OCT.Adaptive

/-- One implementation and one bound for the entire input family. Only
the time-limited procedure is passed to the runtime algorithm. -/
def Ready (lim : Fuel.Limited) : Prop :=
  ∃ dec ticks f e, Fuel.Spec lim dec ticks ∧ Premises.Solver dec ticks f e

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
variable (lim : Fuel.Limited) (G : Instance W H) [DecidableRel G.inside]
  [DecidableRel G.cross] [DecidableRel G.outside] (hg : Network.Enumerates G)
  (Z : Finset H) (k c : ℕ)

/-- Test the cheap size guard before constructing any matrices or queries. -/
def attempt (t i : ℕ) : Option (Option (Iterative.Assignment W H)) :=
  if Preflight.fastBase k (Fintype.card W + Fintype.card H) c i ≤ t then
    Fuel.run lim t G hg k (Rates.padded Solver.factor (k+1) i) (Solver.queries G hg Z k i)
  else none

variable {dec : SatSearch.SAT} {ticks : RegionSearch.Cost} {f : ℕ → ℝ} {e : ℕ}

theorem attempt_eq (hs : Fuel.Spec lim dec ticks)
    (hm : Fintype.card W = k+1) (hz : Torso.CutCover (Network.original G) Z)
    {t i : ℕ} {s : Option (Iterative.Assignment W H)}
    (h : attempt lim G hg Z k c t i = some s) :
    s = RegionSearch.run dec G hg k (Rates.padded Solver.factor (k+1) i)
      (Solver.queries G hg Z k i) := by
  unfold attempt at h
  split at h
  · exact Fuel.run_eq lim t G hg k _ _ hs (Solver.queries_spec G hg hm i Z hz).2.1 h
  · contradiction

/-- A witness for the analysis. No part of this ceiling is computed by
the runtime scheduler. -/
noncomputable def deadline (k I c e : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℕ :=
  let n := Rates.padded Solver.factor (k+1) i
  max 1 (max (Preflight.fastBase k I c i) ((n+2)^(9*e) * ⌈Real.exp (f n)⌉₊))

theorem attempt_done (hs : Fuel.Spec lim dec ticks) (hf : Premises.Solver dec ticks f e)
    (hm : Fintype.card W = k+1) (hz : Torso.CutCover (Network.original G) Z)
    {t i : ℕ} (ht : deadline k (Fintype.card W + Fintype.card H) c e f i ≤ t) :
    attempt lim G hg Z k c t i =
      some (RegionSearch.run dec G hg k (Rates.padded Solver.factor (k+1) i)
        (Solver.queries G hg Z k i)) := by
  simp only [deadline, max_le_iff] at ht
  rw [attempt, ite_eq_left ht.2.1]
  exact Fuel.run_done lim t G hg k _ _ hs (Solver.queries_spec G hg hm i Z hz).2.1
    (hf.oracle _) ht.2.2

theorem success (hs : Fuel.Spec lim dec ticks) (hf : Premises.Solver dec ticks f e)
    (hm : Fintype.card W = k+1) (hz : Torso.CutCover (Network.original G) Z)
    {i t : ℕ} (hi : i ≤ Nat.log 2 (k+1))
    (ht : deadline k (Fintype.card W + Fintype.card H) c e f i ≤ t) :
    Race.Success k (attempt lim G hg Z k c) t :=
  ⟨i, hi, by rw [attempt_done lim G hg Z k c hs hf hm hz ht]; rfl⟩

theorem stops (ok : Ready lim) (hm : Fintype.card W = k+1)
    (hz : Torso.CutCover (Network.original G) Z) : Race.Stops k (attempt lim G hg Z k c) := by
  obtain ⟨dec, ticks, f, e, hs, hf⟩ := ok
  let T := deadline k (Fintype.card W + Fintype.card H) c e f 0
  exact ⟨T, le_max_left .., success lim G hg Z k c hs hf hm hz (Nat.zero_le _) le_rfl⟩

def run (ok : Ready lim) (hm : Fintype.card W = k+1)
    (hz : Torso.CutCover (Network.original G) Z) :=
  Race.run k (attempt lim G hg Z k c) (stops lim G hg Z k c ok hm hz)

theorem run_spec (ok : Ready lim) (hm : Fintype.card W = k+1)
    (hz : Torso.CutCover (Network.original G) Z) :
    let s := (run lim G hg Z k c ok hm hz).result
    (∀ a, s = some a → Iterative.Good G k a) ∧ (s = none → ¬ solves G k) := by
  let hit := run lim G hg Z k c ok hm hz
  have he : attempt lim G hg Z k c hit.fuel hit.index = some hit.result :=
    (Race.run_spec (stops lim G hg Z k c ok hm hz)).2.2.1
  obtain ⟨dec, ticks, f, e, hs, hf⟩ := ok
  have hr := attempt_eq lim G hg Z k c hs hm hz he
  change (∀ a, hit.result = some a → _) ∧ (hit.result = none → _)
  rw [hr]
  refine ⟨fun a ha => RegionSearch.run_valid _ _ _ _ _ _ hf.spec a ha, ?_⟩
  intro hn yes
  have h := (RegionSearch.run_spec dec G hg k (Rates.padded Solver.factor (k+1) hit.index)
    (Solver.queries G hg Z k hit.index) hf.spec).mpr
      ((Solver.queries_spec G hg hm hit.index Z hz).1.mp yes)
  rw [hn] at h
  cases h

/-- Preprocess once per compression, outside the retry loop. -/
def compress (pre : Solver.Preprocess) (hp : Solver.Covers pre)
    (lim : Fuel.Limited) (ok : Ready lim) (c : ℕ) : Iterative.Oracle :=
  fun W H _ _ _ _ G _ _ _ k =>
    if hg : Network.Enumerates G then
      if hm : Fintype.card W = k+1 then
        let Z := pre W H G hg
        (run lim G hg Z k c ok hm (hp W H G hg)).result
      else none
    else none

theorem compress_correct (pre : Solver.Preprocess) (hp : Solver.Covers pre)
    (lim : Fuel.Limited) (ok : Ready lim) (c : ℕ) :
    Iterative.Correct (compress pre hp lim ok c) := by
  intro W H _ _ _ _ G _ _ _ k hg hm
  simp only [compress, dite_eq_left hg, dite_eq_left hm]
  exact run_spec lim G hg (pre W H G hg) k c ok hm (hp W H G hg)

variable {V : Type} [Fintype V] [LinearOrder V]

def solve (pre : Solver.Preprocess) (hp : Solver.Covers pre)
    (lim : Fuel.Limited) (ok : Ready lim) (c : ℕ) (g : SimpleGraph V)
    [DecidableRel g.Adj] (k : ℕ) :=
  Iterative.solve (compress pre hp lim ok c) (compress_correct pre hp lim ok c) g k

theorem solve_iff (pre : Solver.Preprocess) (hp : Solver.Covers pre)
    (lim : Fuel.Limited) (ok : Ready lim) (c : ℕ) (g : SimpleGraph V)
    [DecidableRel g.Adj] (k : ℕ) :
    (solve pre hp lim ok c g k).found.isSome = true ↔
      ∃ D : Finset V, D.card ≤ k ∧ (g.induce {u | u ∉ D}).IsBipartite :=
  Iterative.solve_iff _ _ _ _

end OCT.Adaptive

