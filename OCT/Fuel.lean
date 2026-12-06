import OCT.RegionSearch

/-! Time-limited SAT decisions on a single fixed region list (§9).
A provisional negative answer keeps the underlying search total. Check
only the queries on its resulting branch before returning any answer.
The outer option distinguishes timeout from a definite negative result. -/

namespace OCT.Fuel

open SatSearch (SAT Formula Covers)
open RegionSearch (Cost visit attempt calls arity oracleBound)

/-- The first argument is the time slice for one decision. -/
abbrev Limited := (t n : Nat) → Formula n → Option Bool

structure Spec (lim : Limited) (dec : SAT) (ticks : Cost) : Prop where
  sound : ∀ t n Q, Counter.Width3 Q → Covers Q → ∀ b, lim t n Q = some b → b = dec n Q
  ready : ∀ t n Q, Counter.Width3 Q → Covers Q → ticks n Q ≤ t → (lim t n Q).isSome = true

def backend (lim : Limited) (t : Nat) : SAT := fun n Q => (lim t n Q).getD false

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (lim : Limited) (t : Nat) (G : Instance W H) (hg : Network.Enumerates G)
  [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
  (k n : Nat) (rs : List (Finset H))

def run : Option (Option (CNF.Solution W H)) :=
  let dec := backend lim t
  let v := visit dec G hg k n rs
  if v.2.all (fun J => (calls dec G hg k n J).all (fun Q => (lim t _ Q).isSome))
  then some v.1 else none

private theorem visit_congr (a b : SAT)
    (eq : ∀ J ∈ (visit a G hg k n rs).2, attempt a G hg k n J = attempt b G hg k n J) :
    visit a G hg k n rs = visit b G hg k n rs := by
  induction rs with
  | nil => rfl
  | cons J xs ih =>
    cases e : attempt a G hg k n J with
    | none =>
      simp only [visit, e, List.forall_mem_cons] at eq
      simp only [visit, ← eq.1, e, ih eq.2]
    | some s =>
      have he := eq J (by simp [visit, e])
      simp only [visit, ← he, e]

private theorem checked {dec : SAT} {ticks : Cost} (ok : Spec lim dec ticks)
    (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n)
    (h : ∀ J ∈ (visit (backend lim t) G hg k n rs).2,
      ∀ Q ∈ calls (backend lim t) G hg k n J, (lim t _ Q).isSome = true) :
    run lim t G hg k n rs = some (RegionSearch.run dec G hg k n rs) := by
  let a := backend lim t
  have hp := RegionSearch.visited_prefix a G hg k n rs
  have eq := visit_congr G hg k n rs a dec (by
    intro J hJ
    have valid := (RegionSearch.calls_bound a G hg k n J (hsize J (hp.subset hJ))).2.2
    let F := SatSearch.regionFormula G hg J k (RegionSearch.padding G n J)
    have agree : ∀ Q ∈ (SatSearch.search a F).2, a _ Q = dec _ Q := by
      intro Q hQ
      obtain ⟨hw,hc,_⟩ := valid Q hQ
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (h J hJ Q hQ)
      have good := ok.sound t _ Q hw hc b hb
      change (lim t (arity G n J) Q).getD false = _
      rw [hb]
      exact good
    have he := SatSearch.search_congr a dec F agree
    unfold attempt SatSearch.solveRegion
    rw [he])
  unfold run
  dsimp only
  rw [ite_eq_left (by simpa only [List.all_eq_true] using h)]
  exact congrArg (fun v => some v.1) eq

theorem run_eq {dec : SAT} {ticks : Cost} (ok : Spec lim dec ticks)
    (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n)
    {s : Option (CNF.Solution W H)} (hs : run lim t G hg k n rs = some s) :
    s = RegionSearch.run dec G hg k n rs := by
  have hs' := hs
  unfold run at hs'
  dsimp only at hs'
  split at hs'
  · rename_i h
    simp only [List.all_eq_true] at h
    exact Option.some.inj (hs.symm.trans (checked lim t G hg k n rs ok hsize h))
  · contradiction

theorem run_done {dec : SAT} {ticks : Cost} {cap : Nat} (ok : Spec lim dec ticks)
    (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n)
    (hc : oracleBound ticks n cap) (ht : cap ≤ t) :
    run lim t G hg k n rs = some (RegionSearch.run dec G hg k n rs) := by
  apply checked lim t G hg k n rs ok hsize
  intro J hJ Q hQ
  have hp := RegionSearch.visited_prefix (backend lim t) G hg k n rs
  obtain ⟨e,_,each⟩ := RegionSearch.calls_bound (backend lim t) G hg k n J (hsize J (hp.subset hJ))
  obtain ⟨hw,ha,hl,_⟩ := each Q hQ
  have hcap : oracleBound ticks (arity G n J) cap := by rwa [e]
  exact ok.ready t _ Q hw ha ((hcap Q hw ha (by simpa only [e] using hl)).trans ht)

/-- The visit, reconstruction of its query lists, and timeout checks
each make at most one time-sliced call per trace entry. This full-scan
charge also pays for the extra pass over both lists. A call receives
at most t ticks and one timeout check even if no answer is available. -/
def work := 4 * RegionSearch.work (backend lim t) G hg k n rs (fun _ _ => t+1)

theorem calls_le (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) :
    3 * RegionSearch.callCount (backend lim t) G hg k n rs ≤ 3 * (rs.length*(n+1)) :=
  Nat.mul_le_mul_left _ (RegionSearch.callCount_le _ _ _ _ _ _ hsize)

theorem work_le (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) :
    work lim t G hg k n rs ≤ (Fintype.card W + Fintype.card H + rs.length + n + t + 2)^30 := by
  let z := Fintype.card W + Fintype.card H + rs.length + n + t + 2
  have h := RegionSearch.work_poly (backend lim t) G hg k n rs (fun _ _ => t+1) (t+1)
    hsize (fun _ _ _ _ => le_rfl)
  have four : 4 ≤ z^3 := (by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ 4*((Fintype.card W + Fintype.card H + rs.length + n + 2)^26*(t+1+1)) :=
      Nat.mul_le_mul_left _ h
    _ ≤ z^3*(z^26*z) := by gcongr <;> omega
    _ = z^30 := by rw [← pow_succ, ← pow_add]

end OCT.Fuel
