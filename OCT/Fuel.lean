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

/-- Unary variable indices, clause headers, signs and copying the
result onto the input tape. -/
def inputCharge (n clauses : Nat) := 64*(n+1)*(clauses+1)

/-- The visit, reconstruction of its query lists, and timeout checks
each make at most one time-sliced call per trace entry. This full-scan
charge also pays for the extra pass over both lists. A call receives
at most t ticks and one timeout check even if no answer is available. -/
def work := 4 * RegionSearch.work (backend lim t) G hg k n rs
  (fun m Q => t+1 + inputCharge m Q.length)

theorem calls_le (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) :
    3 * RegionSearch.callCount (backend lim t) G hg k n rs ≤ 3 * (rs.length*(n+1)) :=
  Nat.mul_le_mul_left _ (RegionSearch.callCount_le _ _ _ _ _ _ hsize)

private theorem charge_bound (g r n t z : Nat) (e : g+r+n+t+2 ≤ z) :
    4*(1 + r*(RegionSearch.scanBound (g+n+2) +
      (n+1)*(t+1 + inputCharge n (RegionSearch.clauseCap n)))) ≤ z^30 := by
  have hz : 2 ≤ z := by omega
  have pos : 1 ≤ z := by omega
  have hh : z ≤ z^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 3)
  have cap : RegionSearch.clauseCap n + 1 ≤ 111*z^2 := by
    unfold RegionSearch.clauseCap
    have s : n ≤ z := by omega
    have x : z ≤ z^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 2)
    have y : (2*n)^2 ≤ 4*z^2 := by
      calc
        _ ≤ (2*z)^2 := by gcongr
        _ = _ := by ring
    omega
  have costs : t+1 + inputCharge n (RegionSearch.clauseCap n) ≤ z^16 := by
    have l : 7105 ≤ z^13 :=
      (by decide : 7105 ≤ 2^13).trans (Nat.pow_le_pow_left hz _)
    unfold inputCharge
    calc
      _ ≤ z^3 + 64*z*(111*z^2) := by gcongr <;> omega
      _ = 7105*z^3 := by ring
      _ ≤ z^13*z^3 := by gcongr
      _ = _ := by ring
  have scan : RegionSearch.scanBound (g+n+2) ≤ z^23 := by
    have l : 131072 ≤ z^17 :=
      (by decide : 131072 ≤ 2^17).trans (Nat.pow_le_pow_left hz _)
    unfold RegionSearch.scanBound
    calc
      _ ≤ z^17*z^6 := by gcongr; omega
      _ = _ := by ring
  have one : 1 ≤ z^24 := Nat.one_le_pow _ _ pos
  have small : z^18 ≤ z^24 := Nat.pow_le_pow_right pos (by decide)
  have twelve : 12 ≤ z^6 :=
    (by decide : 12 ≤ 2^6).trans (Nat.pow_le_pow_left hz _)
  calc
    _ ≤ 4*(1+z*(z^23+z*z^16)) := by gcongr <;> omega
    _ = 4*(1+z^24+z^18) := by ring
    _ ≤ 12*z^24 := by omega
    _ ≤ z^6*z^24 := by gcongr
    _ = _ := by ring

theorem work_le (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) :
    work lim t G hg k n rs ≤ (Fintype.card W + Fintype.card H + rs.length + n + t + 2)^30 := by
  have hc : oracleBound (fun m Q => t+1 + inputCharge m Q.length) n
      (t+1 + inputCharge n (RegionSearch.clauseCap n)) := by
    intro Q _ _ len
    dsimp only [inputCharge]
    gcongr
  have h := RegionSearch.work_le (backend lim t) G hg k n rs _ _ hsize hc
  exact (Nat.mul_le_mul_left 4 h).trans (charge_bound _ _ _ _ _ le_rfl)

end OCT.Fuel
