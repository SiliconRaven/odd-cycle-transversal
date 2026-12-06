import OCT.Adaptive
import OCT.Budget
import OCT.IterativeCost

/-! Bit-work account of the adaptive algorithm. Charge cut covering once.
Each attempted fuel/index pair pays for its own size calculation and
comparison. Only passing pairs construct queries or access the SAT oracle. -/

namespace OCT.AdaptiveCost

open Resources

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
variable (lim : Fuel.Limited) (G : Instance W H) [DecidableRel G.inside]
  [DecidableRel G.cross] [DecidableRel G.outside] (hg : Network.Enumerates G)
  (Z : Finset H) (k c : ℕ)

/-- Account for the guard with enough bits for the base and fuel.
The last term pays for the surrounding scheduler tests and counter updates. -/
def guardWork (k I c t i : ℕ) :=
  Preflight.charge k I c i + BitWork.word ((I+c+4)^11 + t) +
    (k+t+2)*Envelope.scalar (I+t+4)

theorem guard_fits {k I c t i : ℕ} (hk : k < I) (hi : i ≤ Nat.log 2 (k+1)) :
    Preflight.fastBase k I c i < 2^((I+c+4)^11+t) ∧ t < 2^((I+c+4)^11+t) :=
  ⟨(Preflight.fastBase_lt hk hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
   Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem guard_le {k I c t i : ℕ} (hk : k < I) (hi : i ≤ Nat.log 2 (k+1)) :
    Within (I+c+4+t+2) 258 (guardWork k I c t i) := by
  let x := I+c+4+t+2
  have hx : 2 ≤ x := by unfold x; omega
  have h : Within x 1 (I+c+4) := Within.linear (by unfold x; omega)
  have ht : Within x 1 t := Within.linear (by unfold x; omega)
  have ha := (h.pow 256).smaller (Preflight.charge_le (c := c) hk hi)
  have hw : Within x 12 ((I+c+4)^11+t) := (h.pow 11).add ht hx
  have hw' : 2 ≤ (I+c+4)^11+t := by
    have := Nat.le_pow (a := I+c+4) (show 0 < 11 by decide)
    omega
  have hb := (hw.pow 14).smaller (BitWork.word_le hw' le_rfl)
  have hs : Within x 1 (I+t+4) := Within.linear (by unfold x; omega)
  have hm : Within x 1 (k+t+2) := Within.linear (by unfold x; omega)
  have hd := hm.mul ((hs.pow 30).smaller (Envelope.scalar_bound (by omega)))
  have hab := (ha.add hb hx).add hd hx
  rw [show max (max (1*256) (12*14) + 1) (1 + 1*30) + 1 = 258 by decide] at hab
  exact hab

/-- Charge a full extra search pass per output bit for witness
materialization. This includes component expansion and incidence scans. -/
def searchWork (t i : ℕ) :=
  let I := Fintype.card W + Fintype.card H
  let n := Rates.padded Solver.factor (k+1) i
  let rs := Solver.queries G hg Z k i
  (2*I+1) * Fuel.work lim t G hg k n rs * Envelope.scalar (I + rs.length + n + t + 2)

def attemptWork (t i : ℕ) :=
  let I := Fintype.card W + Fintype.card H
  guardWork k I c t i +
    if Preflight.fastBase k I c i ≤ t then
      BuildCost.work (Envelope.scalar (Envelope.q k I c i)) G hg Z k i +
        searchWork lim G hg Z k t i
    else 0

def searchDegree := 3 + (varDegree Solver.factor + 6)*60

theorem search_le (hm : Fintype.card W = k+1) (hz : Torso.CutCover (Network.original G) Z)
    {t i : ℕ} (hi : i ≤ Nat.log 2 (k+1))
    (ht : Envelope.q k (Fintype.card W + Fintype.card H) c i ≤ t) :
    Within (Fintype.card W + Fintype.card H+c+4+t+2) searchDegree (searchWork lim G hg Z k t i) := by
  let I := Fintype.card W + Fintype.card H
  let q := Envelope.q k I c i
  let x := I+c+4+t+2
  let n := Rates.padded Solver.factor (k+1) i
  let rs := Solver.queries G hg Z k i
  let y := I+rs.length+n+t+2
  have hx : 2 ≤ x := by unfold x; omega
  have hqx : q ≤ x := ht.trans (by unfold x; omega)
  have hI : Within x 1 I := Within.linear (by unfold x; omega)
  have ht' : Within x 1 t := Within.linear (by unfold x; omega)
  obtain ⟨_, hv, hr⟩ := Solver.queries_spec G hg hm i Z hz
  have hrs : Within x 3 rs.length := ((catalogue k I (Envelope.M c k) i).smaller hr).larger hqx
  have hn : Within x (varDegree Solver.factor) n := (padded Solver.factor hi).larger hqx
  have hy : Within x (varDegree Solver.factor + 6) y := by
    have h := (((hI.add hrs hx).add hn hx).add ht' hx).add (Within.linear hx) hx
    exact h.raise (by omega) (by unfold varDegree; omega)
  have ha := ((Within.linear hx).mul hI).succ hx
  have hb := (hy.pow 30).smaller (Fuel.work_le lim t G hg k n rs hv)
  have hc := (hy.pow 30).smaller (Envelope.scalar_bound (by unfold y; omega))
  unfold searchDegree
  rw [show 3 + (varDegree Solver.factor + 6)*60 =
    3 + (varDegree Solver.factor + 6)*30 + (varDegree Solver.factor + 6)*30 by omega]
  exact (ha.mul hb).mul hc

def attemptDegree := max 258 (max BuildCost.exponent searchDegree + 1) + 1

theorem attempt_le (hm : Fintype.card W = k+1) (hz : Torso.CutCover (Network.original G) Z)
    (hL : 2*Z.card + 2*Fintype.card W ≤ c*(k+1)^3) {t i : ℕ} (hi : i ≤ Nat.log 2 (k+1)) :
    Within (Fintype.card W + Fintype.card H+c+4+t+2) attemptDegree
      (attemptWork lim G hg Z k c t i) := by
  let I := Fintype.card W + Fintype.card H
  let x := I+c+4+t+2
  have hx : 2 ≤ x := by unfold x; omega
  have hk : k < I := by unfold I; omega
  have ha : Within x 258 (guardWork k I c t i) := guard_le hk hi
  unfold attemptWork
  dsimp only
  split
  · rename_i h
    rw [Preflight.fastBase_eq] at h
    have hqx : Envelope.q k I c i ≤ x := h.trans (by unfold x; omega)
    have hb : Within (Envelope.q k I c i) BuildCost.exponent
        (BuildCost.work (Envelope.scalar (Envelope.q k I c i)) G hg Z k i) :=
      Budget.query_bound G hg Z hm le_rfl hL
    exact ha.add ((hb.larger hqx).add (search_le lim G hg Z k c hm hz hi h) hx) hx
  · have hz' : Within x (max BuildCost.exponent searchDegree + 1) 0 := Nat.zero_le _
    exact ha.add hz' hx

variable {dec : SatSearch.SAT} {ticks : RegionSearch.Cost} {f : ℕ → ℝ} {e : ℕ}

theorem deadline_mono {I J i : ℕ} (h : I ≤ J) :
    Adaptive.deadline k I c e f i ≤ Adaptive.deadline k J c e f i := by
  simp only [Adaptive.deadline, Preflight.fastBase_eq]
  unfold Resources.base
  dsimp only
  gcongr

theorem scale_le_deadline (I i : ℕ) : c ≤ Adaptive.deadline k I c e f i := by
  have hc : c ≤ c*(k+1)^3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  unfold Adaptive.deadline
  rw [Preflight.fastBase_eq]
  have hm := (Resources.base_bounds k I (Envelope.M c k) i).2.2.2.1
  have h : c ≤ Envelope.M c k :=
    (hc.trans (Nat.le_add_left _ 2)).trans (Nat.le_add_right _ _)
  exact (h.trans hm).trans ((le_max_left _ _).trans (le_max_right _ _))

def raceWork (ok : Adaptive.Ready lim) (hm : Fintype.card W = k+1)
    (hz : Torso.CutCover (Network.original G) Z) :=
  Race.work k (attemptWork lim G hg Z k c) (Adaptive.run lim G hg Z k c ok hm hz)

/-- A successful deadline for any single index suffices. It need not be
the index that actually produced the answer. -/
theorem race_le (ok : Adaptive.Ready lim) (hm : Fintype.card W = k+1)
    (hz : Torso.CutCover (Network.original G) Z) (hs : Fuel.Spec lim dec ticks)
    (hf : Premises.Solver dec ticks f e) (hL : 2*Z.card + 2*Fintype.card W ≤ c*(k+1)^3)
    {I i T : ℕ} (hI : Fintype.card W + Fintype.card H ≤ I) (hi : i ≤ Nat.log 2 (k+1))
    (ht : Adaptive.deadline k I c e f i ≤ T) :
    Within (I+T+2) (2*(attemptDegree+4)) (raceWork lim G hg Z k c ok hm hz) := by
  let J := Fintype.card W + Fintype.card H
  have hT : 1 ≤ T := (le_max_left ..).trans ht
  have hC := (scale_le_deadline k c I i).trans ht
  have hu := Adaptive.success lim G hg Z k c hs hf hm hz hi ((deadline_mono k c hI).trans ht)
  have hr := Race.work_le (I := J+c+4) (a := attemptDegree)
    (ticks := attemptWork lim G hg Z k c) (Adaptive.stops lim G hg Z k c ok hm hz)
    (by unfold J; omega) (fun t i _ hi => attempt_le lim G hg Z k c hm hz hL hi) hT hu
  have he : Within (I+T+2) 2 (J+c+4+T+2) := by
    unfold Within
    have hx : 3 ≤ I+T+2 := by omega
    rw [pow_two]
    exact (show J+c+4+T+2 ≤ 3*(I+T+2) by unfold J; omega).trans
      (Nat.mul_le_mul_right _ hx)
  exact (he.pow _).smaller hr

/-- Two duplicate and coverage tests, construction of the two finsets
and cardinal guard, including comparisons and copies. -/
def enumWork (I : ℕ) := 8*(I+1)^2 * Envelope.scalar (I+4)

theorem enum_le (I : ℕ) : Within (I+4) 35 (enumWork I) := by
  have h : Within (I+4) 3 8 := Nat.pow_le_pow_left (show 2 ≤ I+4 by omega) 3
  have h' : Within (I+4) 1 (I+1) := Within.linear (by omega)
  have hs : Within (I+4) 30 (Envelope.scalar (I+4)) := Envelope.scalar_bound (by omega)
  have he := (h.mul (h'.pow 2)).mul hs
  rw [show 3 + 1*2 + 30 = 35 by decide] at he
  exact he

variable (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
  (pt : Preprocess.Cost)

/-- The fee is attached to the split actually passed by Iterative.advance.
Cut covering is paid for once, before the first trial. -/
def fee (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) (lim : Fuel.Limited) (ok : Adaptive.Ready lim) : IterativeCost.Fee :=
  fun W H _ _ _ _ G _ _ _ k =>
    let I := Fintype.card W + Fintype.card H
    enumWork I +
      if hg : Network.Enumerates G then
        if hm : Fintype.card W = k+1 then
          let Z := Preprocess.wrap p W H G hg
          Preprocess.work p pt G hg (Envelope.scalar (I+4)) +
            raceWork lim G hg Z k (Envelope.scale C) ok hm (Preprocess.covers hp W H G hg)
        else 0
      else 0

def exponent (a : ℕ) := max 70 (max (2*(32*(a+12))) (2*(attemptDegree+4)) + 1) + 1

theorem bounded (ok : Adaptive.Ready lim) (hs : Fuel.Spec lim dec ticks)
    (hf : Premises.Solver dec ticks f e) {a I i T : ℕ} (hpt : Preprocess.Polynomial pt a)
    (hi : i ≤ Nat.log 2 (k+1)) (ht : Adaptive.deadline k I (Envelope.scale C) e f i ≤ T) :
    IterativeCost.Bounded (fee p hp pt lim ok) I k ((I+T+2)^exponent a) := by
  intro W H _ _ _ _ G _ _ _ hg hm hI
  let J := Fintype.card W + Fintype.card H
  let Z := Preprocess.wrap p W H G hg
  have hx : 2 ≤ I+T+2 := by omega
  have hj : Within (I+T+2) 2 (J+4) := by
    unfold Within
    rw [pow_two]
    exact (show J+4 ≤ 2*(I+T+2) by unfold J; omega).trans (Nat.mul_le_mul_right _ hx)
  have ha := (hj.pow 35).smaller (enum_le J)
  have hb := (hj.pow (32*(a+12))).smaller
    (Budget.pre_bound p hpt G hg (q := J+4) (by omega) (by unfold J; omega))
  have hc := race_le lim G hg Z k (Envelope.scale C) ok hm (Preprocess.covers hp W H G hg)
    hs hf (Envelope.grid hp G hg hm) hI hi ht
  simp only [fee, dite_eq_left hg, dite_eq_left hm]
  exact ha.add (hb.add hc hx) hx

variable {V : Type} [Fintype V] [LinearOrder V]

def solveWork (p : Preprocess.Procedure) {C : ℕ} (hp : Preprocess.Spec p C)
    (pt : Preprocess.Cost) (lim : Fuel.Limited) (ok : Adaptive.Ready lim)
    (g : SimpleGraph V) [DecidableRel g.Adj] (k I : ℕ) :=
  IterativeCost.solveWork (fee p hp pt lim ok)
    (Adaptive.compress (Preprocess.wrap p) (Preprocess.covers hp) lim ok (Envelope.scale C))
    (Adaptive.compress_correct (Preprocess.wrap p) (Preprocess.covers hp) lim ok (Envelope.scale C))
    g k I

theorem solveWork_le (ok : Adaptive.Ready lim) (hs : Fuel.Spec lim dec ticks)
    (hf : Premises.Solver dec ticks f e) {a I i T : ℕ} (hpt : Preprocess.Polynomial pt a)
    (g : SimpleGraph V) [DecidableRel g.Adj] (hn : Fintype.card V ≤ I) (hI : 1 ≤ I)
    (hi : i ≤ Nat.log 2 (k+1)) (ht : Adaptive.deadline k I (Envelope.scale C) e f i ≤ T) :
    solveWork p hp pt lim ok g k I ≤ (I+T+2)^(exponent a+22) := by
  have hT : 1 ≤ T := (le_max_left ..).trans ht
  have h := bounded lim k p hp pt ok hs hf hpt hi ht
  have hh : IterativeCost.Bounded (fee p hp pt lim ok) (Fintype.card V) k
      ((I+T+2)^exponent a * 1) := by
    rw [mul_one]
    intro W H _ _ _ _ G _ _ _ hg hm hb
    exact h W H G hg hm (hb.trans hn)
  unfold solveWork
  refine (IterativeCost.compose _ _ _ g k I hn hI (by omega) le_rfl hh).trans ?_
  rw [mul_one]
  have he : (I+T+2)^(exponent a+22) = (I+T+2)*(I+T+2)^(exponent a+21) :=
    pow_succ' _ (exponent a+21)
  rw [he]
  exact Nat.mul_le_mul_right _ (by omega : I ≤ I+T+2)

end OCT.AdaptiveCost

