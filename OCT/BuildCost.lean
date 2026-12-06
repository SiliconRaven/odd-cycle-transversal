import OCT.Solver
import OCT.LayerCost
import OCT.RegionCost
import OCT.WeightCost

/-! Work for Solver.queries. The cut cover is an input; the weight
charge includes construction of the torso and the two transfer tables.
The layer charge accounts for repeated calls, and the region charge
includes lifting and the final column sort. -/

namespace OCT.BuildCost

open Network Resources

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
variable (w : ℕ) (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside]
  (hg : Enumerates G) (Z : Finset H) (k i : ℕ)

/-- `w` is the price for one comparison or copy, including a lookup of
an original vertex label in the input enumeration. -/
def work : ℕ :=
  letI := Solver.orderH G hg
  let A := Weights.ofInstance G hg Z
  letI := Solver.orderP A
  let t := Weights.torsoTable G hg Z
  letI := Weights.torsoDec G hg Z t rfl
  let D := Solver.data A (Torso.net (original G) Z)
  let m := k+1
  let b := Rates.block m i
  WeightCost.charge G hg Z + LayerCost.work w A.bits D b +
    RegionCost.work Z m b (Layers.layer D) w

/-- The largest term comes from the layers. One extra power covers
adding the weight and region charges. -/
def exponent := 31*347+1

theorem work_le {q : ℕ} (hm : Fintype.card W = k+1) (hq : 4 ≤ q)
    (hW : Fintype.card W ≤ q) (hH : Fintype.card H ≤ q)
    (hp : 2^(Rates.block (k+1) i) ≤ q) (hd : Dimension.d (k+1) (Rates.block (k+1) i) ≤ q)
    (hB : Isolation.bound (2*Z.card + 2*Fintype.card W) ≤ q)
    (hL : 2*Z.card + 2*Fintype.card W ≤ q) (hw : w ≤ q^30) :
    work w G hg Z k i ≤ q^exponent := by
  let _ := Solver.orderH G hg
  let A := Weights.ofInstance G hg Z
  let _ := Solver.orderP A
  let t := Weights.torsoTable G hg Z
  let _ := Weights.torsoDec G hg Z t rfl
  let D := Solver.data A (Torso.net (original G) Z)
  let m := k+1
  let b := Rates.block m i
  have h2 : 2 ≤ q := by omega
  have mpos : 0 < m := Nat.succ_pos k
  have hmq : m ≤ q := hm.symm.le.trans hW
  have hb : b ≤ q := (Rates.block_bounds (i := i) mpos).2.1.trans hmq
  have hP : Fintype.card (Port W) = 2*m := by simp [Port, hm, m, mul_comm]
  have hU : Fintype.card ↥Z ≤ q := by rw [Fintype.card_coe]; exact (Finset.card_le_univ Z).trans hH
  have hl : A.L ≤ q := by simpa only [A, Weights.ofInstance, Fintype.card_coe] using hL
  have hb' : A.B ≤ q := by simpa only [A, Weights.ofInstance, Fintype.card_coe] using hB
  have hn : A.n ≤ q := (Isolation.count_le A.L).trans hb'
  have hbits := WeightCost.bits_le A h2 hl hn hb'
  have hdata : Layers.Bounds D A.bits _ _ := Solver.data_bounds A _
  have hword : Within q 30 w := hw
  have weights := WeightCost.charge_graph G hg Z h2 hW hH hb'
  have layers : Within q (31*347) (LayerCost.work w A.bits D b) := by
    have hdeg : Within q 1 D.degree := Within.linear hl
    have hpair := (Within.linear h2).mul (Within.linear hmq)
    have ha := (((Within.linear hq).add (Within.linear hU) h2).add hpair h2).add (Within.linear hb) h2
    have hbase : Within q 31 (LayerCost.base w m b A.bits D) :=
      (((ha.add (Within.linear hd) h2).add hdeg h2).add hbits h2).add hword h2
    exact (hbase.pow 347).smaller (LayerCost.work_le w hdata mpos hP hP b)
  have regions : Within q (31*20) (RegionCost.work Z m b (Layers.layer D) w) := by
    have cnt (j : ℕ) (hj : j ≤ b) : (Layers.layer D j).card ≤ Dimension.d m b :=
      LayerCost.layer_card hdata mpos hP hP hj
    have size (j : ℕ) (hj : j ≤ b) (Y : Finset ↥Z) (hY : Y ∈ Layers.layer D j) : Y.card ≤ b := by
      rw [Layers.layer_eq hdata] at hY
      exact ((Shadow.layer_spec _ _ _ _ j).2.1 Y hY).le.trans hj
    have ha := ((Within.linear hq).add (Within.linear hp) h2).add (Within.linear hd) h2
    have hbase : Within q 31 (4 + 2^b + Dimension.d m b + m + Fintype.card H + w) :=
      ((ha.add (Within.linear hmq) h2).add (Within.linear hH) h2).add hword h2
    exact (hbase.pow 20).smaller (RegionCost.work_le Z m b _ w _ size cnt)
  change Within q exponent (WeightCost.charge G hg Z + LayerCost.work w A.bits D b +
    RegionCost.work Z m b (Layers.layer D) w)
  rw [Nat.add_right_comm]
  exact (weights.add regions h2).add layers h2

end OCT.BuildCost
