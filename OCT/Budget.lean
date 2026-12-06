import OCT.BuildCost
import OCT.Envelope
import OCT.Premises

/-! Local budgets shared by fixed and adaptive compression. -/
namespace OCT.Budget
open Resources

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]

theorem pre_bound (p : Preprocess.Procedure) {ticks : Preprocess.Cost} {a : ℕ}
    (ht : Preprocess.Polynomial ticks a)
    (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Network.Enumerates G)
    {q : ℕ} (h4 : 4 ≤ q) (hI : Fintype.card W + Fintype.card H ≤ q) :
    Preprocess.work p ticks G hg (Envelope.scalar q) ≤ q^(32*(a+12)) := by
  have h2 : 2 ≤ q := by omega
  have hdim : Within q 2 (Weights.dim W H) := by
    calc
      _ ≤ 4*q := by unfold Weights.dim; omega
      _ ≤ q^2 := by rw [pow_two]; gcongr
  have hx : Within q 3 (2+Weights.dim W H) := (Within.linear h2).add hdim h2
  have hy : Within q 30 (Envelope.scalar q) := Envelope.scalar_bound h2
  have hz : Within q 32 (2+Weights.dim W H+Envelope.scalar q) :=
    (hx.add hy h2).raise (by omega) (by decide)
  exact (Preprocess.work_le p ht G hg _).trans (hz.pow _)

theorem query_bound (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside]
    (hg : Network.Enumerates G) (Z : Finset H) {k I c i : ℕ}
    (hm : Fintype.card W = k+1) (hI : Fintype.card W + Fintype.card H ≤ I)
    (hL : 2*Z.card + 2*Fintype.card W ≤ c*(k+1)^3) :
    BuildCost.work (Envelope.scalar (Envelope.q k I c i)) G hg Z k i ≤
      (Envelope.q k I c i)^BuildCost.exponent := by
  obtain ⟨hq, hi, _, he, _, hp, hd⟩ := base_bounds k I (Envelope.M c k) i
  obtain ⟨hl, hb⟩ := Envelope.boundM hL
  exact BuildCost.work_le _ G hg Z k i hm (Envelope.four ..)
    ((Nat.le_add_right _ _).trans (hI.trans hi))
    ((Nat.le_add_left _ _).trans (hI.trans hi))
    hp hd (hb.trans he) (hl.trans he) (Envelope.scalar_bound hq)

end OCT.Budget
