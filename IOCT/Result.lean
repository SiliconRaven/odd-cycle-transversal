import IOCT.ForwardTime
import IOCT.ReverseTime
import IOCT.Pack

/-! Public IOCT results. Subexponential time here means first halt of
one fixed decision machine. An effective bound additionally supplies
a computable cutoff. CliqueFPT requires a computable multiplier. -/
namespace IOCT
open OCT Filter
open scoped Asymptotics

abbrev ProblemClock := OracleMachine.Program → ℕ → (ℕ → ℝ) → Prop

def Subexp (solve : ProblemClock) : Prop :=
  ∃ P d g, solve P d g ∧ Tendsto (fun k => g k / k) atTop (nhds 0)

def EffectiveSubexp (solve : ProblemClock) : Prop :=
  ∃ P d g D, solve P d g ∧ Tendsto (fun k => g k / k) atTop (nhds 0) ∧
    Computable D ∧ CliqueBound.Cutoff g D

def OctRate (solve : ProblemClock) : Prop :=
  ∃ P d g, solve P d g ∧ g =O[atTop] InterpolationRate.octRate

/-- No complexity assumption. The pinned problem has two nondeletable
terminals numbered 0 and 1 on a bipartite input. -/
theorem subexp_iff_pinned : Subexp TimeBound ↔ Subexp Pinned.TimeBound := by
  constructor
  · rintro ⟨_,_,_,run,sub⟩
    exact Forward.subexponential run sub
  · rintro ⟨_,_,_,run,sub⟩
    obtain ⟨M,e,f,_,lim,clock⟩ := of_pinned run sub
    exact ⟨M,e,f,clock,lim⟩

/-- Without an effective cutoff the multiplier in this conclusion
is an arbitrary function. It need not be supplied to the machine. -/
theorem clique_consequence (h : Subexp TimeBound ∨ Subexp Pinned.TimeBound) :
    ∃ M a F, CliqueTime M a F := by
  rcases h with ⟨_,_,_,run,sub⟩ | ⟨_,_,_,run,sub⟩
  · exact weak_clique run sub
  · exact Pinned.weak_clique run sub

/-- The hypothesis is the usual fixed-parameter hardness conjecture
for Clique. No separation of complexity classes is assumed elsewhere. -/
theorem conditional_lower_bound (hard : ¬ CliqueFPT) :
    ¬ EffectiveSubexp TimeBound ∧ ¬ EffectiveSubexp Pinned.TimeBound := by
  constructor
  · rintro ⟨_,_,_,D,run,_,comp,cut⟩
    exact hard (effective_clique run D comp cut)
  · rintro ⟨_,_,_,D,run,_,comp,cut⟩
    exact hard (Pinned.effective_clique run D comp cut)

theorem oct_rate_excluded (hard : ¬ CliqueFPT) :
    ¬ OctRate TimeBound ∧ ¬ OctRate Pinned.TimeBound := by
  constructor
  · rintro ⟨_,_,_,run,rate⟩
    exact hard (oct_rate_implies_clique run rate)
  · rintro ⟨_,_,_,run,rate⟩
    exact hard (Pinned.oct_rate_implies_clique run rate)

end IOCT
