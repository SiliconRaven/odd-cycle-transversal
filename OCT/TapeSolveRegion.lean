import OCT.TapeSAT
import OCT.TapeCNF
import OCT.TapeRecover

/-! One bounded search on a deletion region. Every positive result includes
both the deletion mask and a proper coloring in the original coordinates. -/
namespace OCT.Stack.Region

open Network
open OracleMachine (Program)

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]
  (hg : Enumerates G) (J : Finset H) (k extra : ℕ)

def arity := (CNF.labels (CNF.region G J)).length + extra

def rule := SatSearch.index (CNF.labels (CNF.region G J))
  (allLabels (CNF.region G J) (enumerates G hg J)) extra

def query : SatSearch.Formula (arity G J extra) :=
  TapeSAT.pad (Counter.rename (rule G hg J extra) (CNF.compression G J k))

theorem query_bounds :
    let Q := query G hg J k extra
    let n := arity G J extra
    Counter.Width3 Q ∧ SatSearch.Covers Q ∧ Q.length+n ≤ RegionSearch.clauseCap n := by
  let R := CNF.region G J
  have w := CNF.budgeted_width R k
  have len := CNF.budgeted_length R k
  let f := rule G hg J extra
  obtain ⟨w,c,e⟩ := TapeSAT.pad_bounds (Counter.rename f (CNF.budgeted R k))
    ((Counter.width_rename _ _).mpr w)
  refine ⟨w,c,?_⟩
  let n := arity G J extra
  have small : R.w.length ≤ n := by unfold n arity; rw [CNF.labels_length]; unfold R; omega
  have lim : (CNF.budgeted R k).length ≤ 104*n+(2*n)^2 := len.trans (by gcongr)
  simp only [Counter.length_rename] at e
  change (query G hg J k extra).length = (CNF.budgeted R k).length + n at e
  change (query G hg J k extra).length+n ≤ 106*n+(2*n)^2
  omega

theorem query_iff :
    (∃ a, Counter.Sat (query G hg J k extra) a) ↔ CNF.Restricted G J k := by
  have base := SatSearch.regionFormula_iff G hg J k extra
  simp only [SatSearch.regionFormula, SatSearch.number, SatSearch.pad_iff] at base
  simp only [query, TapeSAT.sat_pad]
  exact base

def witness (votes : Bits) :=
  CNF.recover G J (decode (CNF.region G J) (enumerates G hg J) extra votes)

theorem witness_valid (a : Fin (arity G J extra) → Bool)
    (ha : Counter.Sat (query G hg J k extra) a) :
    CNF.Valid G k (witness G hg J extra (List.ofFn a)) := by
  have e : decode (CNF.region G J) (enumerates G hg J) extra (List.ofFn a) =
      a ∘ rule G hg J extra := by
    funext v
    exact getD_ofFn a (rule G hg J extra v)
  unfold witness
  rw [e]
  apply CNF.recover_valid G J k (by intro v; simp [← List.mem_toFinset, hg.wtotal])
    (by intro v; simp [← List.mem_toFinset, hg.htotal])
  exact (Counter.sat_rename _ _ _).mp ((TapeSAT.sat_pad _ _).mp ha)

end OCT.Stack.Region

namespace OCT.Stack.Region

open Network
open OracleMachine (Program)
variable (P : Program) (t : ℕ)
  {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]
  (hg : Enumerates G) (J : Finset H) (k extra : ℕ)

/-- The outer option records timeout, the inner one feasibility. -/
def solve : Option (Option (CNF.Solution W H)) :=
  match TapeSAT.run P t (query G hg J k extra) with
  | [] => none
  | false :: _ => some none
  | true :: votes => some (some (witness G hg J extra votes))

variable {P t G hg J k extra} {dec : SatSearch.SAT} {ticks : RegionSearch.Cost}

theorem solve_sound (runs : TimedSAT.Runs (OracleMachine.sat P) dec ticks)
    (ok : SatSearch.Spec dec) :
    let s := solve P t G hg J k extra
    (s = some none → ¬CNF.Restricted G J k) ∧
      ∀ a, s = some (some a) → CNF.Valid G k a ∧ CNF.Restricted G J k := by
  obtain ⟨w,c,_⟩ := query_bounds G hg J k extra
  rcases TapeSAT.sound (t := t) runs ok w c with miss|⟨no,neg⟩|⟨a,sat,yes⟩
  · simp [solve, miss]
  · simp [solve, no, mt (query_iff G hg J k extra).mpr neg]
  · have valid := witness_valid G hg J k extra a sat
    have good := (query_iff G hg J k extra).mp ⟨a,sat⟩
    simp [solve, yes, valid, good]

theorem solve_ready {f : ℕ → ℝ} {e : ℕ} (runs : TimedSAT.Runs (OracleMachine.sat P) dec ticks)
    (ok : Premises.Solver dec ticks f e)
    (cap : (arity G J extra + 2)^(9*e) * ⌈Real.exp (f (arity G J extra))⌉₊ ≤ t) :
    (solve P t G hg J k extra).isSome = true := by
  obtain ⟨w,c,len⟩ := query_bounds G hg J k extra
  have h := TapeSAT.ready runs ok w c len cap
  unfold solve
  rcases e : TapeSAT.run P t (query G hg J k extra) with _|⟨_|_,_⟩ <;> simp_all

end OCT.Stack.Region

namespace OCT.Stack
open Region Parts

variable {X : Type} {src : X → Bits} {k t extra : X → ℕ}
  {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Network.Enumerates (G x))
  (J : (x : X) → Finset (H x)) (P : OracleMachine.Program)

theorem Poly.solveQuery (ht : Poly src (fun x => unary (t x)))
    (h : Poly src (fun x => fullCode (G x) (hg x)))
    (hj : Poly src (fun x => mask (G x) (hg x) (J x)))
    (formula : Poly src (fun x => OracleMachine.satInput (arity (G x) (J x) (extra x))
      (query (G x) (hg x) (J x) (k x) (extra x)))) :
    Poly src (fun x => resultCode (G x) (hg x) (Region.solve P (t x) (G x) (hg x) (J x) (k x) (extra x))) := by
  let R := fun x => CNF.region (G x) (J x)
  let r := fun x => enumerates (G x) (hg x) (J x)
  have adj := Poly.component R r (Poly.region G hg J h hj)
  have ans := Poly.satSearch P ht formula
  have sol := Poly.recoverSolution G hg J extra h hj adj ans.tail
  have yes := (Poly.constant src [true]).append sol
  have no := Poly.chooseWord Option.isNone ans (Poly.constant src []) (Poly.constant src [false])
  have code := Poly.chooseWord (·.getD false) ans yes no
  refine code.congr (fun _ => rfl) (fun x => ?_)
  unfold Region.solve
  rcases TapeSAT.run P (t x) (query (G x) (hg x) (J x) (k x) (extra x)) with _ | ⟨_ | _,_⟩ <;> rfl

theorem Poly.regionLabels (h : Poly src (fun x => fullCode (G x) (hg x)))
    (hj : Poly src (fun x => mask (G x) (hg x) (J x))) :
    Poly src (fun x => unary (CNF.labels (CNF.region (G x) (J x))).length) := by
  let R := fun x => CNF.region (G x) (J x)
  let r := fun x => enumerates (G x) (hg x) (J x)
  have m := (given R r (Poly.region G hg J h hj)).m
  refine ((Poly.constant src (unary 23)).mul m).congr (fun _ => rfl) (fun x => ?_)
  change unary (23*Fintype.card (CNF.Region (W x) (J x))) = unary (CNF.labels (R x)).length
  rw [CNF.labels_length, ← List.toFinset_card_of_nodup (r x).wnodup, (r x).wtotal, Finset.card_univ]

theorem Poly.solveRegion (ht : Poly src (fun x => unary (t x)))
    (h : Poly src (fun x => fullCode (G x) (hg x)))
    (hj : Poly src (fun x => mask (G x) (hg x) (J x)))
    (hk : Poly src (fun x => unary (k x))) (he : Poly src (fun x => unary (extra x))) :
    Poly src (fun x => resultCode (G x) (hg x) (Region.solve P (t x) (G x) (hg x) (J x) (k x) (extra x))) := by
  let R := fun x => CNF.region (G x) (J x)
  let r := fun x => enumerates (G x) (hg x) (J x)
  have n := (Poly.regionLabels G hg J h hj).add he
  have f := Poly.budgeted R r (fun x => allLabels (R x) (r x)) extra (Poly.region G hg J h hj) hk
  exact Poly.solveQuery G hg J P ht h hj (n.satPad f)

end OCT.Stack
