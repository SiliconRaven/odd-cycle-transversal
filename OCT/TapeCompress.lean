import OCT.TapeRegionList
import OCT.TapeSplit
import OCT.TapeValid

/-! Construct the one-step compressor used by the tape-machine proof. -/
namespace OCT.Tape

open Stack
variable {Q P : OracleMachine.Program} {c a e : ℕ} {f : ℕ → ℝ}
variable {sat : SatSearch.SAT} {ticks : RegionSearch.Cost}

namespace Call

def arity (p : Call) := Rates.padded Solver.factor (p.x.k+1) p.x.i

def guard (c : ℕ) (p : Call) :=
  Preflight.fastBase p.x.k p.x.n (Envelope.scale c) p.x.i ≤ p.x.t
instance (c : ℕ) (p : Call) : Decidable (guard c p) := inferInstanceAs (Decidable (_ ≤ _))

theorem local_guard (p : Call) (h : guard c p) :
    Preflight.fastBase p.x.k (Fintype.card p.W + Fintype.card p.H) (Envelope.scale c) p.x.i ≤ p.x.t := by
  have bound : Fintype.card p.W + Fintype.card p.H ≤ p.x.n := by
    have hS := Finset.card_le_univ p.S
    have hA := Finset.card_le_card p.valid.1
    simp only [W,H,Fintype.card_coe,Finset.card_sdiff_of_subset p.valid.1]
    simp only [Vertex,Fintype.card_fin] at hS
    omega
  apply le_trans _ h
  simp only [Preflight.fastBase_eq, Resources.base]
  gcongr

noncomputable def regions (p : Call) (Q : OracleMachine.Program) (a : ℕ) :=
  validRegions p.G p.hg Q a p.x.k p.x.i

noncomputable def search (p : Call) (Q P : OracleMachine.Program) (a : ℕ) :=
  Region.listSolve P p.x.t p.G p.hg p.x.k p.arity (p.regions Q a)

noncomputable def answer (p : Call) (Q P : OracleMachine.Program) (c a : ℕ) : Reply p.x :=
  if guard c p then
    (p.search Q P a).map (Option.map (Iterative.assemble p.S p.seed.1))
  else none

theorem answer_correct (p : Call) (hq : OracleMachine.CoverBound Q c a)
    (runs : TimedSAT.Runs (OracleMachine.sat P) sat ticks) (ok : SatSearch.Spec sat) :
    Accurate p.x p.S (p.answer Q P c a) := by
  by_cases pass : guard c p
  swap
  · simp [Accurate, answer, pass]
  have hv := validRegions_spec p.G p.hg (i := p.x.i) hq p.hm
  have sound : (p.search Q P a = some none → ¬solves p.G p.x.k) ∧
      (∀ s, p.search Q P a = some (some s) → Iterative.Good p.G p.x.k s) :=
    Region.listSolve_sound runs ok hv
  simp only [answer, ite_eq_left pass]
  rcases h : p.search Q P a with _ | (_ | s)
  · simp [Accurate]
  · exact ⟨by simp, fun _ yes => sound.1 h (p.feasible.mpr yes)⟩
  · have sol := (sound.2 s h).valid_assemble p.seed.1 p.valid.1 p.seed.2 p.proper
    simpa [Accurate] using sol

theorem answer_ready (p : Call) (hq : OracleMachine.CoverBound Q c a)
    (runs : TimedSAT.Runs (OracleMachine.sat P) sat ticks) (ok : Premises.Solver sat ticks f e)
    (ht : Timely (Envelope.scale c) e f p.x) : p.answer Q P c a ≠ none := by
  unfold Timely Adaptive.deadline at ht
  obtain ⟨pass, cap⟩ := (max_le_iff.mp (max_le_iff.mp ht).2)
  have hv := validRegions_spec p.G p.hg (i := p.x.i) hq p.hm
  have hs : (p.search Q P a).isSome = true := Region.listSolve_ready runs ok
    (fun J hJ => hv.padded p.hm (List.mem_toFinset.mpr hJ)) cap
  rw [answer, ite_eq_left (show guard c p from pass)]
  cases h : p.search Q P a <;> simp_all

theorem guard_poly (c : ℕ) : Poly code (fun p => [decide (guard c p)]) := by
  have h := (Poly.refl code).left
  exact Poly.fastBase_le h.right.left h.left.left (Poly.constant code (unary (Envelope.scale c)))
    h.right.right.left h.right.right.right

theorem arity_poly : Poly code (fun p => unary p.arity) := by
  have h := (Poly.refl code).left.right
  have m : Poly code (fun p => unary (p.x.k+1)) := h.left.succ
  have power : Poly code (fun p => unary (2^p.x.i)) := by
    refine (m.powCap2 h.right.left).congr (fun _ => rfl) (fun p => ?_)
    rw [min_eq_right (Nat.pow_le_of_le_log (Nat.succ_ne_zero _) p.x.scheduled)]
  exact ((Poly.constant code (unary Solver.factor)).mul m).mul power

theorem answer_poly (P : OracleMachine.Program) (hq : OracleMachine.CoverBound Q c a) :
    Poly code (fun p => reply (p.answer Q P c a)) := by
  refine (guard_poly c).branch ?_ ?_
  · let get := fun p : {p // guard c p} => p.val
    let sub := fun p => (get p).G
    let en := fun p => (get p).hg
    let rs := fun p => (get p).regions Q a
    have src := (Poly.refl code).reindex get
    have k := src.left.right.left
    have i := src.left.right.right.left
    have t := src.left.right.right.right
    have g := fullCode_poly.reindex get
    have r := Poly.validRegions sub en hq (fun p => (get p).hm) g k i t
      (fun p => (get p).local_guard p.property)
    have s := Poly.listSolve sub en rs P t g r k (arity_poly.reindex get)
    have final := reply_poly (call := get) (r := fun p => (get p).search Q P a) src s
    refine final.congr (fun _ => rfl) ?_
    intro p
    simp only [answer, ite_eq_left p.property, get]
  · refine (Poly.constant (fun p : {p // ¬ guard c p} => code p.val) []).congr
      (fun _ => rfl) ?_
    intro p
    simp only [answer, ite_eq_right p.property, reply]

end Call

noncomputable def compressor (hq : OracleMachine.CoverBound Q c a)
    (runs : TimedSAT.Runs (OracleMachine.sat P) sat ticks)
    (hs : Premises.Solver sat ticks f e) : Compressor (Envelope.scale c) e f where
  ans p := p.answer Q P c a
  correct p := p.answer_correct hq runs hs.spec
  ready p := p.answer_ready hq runs hs
  poly := Call.answer_poly _ hq

end OCT.Tape
