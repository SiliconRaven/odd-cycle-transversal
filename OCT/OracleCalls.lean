import OCT.OracleMachine

/-! External calls in the order issued by the adaptive solver. These
lists describe an execution and are not computed by the solver. Entries
are occurrences, so an input queried twice is paid for twice. -/

namespace OCT.OracleCalls

inductive Event where
  | sat (t n : ℕ) (Q : SatSearch.Formula n)
  | cover (n : ℕ) (E : Closure.Table n) (S T : Finset (Fin n))

variable {cover : TimedCover.Machine} {sat : TimedSAT.Machine} {a c : ℕ} {f : ℕ → ℝ}
variable (h : External cover sat c a f)

def Event.steps (cover : TimedCover.Machine) (a : ℕ) (sat : TimedSAT.Machine) : Event → ℕ
  | .sat t n Q => (Clock.simulate sat.toMotor t (sat.init n Q)).steps
  | .cover n E S T => (TimedCover.execute cover a n E S T).steps

def Event.checks (cover : TimedCover.Machine) (a : ℕ) (sat : TimedSAT.Machine) : Event → ℕ
  | .sat t n Q => (Clock.simulate sat.toMotor t (sat.init n Q)).checks
  | .cover n E S T => (TimedCover.execute cover a n E S T).checks

def Event.encoding : Event → ℕ
  | .sat _ n Q => Fuel.inputCharge n Q.length
  | .cover n .. => Preprocess.codecCharge n

def Event.Valid : Event → Prop
  | .sat _ _ Q => Counter.Width3 Q ∧ SatSearch.Covers Q
  | .cover _ E S T => Preprocess.Loopless E ∧ Disjoint S T

def Event.meter (cover : TimedCover.Machine) (a : ℕ) (sat : TimedSAT.Machine) (e : Event) :=
  e.steps cover a sat + e.checks cover a sat + e.encoding

def total (m : Event → ℕ) (es : List Event) := (es.map m).sum

@[simp] theorem total_nil (m : Event → ℕ) : total m [] = 0 := rfl

@[simp] theorem total_append (m : Event → ℕ) (l r : List Event) :
    total m (l ++ r) = total m l + total m r := by simp [total]

private structure Bound (m : Event → ℕ) (es : List Event) (b : ℕ) : Prop where
  valid : ∀ e ∈ es, e.Valid
  le : total m es ≤ b

namespace Bound

variable {m : Event → ℕ} {l r : List Event} {b d : ℕ}

private theorem nil : Bound m [] b := ⟨by simp, Nat.zero_le _⟩

private theorem widen (h : Bound m l b) (hb : b ≤ d) : Bound m l d :=
  ⟨h.valid, h.le.trans hb⟩

private theorem append (h : Bound m l b) (g : Bound m r d) : Bound m (l++r) (b+d) :=
  ⟨fun e he => (List.mem_append.mp he).elim (h.valid e) (g.valid e),
   by rw [total_append]; exact Nat.add_le_add h.le g.le⟩

private theorem flat {α : Type} (xs : List α) (r : α → List Event) (b : α → ℕ)
    (h : ∀ i ∈ xs, Bound m (r i) (b i)) : Bound m (xs.flatMap r) (xs.map b).sum := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (h x (by simp)).append (ih (fun i hi => h i (by simp [hi])))

end Bound

private theorem sat_meter (t n : ℕ) (Q : SatSearch.Formula n) :
    Event.meter cover a sat (.sat t n Q) ≤ 2*(t+1+Fuel.inputCharge n Q.length) := by
  have h := Clock.simulate_bound sat.toMotor t (sat.init n Q)
  unfold Event.meter Event.steps Event.checks Event.encoding
  dsimp only at h ⊢
  omega

/-- A short-circuit test visits the first failure too. -/
def checked {α : Type} (ready : α → Bool) : List α → List α
  | [] => []
  | x::xs => x :: (if ready x then checked ready xs else [])

private theorem checked_prefix {α : Type} (ready : α → Bool) (xs : List α) :
    List.IsPrefix (checked ready xs) xs := by
  induction xs with
  | nil => simp [checked]
  | cons x xs ih =>
    rw [checked]
    split
    · obtain ⟨ys, h⟩ := ih
      exact ⟨ys, by simp [h]⟩
    · exact ⟨xs, rfl⟩

theorem checked_all {α : Type} (ready : α → Bool) (xs : List α) :
    (checked ready xs).all ready = xs.all ready := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hh : ready x <;> simp [checked, hh, ih]

private theorem Bound.prefix {m : Event → ℕ} {l r : List Event} {b : ℕ}
    (h : Bound m l b) (g : List.IsPrefix r l) : Bound m r b := by
  refine ⟨fun e he => h.valid e (g.subset he), ?_⟩
  obtain ⟨ys, rfl⟩ := g
  exact (Nat.le_add_right _ _).trans (by simpa only [total_append] using h.le)

def completed (sat : TimedSAT.Machine) : Event → Bool
  | .sat t n Q => (TimedSAT.limited sat t n Q).isSome
  | .cover .. => true

/-- First visit every region on the provisional branch. Then for each
region that reaches verification, recompute its query list and check
it up to and including the first timeout. -/
def observed {α : Type} (sat : TimedSAT.Machine) (row : α → List Event) (xs : List α) :=
  xs.flatMap row ++
    (checked (fun i => (row i).all (completed sat)) xs).flatMap
      (fun i => row i ++ checked (completed sat) (row i))

private theorem observed_bound {α : Type} {m : Event → ℕ} (row : α → List Event)
    (xs : List α) (b : α → ℕ) (hb : ∀ i ∈ xs, Bound m (row i) (b i)) :
    Bound m (observed sat row xs) (3*(xs.map b).sum) := by
  let ys := checked (fun i => (row i).all (completed sat)) xs
  have hp : List.IsPrefix ys xs := checked_prefix _ _
  have hsum : (ys.map b).sum ≤ (xs.map b).sum := by
    obtain ⟨zs, he⟩ := hp
    rw [← he, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have ha := Bound.flat xs row b hb
  have hc := Bound.flat ys (fun i => row i ++ checked (completed sat) (row i))
    (fun i => b i + b i) (fun i hi =>
      let h := hb i (hp.subset hi)
      h.append (h.prefix (checked_prefix _ _)))
  rw [List.sum_map_add] at hc
  exact (ha.append hc).widen (by omega)

section Fuel
variable (sat : TimedSAT.Machine) (t : ℕ) {W H : Type}
  [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H] (G : Instance W H)
  [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
  (hg : Network.Enumerates G) (k n : ℕ)

def row (J : Finset H) :=
  (RegionSearch.calls (Fuel.backend (TimedSAT.limited sat) t) G hg k n J).map
    (Event.sat t (RegionSearch.arity G n J))

def visited (rs : List (Finset H)) :=
  (RegionSearch.visit (Fuel.backend (TimedSAT.limited sat) t) G hg k n rs).2

def fuelEvents (rs : List (Finset H)) :=
  observed sat (row sat t G hg k n) (visited sat t G hg k n rs)

/-- The short-circuit checks used in the trace make exactly the
completion/timeout decision used by the executable. -/
theorem checked_ready (rs : List (Finset H)) :
    let ready := fun J => (checked (completed sat) (row sat t G hg k n J)).all (completed sat)
    (checked ready (visited sat t G hg k n rs)).all ready =
      (Fuel.run (TimedSAT.limited sat) t G hg k n rs).isSome := by
  dsimp only
  simp only [checked_all, row, visited, List.all_map, Function.comp_def, completed, Fuel.run]
  split <;> simp_all

private theorem fuel_bound (rs : List (Finset H))
    (hz : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) :
    Bound (Event.meter cover a sat) (fuelEvents sat t G hg k n rs)
      (2 * Fuel.work (TimedSAT.limited sat) t G hg k n rs) := by
  let dec := Fuel.backend (TimedSAT.limited sat) t
  let js := visited sat t G hg k n rs
  let cap := fun m (Q : SatSearch.Formula m) => t+1 + Fuel.inputCharge m Q.length
  let b := fun J => RegionSearch.localWork dec G hg k n J +
    ((RegionSearch.calls dec G hg k n J).map (cap _)).sum
  have hb (J) (hj : J ∈ js) : Bound (Event.meter cover a sat) (row sat t G hg k n J) (2*b J) := by
    have hv := (RegionSearch.calls_bound dec G hg k n J
      (hz _ ((RegionSearch.visited_prefix dec G hg k n rs).subset hj))).2.2
    constructor
    · intro q hq
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hq
      exact ⟨(hv Q hQ).1, (hv Q hQ).2.1⟩
    · unfold total row
      rw [List.map_map]
      have he := List.sum_le_sum (l := RegionSearch.calls dec G hg k n J)
        (fun Q _ => sat_meter (cover := cover) (a := a) (sat := sat) t _ Q)
      rw [List.sum_map_mul_left] at he
      exact he.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hh := observed_bound (sat := sat) (row sat t G hg k n) js (fun J => 2*b J) hb
  rw [List.sum_map_mul_left] at hh
  change Bound _ _ (2*(4*(1+(js.map b).sum)))
  exact hh.widen (by omega)
end Fuel

section Adaptive
variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
  [DecidableRel G.outside] (hg : Network.Enumerates G) (Z : Finset H) (k : ℕ)

def attempt (sat : TimedSAT.Machine) (c t i : ℕ) : List Event :=
  if Preflight.fastBase k (Fintype.card W + Fintype.card H) c i ≤ t then
    fuelEvents sat t G hg k (Rates.padded Solver.factor (k+1) i) (Solver.queries G hg Z k i)
  else []

private theorem attempt_bound (hm : Fintype.card W = k+1)
    (hz : Torso.CutCover (Network.original G) Z) (t i : ℕ) :
    Bound (Event.meter cover a sat) (attempt G hg Z k sat c t i)
      (AdaptiveCost.attemptWork (TimedSAT.limited sat) G hg Z k c t i) := by
  unfold attempt AdaptiveCost.attemptWork
  dsimp only
  split
  · have hb := fuel_bound (cover := cover) (a := a) sat t G hg k _ _
      (Solver.queries_spec G hg hm i Z hz).2.1
    refine hb.widen ((le_trans ?_ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _))
    unfold AdaptiveCost.searchWork
    dsimp only
    refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*(Fintype.card W + Fintype.card H)+1)).trans ?_
    exact Nat.le_mul_of_pos_right _ (by unfold Envelope.scalar BitWork.scan BitWork.word; positivity)
  · exact .nil

private theorem bound_range {m : Event → ℕ} (N : ℕ) (es : ℕ → List Event) (w : ℕ → ℕ)
    (hb : ∀ i < N, Bound m (es i) (w i)) :
    Bound m ((List.range N).flatMap es) (∑ i ∈ Finset.range N, w i) := by
  have eq (n : ℕ) : ((List.range n).map w).sum = ∑ i ∈ Finset.range n, w i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [← eq]
  exact Bound.flat _ _ _ (fun i hi => hb i (List.mem_range.mp hi))

/-- All indices at earlier fuels and the initial index segment in the
winning round. The guard is rechecked on each scheduled attempt. -/
def race {α : Type} (sat : TimedSAT.Machine) (c : ℕ) (r : Race.Hit α) :=
  (List.range r.fuel).flatMap fun u => (List.range (Nat.log 2 (k+1)+1)).flatMap fun i =>
    if u+1 = r.fuel ∧ r.index < i then [] else attempt G hg Z k sat c (u+1) i

private theorem race_bound {α : Type} (r : Race.Hit α)
    (hm : Fintype.card W = k+1) (hz : Torso.CutCover (Network.original G) Z) :
    Bound (Event.meter cover a sat) (race G hg Z k sat c r)
      (Race.work k (AdaptiveCost.attemptWork (TimedSAT.limited sat) G hg Z k c) r) := by
  unfold race Race.work
  apply bound_range
  intro u _
  apply bound_range
  intro i _
  split
  · exact .nil
  · exact (attempt_bound G hg Z k hm hz (u+1) i).widen (Nat.le_add_left _ _)

def coverEvent : Event :=
  .cover _ (Preprocess.adjacency G hg) (Preprocess.S G hg) (Preprocess.T G hg)

omit [DecidableRel G.inside] in
private theorem cover_bound (w : ℕ) :
    Bound (Event.meter cover a sat) [coverEvent G hg]
      (Preprocess.work (TimedCover.procedure cover a) (TimedCover.cost cover a) G hg w) := by
  constructor
  · intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨Preprocess.loopless G hg, Preprocess.disjoint G hg⟩
  · simp only [total, List.map_singleton, List.sum_singleton, Event.meter, Event.steps,
      Event.checks, Event.encoding, coverEvent, Preprocess.work, TimedCover.cost]
    have hc := Nat.le_mul_of_pos_left (Preprocess.codecCharge (Weights.dim W H))
      (show 0 < w+1 by omega)
    omega

end Adaptive

def fee (h : External cover sat c a f) : IterativeCost.Fee :=
  AdaptiveCost.fee (TimedCover.procedure cover a) h.coverOK (TimedCover.cost cover a)
    (TimedSAT.limited sat) h.ready

abbrev oracle (h : External cover sat c a f) :=
  Adaptive.compress (Preprocess.wrap (TimedCover.procedure cover a))
    (Preprocess.covers h.coverOK) (TimedSAT.limited sat) h.ready (Envelope.scale c)

theorem oracle_correct : Iterative.Correct (oracle h) :=
  Adaptive.compress_correct _ _ _ _ _

/-- The single cover observation precedes all retries on the same prefix. -/
def compression {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside] (k : ℕ) : List Event :=
  if hg : Network.Enumerates G then
    if hm : Fintype.card W = k+1 then
      let Z := Preprocess.wrap (TimedCover.procedure cover a) W H G hg
      let r := Adaptive.run (TimedSAT.limited sat) G hg Z k (Envelope.scale c) h.ready hm
        (Preprocess.covers h.coverOK W H G hg)
      [coverEvent G hg] ++ race G hg Z k sat (Envelope.scale c) r
    else []
  else []

private theorem compression_bound {W H : Type} [DecidableEq W] [DecidableEq H]
    [Fintype W] [Fintype H] (G : Instance W H) [DecidableRel G.inside]
    [DecidableRel G.cross] [DecidableRel G.outside] (k : ℕ) :
    Bound (Event.meter cover a sat) (compression h G k) (fee h W H G k) := by
  unfold compression fee AdaptiveCost.fee
  dsimp only
  split
  · rename_i hg
    split
    · rename_i hm
      have hz := Preprocess.covers h.coverOK W H G hg
      have hp := cover_bound (cover := cover) (sat := sat) (a := a) G hg
        (Envelope.scalar (Fintype.card W + Fintype.card H + 4))
      have hr := race_bound (cover := cover) (sat := sat) (a := a) (c := Envelope.scale c)
        G hg _ k (Adaptive.run (TimedSAT.limited sat) G hg _ k (Envelope.scale c) h.ready hm hz) hm hz
      exact (hp.append hr).widen (Nat.le_add_left _ _)
    · exact .nil
  · exact .nil

section Prefixes
variable {V : Type} [LinearOrder V] (G : SimpleGraph V) [dec : DecidableRel G.Adj] (k : ℕ)

omit dec in
private theorem color_ok (S : Finset V) (x : Iterative.Solution V)
    (hx : Iterative.Valid G S k x) (v : V) :
    ∀ u w, G.Adj u w → u ∈ insert v S \ insert v x.1 → w ∈ insert v S \ insert v x.1 →
      x.2 u ≠ x.2 w := by
  intro u w e hu hw
  exact (hx.enlarge v).2.2 u w e (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hw).1
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hw).2

def advance (S : Finset V) (x : Iterative.Solution V) (hx : Iterative.Valid G S k x) (v : V) :=
  if (insert v x.1).card ≤ k then [] else
    let F := Iterative.split G (insert v S) (insert v x.1) x.2 (color_ok G k S x hx v)
    letI : DecidableRel F.inside := fun u w => dec u w
    letI : DecidableRel F.cross := fun u w => dec u w
    letI : DecidableRel F.outside := fun u w => dec u w
    compression h F k

private theorem advance_bound (I : ℕ) (S : Finset V) (x : Iterative.Solution V)
    (hx : Iterative.Valid G S k x) (v : V) :
    Bound (Event.meter cover a sat) (advance h G k S x hx v)
      (IterativeCost.advanceWork (fee h) G k I S x hx v) := by
  unfold advance IterativeCost.advanceWork
  dsimp only
  split
  · exact .nil
  · let F := Iterative.split G (insert v S) (insert v x.1) x.2 (color_ok G k S x hx v)
    let : DecidableRel F.inside := fun u w => dec u w
    let : DecidableRel F.cross := fun u w => dec u w
    let : DecidableRel F.outside := fun u w => dec u w
    exact (compression_bound h F k).widen (Nat.le_add_left _ _)

def after (vs : List V) (r : Iterative.Result G vs.toFinset k vs.length) (v : V) :=
  match eq : r.found with
  | none => []
  | some x => advance h G k vs.toFinset x (r.sound x eq) v

def prefixes : List V → List Event
  | [] => []
  | v :: vs => prefixes vs ++ after h G k vs (Iterative.prefixes (oracle h) (oracle_correct h) G k vs) v

private theorem prefixes_bound (I : ℕ) (vs : List V) :
    Bound (Event.meter cover a sat) (prefixes h G k vs)
      (IterativeCost.prefixWork (fee h) (oracle h) (oracle_correct h) G k I vs) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    rw [prefixes, IterativeCost.prefixWork]
    apply ih.append
    unfold after IterativeCost.afterWork
    split
    · exact .nil
    · rename_i x he
      split
      · rename_i hn
        cases he.symm.trans hn
      · rename_i y hy
        have : x = y := Option.some.inj (he.symm.trans hy)
        subst y
        exact advance_bound h G k I _ _ _ _

end Prefixes

variable {n : ℕ} (x : GraphInput n) (k : ℕ)

def events : List Event :=
  if Fintype.card (Fin n) ≤ k then []
  else prefixes h x.graph k ((Finset.univ : Finset (Fin n)).sort (· ≤ ·))

private theorem events_bound :
    Bound (Event.meter cover a sat) (events h x k) (OCT.work h x k) := by
  unfold events OCT.work AdaptiveCost.solveWork IterativeCost.solveWork
  split
  · exact .nil
  · exact (prefixes_bound h x.graph k (inputSize n k) _).widen (Nat.le_add_left _ _)

theorem events_valid : ∀ e ∈ events h x k, e.Valid :=
  (events_bound h x k).valid

def steps := total (Event.steps cover a sat) (events h x k)

def checks := total (Event.checks cover a sat) (events h x k)

def encoding := total Event.encoding (events h x k)

/-- Even a call that halts in its initial state incurs one observation. -/
theorem checks_eq : checks h x k = steps h x k + (events h x k).length := by
  have hc (e : Event) : e.checks cover a sat = e.steps cover a sat + 1 := by
    cases e with
    | sat t m Q => exact (Clock.simulate_bound sat.toMotor t (sat.init m Q)).2
    | cover m E S T => exact (Clock.simulate_bound cover.toMotor _ (cover.init m E S T)).2
  unfold checks steps total
  generalize events h x k = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, hc, ih]
    omega

/-- External transitions, observations and codecs fit inside the OCT work
charge. The counts refer to the same clocks and branch choices as solve. -/
theorem work_le : steps h x k + checks h x k + encoding h x k ≤ OCT.work h x k := by
  have hb := (events_bound h x k).le
  unfold total Event.meter at hb
  rwa [List.sum_map_add, List.sum_map_add] at hb

def Event.inputBits : Event → ℕ
  | .sat _ n Q => (OracleMachine.satInput n Q).length
  | .cover n E S T => (OracleMachine.coverInput n E S T).length

def Event.outputAllowance : Event → ℕ
  | .sat .. => 0
  | .cover n .. => 16*(n+1)^2

def inputBits := total Event.inputBits (events h x k)
def outputAllowance := total Event.outputAllowance (events h x k)

/-- Actual serialized input lengths for the two finite machine wrappers,
counting every replay. Cover outputs also receive a decoding allowance. -/
theorem encoding_le : 8*inputBits h x k + outputAllowance h x k ≤ encoding h x k := by
  unfold inputBits outputAllowance encoding total
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  apply List.sum_le_sum
  intro e he
  have hv := events_valid h x k e he
  cases e with
  | sat t m Q => exact OracleMachine.satCharge_le Q hv.1
  | cover m E S T => exact OracleMachine.coverCharge_le E S T

theorem actual_le :
    steps h x k + checks h x k + 8*inputBits h x k + outputAllowance h x k ≤ OCT.work h x k := by
  have hw := work_le h x k
  have he := encoding_le h x k
  omega

end OCT.OracleCalls

