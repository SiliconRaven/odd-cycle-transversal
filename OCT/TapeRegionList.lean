import OCT.TapeSolveRegion
import OCT.Reduction
import OCT.TapeRecords
import OCT.TapeBranch

/-! Search the generated region list, distinguishing a timeout from a
negative answer. Only a negative answer advances to another SAT call. -/
namespace OCT.Stack
namespace Region

variable {A B : Type}

private def more : Option (Option A) → Bool
  | some none => true
  | _ => false

private def first (f : B → Option (Option A)) : List B → Option (Option A)
  | [] => some none
  | j :: js => if more (f j) then first f js else f j

private theorem first_snoc (f : B → Option (Option A)) (js : List B) (j : B) :
    first f (js ++ [j]) = if more (first f js) then f j else first f js := by
  induction js with
  | nil => rcases h : f j with _ | (_ | a) <;> simp [first, more, h]
  | cons k ks ih => cases e : more (f k) <;> simp [first, e, ih]

private theorem first_spec (f : B → Option (Option A)) (js : List B) :
    (first f js = some none → ∀ j ∈ js, f j = some none) ∧
    (∀ a, first f js = some (some a) → ∃ j ∈ js, f j = some (some a)) ∧
    ((∀ j ∈ js, (f j).isSome = true) → (first f js).isSome = true) := by
  induction js with
  | nil => simp [first]
  | cons j js ih =>
    rcases h : f j with _ | (_ | a)
    · simp [first, more, h]
    · simpa [first, more, h] using ih
    · simp [first, more, h]

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) (hg : Network.Enumerates G)

private theorem size_reply (s : Option (Option (CNF.Solution W H))) :
    (Parts.resultCode G hg s).length ≤ 4*(Fintype.card W + Fintype.card H)+4 := by
  rcases s with _ | (_ | a) <;> simp only [Parts.resultCode, Parts.assignmentCode,
    List.length_nil, List.length_cons, pack_length, List.length_ofFn] <;> omega

variable [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]

/-- Pad to n variables to use the same SAT bound on every region. -/
def listSolve (P : OracleMachine.Program) (t : ℕ) (G : Instance W H)
    [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]
    (hg : Network.Enumerates G) (k n : ℕ) (rs : List (Finset H)) : Option (Option (CNF.Solution W H)) :=
  first (fun J => solve P t G hg J k (RegionSearch.padding G n J)) rs

variable {G hg} {P : OracleMachine.Program} {dec : SatSearch.SAT} {ticks : RegionSearch.Cost}
  {t k n b : ℕ} {rs : List (Finset H)}

theorem listSolve_sound (runs : TimedSAT.Runs (OracleMachine.sat P) dec ticks)
    (ok : SatSearch.Spec dec) (valid : Reduction.Valid G k b rs.toFinset) :
    let s := listSolve P t G hg k n rs
    (s = some none → ¬solves G k) ∧ ∀ a, s = some (some a) → CNF.Valid G k a := by
  have h := first_spec (fun J => solve P t G hg J k (RegionSearch.padding G n J)) rs
  constructor
  · intro no sol
    obtain ⟨J, hJ, good⟩ := valid.correct.mp sol
    exact (solve_sound runs ok).1 (h.1 no J (List.mem_toFinset.mp hJ)) good
  · intro a yes
    obtain ⟨J, _, good⟩ := h.2.1 a yes
    exact ((solve_sound runs ok).2 a good).1

theorem listSolve_ready {f : ℕ → ℝ} {e : ℕ} (runs : TimedSAT.Runs (OracleMachine.sat P) dec ticks)
    (ok : Premises.Solver dec ticks f e)
    (fit : ∀ J ∈ rs, 23 * (Fintype.card W + J.card) ≤ n)
    (cap : (n+2)^(9*e) * ⌈Real.exp (f n)⌉₊ ≤ t) :
    (listSolve P t G hg k n rs).isSome = true := by
  apply (first_spec _ rs).2.2
  intro J hJ
  have size : arity G J (RegionSearch.padding G n J) = n := by
    simp only [arity, RegionSearch.padding, SatSearch.labels_length G hg J]
    have := fit J hJ
    omega
  apply solve_ready runs ok
  rwa [size]

end Region

open Region Parts

variable {X : Type} {src : X → Bits} {k t n : X → ℕ}
  {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Network.Enumerates (G x))
  (rs : (x : X) → List (Finset (H x)))

private theorem scan_regions
    (f : (x : X) → Finset (H x) → Option (Option (CNF.Solution (W x) (H x))))
    (hG : Poly src (fun x => fullCode (G x) (hg x)))
    (count : Poly src (fun x => unary (rs x).length))
    (query : Poly (indexed src) (fun z : Index (fun x => (rs x).length) =>
      resultCode (G z.1) (hg z.1) (f z.1 ((rs z.1).get z.2)))) :
    Poly src (fun x => resultCode (G x) (hg x) (first (f x) (rs x))) := by
  let len := fun x => (rs x).length
  let seen := fun x i => first (f x) ((rs x).take i)
  let F := fun x i => resultCode (G x) (hg x) (seen x i)
  have init : Poly src (fun x => F x 0) := Poly.constant src [false]
  let ix (z : LoopIndex len) : Index len := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input := fun z : LoopIndex len => pack (indexed src (ix z)) (F z.val.1 z.val.2)
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    let advance := fun z : LoopIndex len => more (seen z.val.1 z.val.2) = true
    have test : Poly input (fun z => [decide (advance z)]) := by
      apply (Poly.classify (fun o => o == some false) h.right).congr (fun _ => rfl)
      intro z
      unfold F advance
      rcases seen z.val.1 z.val.2 with _ | (_ | a) <;> rfl
    have eq (z : LoopIndex len) : seen z.val.1 (z.val.2+1) =
        if advance z then f z.val.1 ((rs z.val.1).get (ix z).2)
        else seen z.val.1 z.val.2 := by
      unfold advance seen
      rw [List.take_succ_eq_append_getElem z.property, first_snoc]
      rfl
    apply test.branch
    · apply ((h.left.trans (query.reindex ix)).reindex Subtype.val).congr (fun _ => rfl)
      intro z
      simp only [F, eq, ite_eq_left z.property]
      rfl
    · apply (h.right.reindex Subtype.val).congr (fun _ => rfl)
      intro z
      simp only [F, eq, ite_eq_right z.property]
  have data := given G hg hG
  have four := Poly.constant src (unary 4)
  obtain ⟨d, hd⟩ := ((four.mul (data.m.add data.n)).add four).size
  have size (x : X) (i : ℕ) (_ : i < len x) : (F x i).length ≤ ((src x).length+2)^d := by
    have lim := hd x
    simp only [unary, List.length_replicate] at lim
    exact (size_reply (G x) (hg x) _).trans ((Nat.le_add_right _ 2).trans lim)
  simpa only [F, seen, List.take_length] using count.ascend init step size

theorem Poly.listSolve (P : OracleMachine.Program)
    (ht : Poly src (fun x => unary (t x))) (hG : Poly src (fun x => fullCode (G x) (hg x)))
    (hrs : Poly src (fun x => words ((rs x).map (mask (G x) (hg x)))))
    (hk : Poly src (fun x => unary (k x))) (hn : Poly src (fun x => unary (n x))) :
    Poly src (fun x => resultCode (G x) (hg x)
      (Region.listSolve P (t x) (G x) (hg x) (k x) (n x) (rs x))) := by
  let len := fun x => (rs x).length
  have count : Poly src (fun x => unary (len x)) := by
    simpa only [List.length_map] using hrs.lenWords
  apply scan_regions G hg rs _ hG count
  let G' := fun z : Index len => G z.1
  let hg' := fun z : Index len => hg z.1
  let J := fun z : Index len => (rs z.1).get z.2
  have hj : Poly (indexed src) (fun z => mask (G' z) (hg' z) (J z)) :=
    hrs.underIndex.getRecord Poly.index
  have labels := Poly.regionLabels G' hg' J hG.underIndex hj
  exact Poly.solveRegion G' hg' J P ht.underIndex hG.underIndex hj hk.underIndex
    (hn.underIndex.sub labels)

end OCT.Stack
