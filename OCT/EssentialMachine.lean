import OCT.EssentialBypass
import OCT.EssentialCode
import OCT.TapeBranch
import OCT.TapeCompiler

/-! Compile the bypass loop, given a uniform polynomial-time shortlist. -/
namespace OCT.Essential

open Stack Closure

variable {X : Type} {src : X → Bits} {n : X → ℕ} {v : (x : X) → Fin (n x)}
    {E : (x : X) → Table (n x)} {L : (x : X) → Finset (Fin (n x))}

private theorem bypass_poly (size : Poly src (fun x => unary (n x)))
    (edges : Poly src (fun x => matrix (read (E x))))
    (pivot : Poly src (fun x => unary (v x).val)) :
    Poly src (fun x => matrix (read (bypass (E x) (v x)))) := by
  apply size.matrix size
  let n' := fun z : Index n => n z.1
  have row := (Poly.index (src := src) (n := n)).underIndex (n := n')
  have col := Poly.index (src := indexed src) (n := n')
  have dim := size.underIndex (n := n) |>.underIndex (n := n')
  have k := pivot.underIndex (n := n) |>.underIndex (n := n')
  have e := edges.underIndex (n := n) |>.underIndex (n := n')
  have live := (row.beq k).not.and (col.beq k).not
  have arc := (e.getCell dim row col).or ((e.getCell dim row k).and (e.getCell dim k col))
  refine (live.and arc).congr (fun _ => rfl) (fun z => ?_)
  apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff, and_assoc]

private theorem erase_poly (live : Poly src (fun x => mask (L x)))
    (pivot : Poly src (fun x => unary (v x).val)) :
    Poly src (fun x => mask ((L x).erase (v x))) := by
  simpa only [Finset.insert_empty, Finset.sdiff_singleton_eq_erase] using
    live.maskDiff (live.maskWidth.maskEmpty.maskInsert pivot)

private def code (d : Input) (s : State d.n) := pack (Input.code {d with E := s.1}) (mask s.2)

private theorem get_first {m : ℕ} (l : List (Fin m)) (h : l ≠ []) :
    (l.map (fun i => unary i.val)).getD 0 [] = unary (l.head h).val := by
  cases l with
  | nil => contradiction
  | cons => rfl

private theorem step_poly {f : Shortlist} (hf : f.Poly) {d : X → Input}
    {s : (x : X) → State (d x).n} (h : Poly src (fun x => code (d x) (s x))) :
    Poly src (fun x => code (d x) (step f (d x).S (d x).T (s x))) := by
  let c := fun x => (candidates f (d x).S (d x).T (s x)).sort (· ≤ ·)
  have short := h.left.trans (hf.reindex (fun x => {d x with E := (s x).1}))
  have choices : Poly src (fun x => words ((c x).map (fun i => unary i.val))) :=
    (((h.right.maskDiff h.left.right.left).maskDiff h.left.right.right).maskDiff short).maskList
  have test : Poly src (fun x => [decide (c x = [])]) := by
    refine (choices.lenWords.beq (Poly.constant src (unary 0))).congr (fun _ => rfl) (fun x => ?_)
    apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
    simp
  apply Poly.branch test
  · apply (h.reindex Subtype.val).congr (fun _ => rfl)
    intro x
    unfold step
    rw [show (candidates ..).sort (· ≤ ·) = [] from x.property]
    rfl
  · let p := fun z : {x // c x ≠ []} => (c z.val).head z.property
    have k : Poly (fun z : {x // c x ≠ []} => src z.val) (fun z => unary (p z).val) := by
      have first := choices.getWord (Poly.constant src (unary 0))
      exact (first.reindex Subtype.val).congr (fun _ => rfl) (fun z => get_first _ z.property)
    have m := h.reindex (fun z : {x // c x ≠ []} => z.val)
    have e := bypass_poly m.right.maskWidth m.left.left k
    have update := (e.pair m.left.right).pair (erase_poly m.right k)
    refine update.congr (fun _ => rfl) (fun z => ?_)
    unfold step
    rw [show ((candidates ..).sort (· ≤ ·)).head? = some (p z) from
      List.head?_eq_some_head z.property]
    rfl

theorem cover_poly {f : Shortlist} (h : f.Poly) :
    Poly Input.external (fun d => mask (cover f d.E d.S d.T)) := by
  let s := fun (d : Input) (i : ℕ) => (step f d.S d.T)^[i] (d.E, Finset.univ)
  let F := fun d i => code d (s d i)
  have hn := Input.decode.right.left.maskWidth
  have init : Poly Input.external (fun d => F d 0) := Input.decode.pair hn.maskUniv
  obtain ⟨a,bound⟩ := init.size
  have it : Poly Input.external (fun d => F d d.n) := by
    apply Poly.iterate (F := F) (d := a) (hn.pair init)
    · have hs := Poly.refl (fun z : LoopIndex Input.n => F z.val.1 z.val.2)
      refine (step_poly h hs).congr (fun _ => rfl) (fun z => ?_)
      simp only [F, s, Function.iterate_succ_apply']
    · intro d i _
      have len : (F d i).length = (F d 0).length := by
        simp only [F, code, Input.code, pack_length, length_matrix, length_mask]
      rw [len]
      exact (Nat.le_add_right _ 2).trans (bound d)
  exact it.right

/-- A single program and exponent work for every input. -/
theorem coverBound {f : Shortlist} (hf : f.Correct) (hp : f.Poly) :
    ∃ P a, OracleMachine.CoverBound P 3 a := by
  obtain ⟨P,e,run⟩ := (cover_poly hp).machine
  refine ⟨P,4*e,fun n E S T => ?_⟩
  obtain ⟨k,lim,first,out⟩ := run ⟨n,E,S,T⟩
  refine ⟨k,true,cover f E S T,fun _ _ => ⟨first,out,?_,cover_correct hf E S T⟩⟩
  rw [pow_mul]
  exact lim.trans (Nat.pow_le_pow_left (OracleMachine.coverInput_length E S T) _)

end OCT.Essential
