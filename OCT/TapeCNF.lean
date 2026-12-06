import OCT.TapeBad
import OCT.TapeCount

/-! The exact stream obtained by applying the solver's numbering to
the clauses of the original compression graph, before padding. -/

namespace OCT.Stack
open Counter (CNF)

private theorem enumeration {U : Type} [DecidableEq U] [Fintype U]
    (l : List U) (nd : l.Nodup) (all : l.toFinset = Finset.univ) :
    List.ofFn (Weights.onList l nd all) = l := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, ← Finset.card_univ, ← all, List.toFinset_card_of_nodup nd]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem map_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
    (l.filter p).map f = l.flatMap (fun a => if p a then [f a] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]

private theorem rename_append {α β : Type} (f : α → β) (P Q : CNF α) :
    Counter.rename f (P ++ Q) = Counter.rename f P ++ Counter.rename f Q := List.map_append ..

private def one (n : Nat) : CNF Nat :=
  [[(n,true),(n+1,true),(n+2,true)],[(n,false),(n+1,false)],
    [(n,false),(n+2,false)],[(n+1,false),(n+2,false)]]

private theorem flat_pair {α β σ : Type} (xs : List α) (ys : List β) (f : α × β → List σ) :
    (xs ×ˢ ys).flatMap f = xs.flatMap (fun a => ys.flatMap (fun b => f (a,b))) := by
  change (xs.flatMap (fun a => ys.map (fun b => (a,b)))).flatMap f = _
  simp only [List.flatMap_assoc,List.flatMap_map]

section Graph

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.outside]
  [DecidableRel G.cross] (hg : Network.Enumerates G)

private def lbl (v : CNF.Var W) := 3*((Parts.boundaryEnum G hg).symm v.1).val + Parts.stateId v.2

private def pairClause (u : W) (a : Bool) (w : W) (b : Bool) : CNF Nat :=
  if CNF.bad G ((u,a),(w,b)) then
    [[(lbl G hg (u, some a),false),(lbl G hg (w, some b),false)]] else []

private def row (u : W) (a : Bool) := G.w.flatMap fun w =>
  pairClause G hg u a w false ++ pairClause G hg u a w true

private theorem core : Counter.rename (lbl G hg) (CNF.formula G) =
    G.w.flatMap (fun u => one (lbl G hg (u,none))) ++
      G.w.flatMap (fun u => row G hg u false ++ row G hg u true) := by
  rw [CNF.formula,rename_append]
  congr 1
  · unfold Counter.rename
    rw [List.map_flatMap]
    rfl
  · unfold Counter.rename
    rw [List.map_map,map_filter]
    unfold CNF.pairs
    simp only [flat_pair,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

private theorem numbered (all : ∀ v, v ∈ CNF.labels G) (k extra : Nat) :
    Counter.rename Fin.val (Counter.rename (SatSearch.index (CNF.labels G) all extra)
      (CNF.budgeted G k)) =
    Counter.rename (lbl G hg) (CNF.formula G) ++
      Counter.rename (Counter.names (fun u => lbl G hg (u,none)) (3*G.w.length))
        (Counter.formula G.w k) := by
  rw [Counter.rename_comp,CNF.budgeted,rename_append,Counter.rename_comp,Counter.rename_comp]
  have left (u : W) (b : Option Bool) :
      (SatSearch.index (CNF.labels G) all extra (.inl (u,b))).val = lbl G hg (u,b) := by
    obtain ⟨i,rfl⟩ := (Parts.boundaryEnum G hg).surjective u
    simp only [lbl, Equiv.symm_apply_apply]
    exact Parts.index_inl G hg all extra _ _
  congr 2
  · funext v; exact left v.1 v.2
  · funext v
    cases v with
    | inl u => exact left u none
    | inr i => exact Parts.index_inr G all extra i

end Graph

variable {X : Type} {src : X → Bits}
  {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : ∀ x, Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Network.Enumerates (G x))

private theorem polyOne {i : X → Nat} (h : Poly src (fun x => unary (i x))) :
    Poly src (fun x => cnfCode (one (i x))) :=
  ((Poly.threeClause true true true h h.succ h.succ.succ).cnfAppend
   (Poly.twoClause false false h h.succ)).cnfAppend
   ((Poly.twoClause false false h h.succ.succ).cnfAppend
    (Poly.twoClause false false h.succ h.succ.succ))

private theorem flatList {A : X → Type} {n : X → Nat}
    (f : (x : X) → A x → CNF Nat) (l : (x : X) → List (A x))
    (enum : (x : X) → Fin (n x) → A x) (eq : ∀ x, List.ofFn (enum x) = l x)
    (count : Poly src (fun x => unary (n x)))
    (cell : Poly (indexed src) (fun z : Index n => cnfCode (f z.1 (enum z.1 z.2)))) :
    Poly src (fun x => cnfCode ((l x).flatMap (f x))) := by
  have h := count.cnfFlatten (f := fun x i => f x (enum x i)) cell
  refine h.congr (fun _ => rfl) ?_
  intro x
  rw [List.ofFn_comp' (enum x) (f x),eq]
  rfl

private theorem polyPairs (h : Poly src (fun x => Parts.fullCode (G x) (hg x))) :
    Poly src (fun x => cnfCode ((G x).w.flatMap
      (fun u => row (G x) (hg x) u false ++ row (G x) (hg x) u true))) := by
  let n x := Fintype.card (W x)
  let e x := Parts.boundaryEnum (G x) (hg x)
  have eq (x : X) : List.ofFn (e x) = (G x).w := enumeration _ _ _
  let I := Index n
  let J := Index₂ n n
  let input : J → Bits := indexed (indexed src)
  have hi : Poly input (fun z => unary z.1.2.val) := Poly.index.underIndex
  have hj : Poly input (fun z => unary z.2.val) := Poly.index
  have both (a b : Bool) : Poly input (fun z => cnfCode
      (pairClause (G z.1.1) (hg z.1.1) (e z.1.1 z.1.2) a (e z.1.1 z.2) b)) := by
    have p := Poly.badPair (fun z : J => G z.1.1) (fun z => hg z.1.1) a b
      (fun z => z.1.2) (fun z => z.2) h.underIndex.underIndex hi hj
    let c (t : Nat) := Poly.constant input (unary t)
    have cl := Poly.twoClause false false
      (((c 3).mul hi).add (c (Parts.stateId (some a))))
      (((c 3).mul hj).add (c (Parts.stateId (some b))))
    refine (p.ite cl (Poly.constant _ (cnfCode []))).congr (fun _ => rfl) ?_
    intro z
    simp only [pairClause,lbl,e,Equiv.symm_apply_apply,apply_ite cnfCode]
  have size : Poly src (fun x => unary (n x)) := h.right.left
  have rows (a : Bool) : Poly (indexed src)
      (fun z : I => cnfCode (row (G z.1) (hg z.1) (e z.1 z.2) a)) := by
    apply flatList (fun z : I => fun w =>
      pairClause (G z.1) (hg z.1) (e z.1 z.2) a w false ++
        pairClause (G z.1) (hg z.1) (e z.1 z.2) a w true)
      (fun z => (G z.1).w) (fun z => e z.1) (fun z => eq z.1) size.underIndex
    exact (both a false).cnfAppend (both a true)
  exact flatList (fun x u => row (G x) (hg x) u false ++ row (G x) (hg x) u true)
    (fun x => (G x).w) (fun x => e x) eq size ((rows false).cnfAppend (rows true))

/-- The body does not depend on the number of padding variables.
All names are precisely the solver's first-occurrence indices. -/
theorem Poly.budgeted (all : ∀ x v, v ∈ CNF.labels (G x)) (extra : X → Nat) {k : X → Nat}
    (h : Poly src (fun x => Parts.fullCode (G x) (hg x))) (hk : Poly src (fun x => unary (k x))) :
    Poly src (fun x =>
      let F := Counter.rename (SatSearch.index (CNF.labels (G x)) (all x) (extra x))
        (CNF.budgeted (G x) (k x))
      pack (unary F.length) (F.flatMap (OracleMachine.seq OracleMachine.literal))) := by
  let n x := Fintype.card (W x)
  let e x := Parts.boundaryEnum (G x) (hg x)
  let name x u := lbl (G x) (hg x) (u,none)
  have eq (x : X) : List.ofFn (e x) = (G x).w := enumeration _ _ _
  have count : Poly src (fun x => unary (n x)) := h.right.left
  have size : Poly src (fun x => unary (G x).w.length) := by
    simpa only [← eq, List.length_ofFn] using count
  have slot : Poly (indexed src) (fun z : Index n => unary (name z.1 (e z.1 z.2))) := by
    simp only [name, lbl, e, Equiv.symm_apply_apply, Parts.stateId, Nat.add_zero]
    exact (Poly.constant _ (unary 3)).mul Poly.index
  have vertex := flatList (fun x u => one (name x u))
    (fun x => (G x).w) (fun x => e x) eq count (polyOne slot)
  have inputs : Poly src (fun x => wires ((G x).w.map (name x))) := by
    have p := count.wireList (f := fun x i => name x (e x i)) slot
    refine p.congr (fun _ => rfl) ?_
    intro x
    rw [List.ofFn_comp' (e x) (name x),eq]
  have budget := inputs.counterFormula size hk ((Poly.constant _ (unary 3)).mul size)
  refine ((vertex.cnfAppend (polyPairs G hg h)).cnfAppend budget).congr (fun _ => rfl) ?_
  intro x
  dsimp only
  rw [← cnfCode_index, numbered (G x) (hg x), core]

end OCT.Stack
