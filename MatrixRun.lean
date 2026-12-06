import OCT.DenseTransfer
import OCT.Tabulate
import OCT.Layers
import OCT.Regions
import OCT.Solver
import RunSAT

/-! A small compression step with explicit labels. The full network is its
own torso. Enumeration of matchable minors is only feasible on tiny inputs. -/

namespace OCT.MatrixRun
section
open OCT.Dense Minors Bareiss
variable {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ]

/-- Keeping room for n pivots suffices if we request only n pivots,
irrespective of the row count. -/
private theorem cap_eq {a : ι → ρ → Polynomial ℤ} {s : List (ι × ρ)} {d b n : ℕ}
    (hr : Rectangle s) (ha : ∀ e ∈ s, Small (a e.1 e.2) d b)
    (m : Nat) {xs l den T c}
    (st : Reached atZero s (fun i r => toRatFunc (a i r)) xs l c)
    (h : Represents a xs l den T) (fuel : xs.length + m ≤ n) :
    pivots (n*d) m l den T = Selection.pivots atZero m l c := by
  induction m generalizing xs l den T c with
  | zero => rfl
  | succ m ih =>
    have deg (e : ι × ρ) (he : e ∈ l) :=
      minor_small a hr ha (xs ++ [e])
        (List.append_subset.mpr ⟨st.subsets.1, by simpa using st.subsets.2 he⟩)
        (show (xs ++ [e]).length ≤ n by simp; omega)
    have ho : l.argmax (fun e => weight (n*d) (T e)) = l.argmax (fun e => atZero (c e.1 e.2)) := by
      rw [← st.argmax_eq hr]
      apply argmax_congr
      intro x hx y hy
      rw [← map_minor, ← map_minor]
      exact weight_lt toRatFunc_injective atZero_compare_lt (h.2 x hx) (h.2 y hy)
        (deg x hx).1 (deg y hy).1
    rw [pivots, Selection.pivots, ho]
    cases hp : l.argmax (fun e => atZero (c e.1 e.2)) with
    | none => rfl
    | some p =>
      have hp' : p ∈ l := List.argmax_mem (by rw [hp]; simp)
      have hz : first (T p) (n*d+1) = n*d+1 ↔ atZero (c p.1 p.2) = 0 := by
        rw [zero_iff (h.2 p hp') (deg p hp').1, ← st.zero_iff hr hp', ← map_minor,
          atZero.zero_iff, map_eq_zero_iff toRatFunc toRatFunc_injective]
      simp only [hz]
      split
      · rfl
      next hn =>
        cases m with
        | zero => rfl
        | succ m =>
          congr 1
          refine ih (st.step hp hn) ⟨h.2 p hp', fun e he => ?_⟩ (by simp; omega)
          have he' := (List.mem_filter.mp he).1
          obtain ⟨rect, hne, _⟩ := st.invariant hr
          rw [← map_minor] at hne
          have h₁ := rect e he' p hp'
          have h₂ := rect p hp' e he'
          have lhs := (deg p hp').mul (deg e he')
          have rhs := (deg _ h₁).mul (deg _ h₂)
          have rep := ((h.2 p hp').mul (h.2 e he') lhs.1).sub
            ((h.2 _ h₁).mul (h.2 _ h₂) rhs.1) (lhs.sub rhs).1
          rw [← st.bareiss toRatFunc toRatFunc_injective a hr hp hn he] at rep
          have hD := minor_small a hr ha xs st.subsets.1 (show xs.length ≤ n by omega)
          have hQ := minor_small a hr ha (xs ++ [p,e])
            (List.append_subset.mpr ⟨st.subsets.1, by simp [st.subsets.2 hp', st.subsets.2 he']⟩)
            (show (xs ++ [p,e]).length ≤ n by simp; omega)
          rw [read_table _ _ _ _ _ he]
          simpa [update, List.append_assoc] using
            rep.exactDiv h.1 (fun z => hne (by rw [z, map_zero])) hQ.1 hD.1

/-- Exhausting either the columns or the rows terminates the scan. -/
private theorem swapFuel (s : Finset ι) (t : Finset ρ) (l : List (ι × ρ))
    (c : ι → ρ → RatFunc ℚ) (h : ∀ e ∈ l, e.1 ∈ s ∧ e.2 ∈ t) :
    Selection.pivots atZero s.card l c = Selection.pivots atZero t.card l c := by
  induction s using Finset.strongInduction generalizing l t c with
  | H s ih =>
    cases l with
    | nil =>
      cases s.card <;> cases t.card <;> simp [Selection.pivots]
    | cons x xs =>
      have hx := h x (by simp)
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨_, hx.1⟩)
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨_, hx.2⟩)
      rw [ha, hb, Selection.pivots, Selection.pivots]
      cases hp : (x :: xs).argmax (fun e => atZero (c e.1 e.2)) with
      | none => rfl
      | some p =>
        dsimp only
        split
        · rfl
        · have hp' := h p (List.argmax_mem (by rw [hp]; simp))
          have hm (e : ι × ρ) (he : e ∈ Selection.remaining (x::xs) p) :
              e.1 ∈ s.erase p.1 ∧ e.2 ∈ t.erase p.2 := by
            simp only [Selection.remaining, List.mem_filter, decide_eq_true_eq] at he
            simp [he.2.1, he.2.2, (h e he.1).1, (h e he.1).2]
          congr 1
          simpa [Finset.card_erase_of_mem hp'.1, Finset.card_erase_of_mem hp'.2, ha, hb] using
            ih _ (Finset.erase_ssubset hp'.1) _ _ (Selection.readTable (Selection.nextTable (x::xs) c p)) hm
private def degree (p : List ℤ) :=
  (Finset.range p.length).sup fun i => if Dense.get p i ≠ 0 then i else 0

private theorem degree_bound {v : List ℤ} {p : Polynomial ℤ} (h : Dense.Rep v p) :
    p.natDegree ≤ degree v := by
  by_cases hp : p = 0
  · simp [hp]
  have hn : Dense.get v p.natDegree ≠ 0 := by
    rw [h]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have hl : p.natDegree ∈ Finset.range v.length := by
    simp only [Finset.mem_range]
    by_contra e
    exact hn (by simp [Dense.get, Nat.le_of_not_gt e])
  simpa [degree, hn] using Finset.le_sup (f := fun i => if Dense.get v i ≠ 0 then i else 0) hl

variable {H P : Type} [LinearOrder H] [Fintype H] [LinearOrder P] [Fintype P]

/-- Cache a coefficient table per candidate and size each Bareiss
minor by the column count times the largest actual entry degree. -/
def selectLayer (data : Layers.Input H P P) (j : Nat) (s : Regions.Family H) :
    Regions.Family H :=
  let cols := (Scan.columnList s).map fun y =>
    (y, (Coefficients.build data.degree data.left data.right j (y.sort (· ≤ ·))).1)
  let f := fun y r => Coefficients.read ((cols.lookup y).getD []) r
  let rows := Scan.rows P P j
  let d := s.sup fun y => rows.sup fun r => degree (f y r)
  Bareiss.run s.card d ((Scan.scan H P P).entries j s) f

variable {data : Layers.Input H P P} {B : ℕ} {a b : H → P → Polynomial ℤ}

omit [Fintype H] in
theorem selectLayer_eq (h : Layers.Bounds data B a b) (j : Nat) (s : Regions.Family H) :
    selectLayer data j s = Layers.next data j s := by
  let col := fun y : Finset H => (Coefficients.build data.degree data.left data.right j
    (y.sort (· ≤ ·))).1
  let f := fun y r => Coefficients.read (((Scan.columnList s).map
    (fun x => (x,col x))).lookup y |>.getD []) r
  have eqf (y : Finset H) (hy : y ∈ s) (r : Shadow.Row P P j) :
      f y r = Layers.cell data j y r := by
    unfold f
    rw [List.lookup_graph col (Scan.mem_columnList s y |>.mpr hy)]
    rfl
  let l := (Scan.scan H P P).entries j s
  let rows := Scan.rows P P j
  let d := s.sup fun y => rows.sup fun r => degree (f y r)
  let mat := Shadow.column a b j
  have mem : ∀ e ∈ l, e.1 ∈ s ∧ e.2 ∈ rows := by
    rintro ⟨y,r⟩ h'
    simpa [l, rows, Scan.rows_eq_univ, Shadow.Scan.mem] using h'
  have rep : ∀ e ∈ l, Dense.Rep (f e.1 e.2) (mat e.1 e.2) := by
    intro e he
    rw [eqf _ (mem e he).1]
    exact Layers.cell_rep h j _ _
  have small : ∀ e ∈ l, Small (mat e.1 e.2) d
      (Coefficients.bits (Fintype.card P) (Fintype.card P) data.degree B j) := by
    intro e he
    refine ⟨(degree_bound (rep e he)).trans ?_,
      (Coefficients.coeff_small a b h.left h.right j (e.1.sort (· ≤ ·)) e.2).2⟩
    exact (Finset.le_sup (f := fun r => degree (f e.1 r)) (mem e he).2).trans
      (Finset.le_sup (f := fun y => rows.sup fun r => degree (f y r)) (mem e he).1)
  change Bareiss.run s.card d l f = _
  unfold Bareiss.run
  rw [cap_eq (Layers.rectangle j s) small s.card Reached.init (.init rep) (by simp),
    swapFuel s rows _ _ mem, Layers.next_eq h, show rows = Finset.univ from Scan.rows_eq_univ ..,
    Finset.card_univ]
  congr 1
  funext Y r
  exact Coefficients.map_coeff toRatFunc a b j _ r

def layer (data : Layers.Input H P P) : Nat → Regions.Family H
  | 0 => {∅}
  | j+1 => selectLayer data (j+1) (Shadow.extend (layer data j))

theorem layer_eq (h : Layers.Bounds data B a b) (j : Nat) :
    layer data j = Layers.layer data j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer, selectLayer_eq h, ih, Layers.layer]

end

open Network Lean
variable {W H : Type} [DecidableEq W] [LinearOrder H] [DecidableEq H] [Fintype W] [Fintype H]

/-- For each sorted column set reached by a matching of the first i rows,
store the signed sum of its matching products. Keep zero sums as keys.
Appending column j creates one inversion per earlier column greater than j. -/
def checkMinors (a : List (List Int)) : Except String Nat := do
  let mut d : Std.HashMap (List Nat) Int := (∅ : Std.HashMap _ _).insert [] 1
  for row in a do
    let mut next : Std.HashMap (List Nat) Int := ∅
    for (cols, v) in d.toList do
      for (x, j) in row.zipIdx do
        if x != 0 && !cols.contains j then
          let key := (j :: cols).mergeSort (· ≤ ·)
          let t := if (cols.filter (· > j)).length % 2 == 0 then v*x else -(v*x)
          next := next.insert key (next.getD key 0 + t)
    d := next
  if d.isEmpty || d.toList.any (fun p => p.2 == 0) then
    throw "Full-row minor check failed. No OCT answer"
  return d.size

def label {U P : Type} {r c : Nat} (rows : Fin r ≃ U) (ports : Fin c ≃ P)
    (E : U → U ⊕ P → Prop) [DecidableRel E] :
    Except String (Transfer.Input U P × Json) := do
  let cols := Weights.sumEnum rows ports
  let t := Weights.tabulate rows cols fun i j =>
    if E i j then (1 + (rows.symm i).val : Int) ^ (cols.symm j).val else 0
  let values := t.toList.map Vector.toList
  let count ← checkMinors values
  return (Weights.lookup rows cols t, Json.mkObj [
    ("labels", toJson values), ("fullRowMinors", toJson ((r+c).choose r)),
    ("matchable", toJson count)])

def transfers (g : Instance W H) [DecidableRel g.outside] [DecidableRel g.cross]
    (hg : Enumerates g) : Except String (Layers.Input H (Port W) (Port W) × Json) := do
  let rows := Weights.onList g.h hg.hnodup hg.htotal
  let ports := Weights.portEnum (Weights.onList g.w hg.wnodup hg.wtotal)
  let doubled := Weights.sumEnum rows rows
  let (f,fj) ← label doubled ports (forward (original g))
  let (r,rj) ← label rows ports (reverse (original g))
  let a := Weights.tabulate rows ports (Transfer.denseCopies doubled f)
  let b := Weights.tabulate rows ports (Transfer.denseOriginals rows r)
  return (⟨2 * Fintype.card H, Weights.lookup rows ports a, Weights.lookup rows ports b⟩,
    Json.mkObj [("forward", fj), ("reverse", rj),
      ("copies", toJson (a.toList.map Vector.toList)),
      ("originals", toJson (b.toList.map Vector.toList))])
private theorem matrix_bound {U P : Type} [Fintype U] [Fintype P] (A : Transfer.Input U P) :
    ∃ b : Nat, ∀ i j, |A i j| ≤ 2^b := by
  let b := Finset.univ.sup fun p : U × (U ⊕ P) => (A p.1 p.2).natAbs
  refine ⟨b,fun i j => ?_⟩
  have le : (A i j).natAbs ≤ b := Finset.le_sup
    (f := fun p : U × (U ⊕ P) => (A p.1 p.2).natAbs) (Finset.mem_univ (i,j))
  have h : (↑(A i j).natAbs : Int) ≤ ↑((2 : Nat)^b) := Nat.cast_le.mpr
    (le.trans (Nat.lt_two_pow_self (n := b)).le)
  simpa using h

/-- With the audited transfer entries, every optimized layer equals the
original executable layer. This identity does not need any minor assumption. -/
theorem transfers_layer_eq (g : Instance W H) [DecidableRel g.outside] [DecidableRel g.cross]
    (hg : Enumerates g) [LinearOrder (Port W)] {data evidence}
    (ok : transfers g hg = .ok (data,evidence)) (j : ℕ) :
    layer data j = Layers.layer data j := by
  rw [show (fun (a b : Port W) => instDecidableEqProd a b) =
    (fun (a b : Port W) => LinearOrder.toDecidableEq a b) from Subsingleton.elim _ _]
  unfold transfers at ok
  let rows := Weights.onList g.h hg.hnodup hg.htotal
  let ports := Weights.portEnum (Weights.onList g.w hg.wnodup hg.wtotal)
  let doubled := Weights.sumEnum rows rows
  dsimp only at ok
  cases hf : label doubled ports (forward (original g)) with
  | error e => simp [rows, ports, doubled] at hf; rw [hf] at ok; cases ok
  | ok fj =>
    cases hr : label rows ports (reverse (original g)) with
    | error e => simp [rows, ports, doubled] at hf hr; rw [hf,hr] at ok; cases ok
    | ok rj =>
      rcases fj with ⟨f,_⟩
      rcases rj with ⟨r,_⟩
      dsimp only [rows, ports, doubled] at hf hr
      rw [hf,hr] at ok
      cases ok
      obtain ⟨bf,hbf⟩ := matrix_bound f
      obtain ⟨br,hbr⟩ := matrix_bound r
      let n := 2 * Fintype.card H
      apply layer_eq (a := Transfer.polyCopies f) (b := Transfer.polyOriginals r)
        (B := n * (max bf br + n + n))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i p
        apply Transfer.numerator_bound false f (L := n) (by simp [n, two_mul]) _ (.inr i) p
        exact fun x y => (hbf x y).trans (pow_le_pow_right₀ (by decide) (le_max_left ..))
      · intro i p
        apply Transfer.numerator_bound true r (L := n) (by unfold n; omega) _ i p
        exact fun x y => (hbr x y).trans (pow_le_pow_right₀ (by decide) (le_max_right ..))
      · intro i p
        dsimp only
        rw [Weights.lookup_tabulate]
        exact Transfer.denseNumerator_rep doubled false f (.inr i) p
      · intro i p
        dsimp only
        rw [Weights.lookup_tabulate]
        exact Transfer.denseNumerator_rep rows true r i p

def regions (g : Instance W H) [DecidableRel g.outside] [DecidableRel g.cross]
    (hg : Enumerates g) (idH : H → Nat) (b : Nat) :
    Except String (List (Finset H) × Json) := do
  let (data, evidence) ← transfers g hg
  let ports := Weights.portEnum (Weights.onList g.w hg.wnodup hg.wtotal)
  let _ : LinearOrder (Port W) := LinearOrder.lift' ports.symm ports.symm.injective
  let layers := (Array.range (b+1)).map (layer data)
  let rs := Scan.columnList (Regions.build g.w.length b (fun j => layers[j]!))
  let names := fun (x : Finset H) => (x.sort (· ≤ ·)).map idH
  return (rs, Json.mkObj [("b", toJson b), ("transfer", evidence),
    ("layers", toJson (layers.map (fun l => (Scan.columnList l).map names))),
    ("regions", toJson (rs.map names))])

/-- Fixtures give W as the first k+1 vertices and color H by parity.
Refuse inputs where this would not be a genuine compression step. -/
def run (s : String) (b : Nat) : Except String Json := do
  let (n,k,edges) ← RunSAT.parse s
  if b == 0 || b > k+1 || k+1 ≥ n then throw "need 1 ≤ b ≤ k+1 < n"
  let G := RunSAT.graph n edges
  let V : Finset (Fin n) := Finset.univ
  let A := V.filter (fun v => v.val ≤ k)
  let base := fun v : Fin n => v.val % 2 == 1
  if hc : ∀ u v, G.Adj u v → u ∈ V \ A → v ∈ V \ A → base u ≠ base v then
    let g := Iterative.split G V A base hc
    let _ : DecidableRel g.inside := fun u v => inferInstanceAs (Decidable (G.Adj u v))
    let _ : DecidableRel g.outside := fun u v => inferInstanceAs (Decidable (G.Adj u v))
    let _ : DecidableRel g.cross := fun u v => inferInstanceAs (Decidable (G.Adj u v))
    let (rs, evidence) ← regions g (Iterative.enumerates_split G V A base hc)
      (fun v => v.val.val) b
    let mut tried := 0
    let mut answer := none
    for j in rs do
      tried := tried + 1
      if let some a := RunSAT.region g j k then
        answer := some (Iterative.assemble V A a)
        break
    return (RunSAT.json answer).mergeObj <| Json.mkObj [
      ("W", toJson (List.range (k+1))), ("queries", toJson tried), ("matrix", evidence)]
  else
    throw "H is not properly colored by vertex parity"

/-! General graphs. Iterative.solve supplies the split and its proper
coloring. Exhaust all proper matrix regions before allowing all of H.
That last formula makes correctness independent of the minor checker. -/

section
variable (g : Instance W H) [DecidableRel g.inside] [DecidableRel g.cross]
  [DecidableRel g.outside] (k : ℕ)

/-- The second component counts actual SAT queries, including the last one. -/
private def search : List (Finset H) → Option (Iterative.Assignment W H) × Nat
  | [] => (RunSAT.region g Finset.univ k, 1)
  | j :: js =>
    match RunSAT.region g j k with
    | some a => (some a, 1)
    | none =>
      let r := search js
      (r.1, r.2 + 1)

omit [LinearOrder H] in
private theorem search_spec (hg : Enumerates g) (js : List (Finset H)) :
    (∀ a, (search g k js).1 = some a → Iterative.Good g k a) ∧
      ((search g k js).1 = none → ¬ solves g k) := by
  induction js with
  | nil =>
    obtain ⟨yes,no⟩ := RunSAT.region_spec g hg Finset.univ k
    refine ⟨yes,?_⟩
    rintro e ⟨d,c,x,t,hb,hi,ho,hc⟩
    exact no e ⟨d,c,x,t,hb,hi,ho,hc,by simp⟩
  | cons j js ih =>
    rw [search]
    cases eq : RunSAT.region g j k with
    | none => exact ih
    | some a => simpa using (RunSAT.region_spec g hg j k).1 a eq

/-- A conservative cap confines the exponential minor check and dense
tables to at most 8 rows and 14 columns for b=1, or 6 and 10 for b=2. -/
private def plan (hg : Enumerates g) (b : Nat) : List (Finset H) × String :=
  if !(b == 1 && g.h.length ≤ 4 && g.w.length ≤ 3 ||
       b == 2 && g.h.length ≤ 3 && g.w.length ≤ 2) then ([], "size-cap")
  else
    letI := Solver.orderH g hg
    match regions g hg (fun v => g.h.idxOf v) b with
    | .error _ => ([], "minor-check-failed")
    | .ok (js, _) => (js.filter (· != Finset.univ), "matrix")

private def indices {V : Type} (xs : List V) (test : V → Bool) : List Nat :=
  (xs.zipIdx.filter (fun p => test p.1)).map Prod.snd

private def event (file : String) (b : Nat) (p : List (Finset H) × String)
    (r : Option (Iterative.Assignment W H) × Nat) : Json :=
  let full := r.2 > p.1.length
  let fallback := if !full then none
    else some (if p.2 == "matrix" then "proper-regions-exhausted" else p.2)
  let deleted := r.1.map fun (dw, _, dh, _) =>
    Json.mkObj [("W", toJson (indices g.w dw)), ("H", toJson (indices g.h dh))]
  Json.mkObj [("file", toJson file), ("b", toJson b),
    ("prefixSize", toJson (g.w.length + g.h.length)), ("wSize", toJson g.w.length),
    ("matrix", toJson (p.2 == "matrix")), ("fullReason", toJson fallback),
    ("properRegions", toJson p.1.length), ("queries", toJson r.2),
    ("testedH", toJson ((p.1 ++ [Finset.univ]).take r.2 |>.map
      fun j => indices g.h (fun v => decide (v ∈ j)))),
    ("deleted", toJson deleted)]

end

/-- Trace indices are local to the two sorted parts of the current prefix.
Trace output goes to stderr, separate from the answer on stdout. -/
def oracle (file : String) (b : Nat) : Iterative.Oracle :=
  fun _ _ _ _ _ _ g _ _ _ k =>
    if hg : Enumerates g then
      let p := plan g hg b
      let r := search g k p.1
      dbg_trace (event g file b p r).compress
      r.1
    else none

theorem correct (file : String) (b : Nat) : Iterative.Correct (oracle file b) := by
  intro W H _ _ _ _ g _ _ _ k hg _
  simp only [oracle, dite_eq_left hg]
  exact search_spec g k hg (plan g hg b).1

def general (n k : Nat) (edges : List (Nat × Nat)) (file : String) (b : Nat) :=
  Iterative.solve (oracle file b) (correct file b) (RunSAT.graph n edges) k

theorem general_iff (n k : Nat) (edges : List (Nat × Nat)) (file : String) (b : Nat) :
    (general n k edges file b).found.isSome = true ↔ ∃ D : Finset (Fin n), D.card ≤ k ∧
      ((RunSAT.graph n edges).induce {v | v ∉ D}).IsBipartite :=
  Iterative.solve_iff (oracle file b) (correct file b) _ _

end OCT.MatrixRun

def main (args : List String) : IO Unit := do
  let general := args.head? == some "--general"
  let bstr :: path :: paths := if general then args.drop 1 else args
    | throw (IO.userError "usage: lean --run MatrixRun.lean [--general] b graph ...")
  let some b := bstr.toNat? | throw (IO.userError "b must be a natural number")
  for name in path :: paths do
    let file := (System.FilePath.mk name).fileName.getD name
    let text ← IO.FS.readFile name
    let ans ← if general then do
      let (n,k,edges) ← IO.ofExcept (OCT.RunSAT.parse text)
      if b == 0 || b > k+1 then throw (IO.userError "need 1 ≤ b ≤ k+1")
      let r := OCT.MatrixRun.general n k edges file b
      pure ((OCT.RunSAT.json r.found).mergeObj (Lean.Json.mkObj [("calls", Lean.toJson r.calls)]))
    else IO.ofExcept (OCT.MatrixRun.run text b)
    IO.println (ans.mergeObj (Lean.Json.mkObj [("file", Lean.toJson file)])).compress
