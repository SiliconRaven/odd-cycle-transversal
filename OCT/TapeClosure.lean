import OCT.TapeMatrix
import OCT.Tabulate

/-! On two flat bit tables, run the same descending pivots and diagonal
clearing layer as `Closure.program`. The input mask determines the dimension. -/

namespace OCT.Stack

variable {X : Type} {src : X → Bits} {n : X → ℕ}
  {a : (x : X) → Fin (n x) → Bool}
  {edges : (x : X) → Fin (n x) → Fin (n x) → Bool}

private theorem poly_pivot {k : (x : X) → Fin (n x)}
    (size : Poly src (fun x => unary (n x))) (allowed : Poly src (fun x => List.ofFn (a x)))
    (prev : Poly src (fun x => matrix (edges x))) (index : Poly src (fun x => unary (k x).val)) :
    Poly src (fun x => matrix fun i j => edges x i j ||
      (a x (k x) && (edges x i (k x) && edges x (k x) j))) := by
  apply size.matrix size
  let input : Index₂ n n → Bits := indexed (indexed src)
  have hi : Poly input (fun z => unary z.1.2.val) := Poly.index.underIndex
  have hj : Poly input (fun z => unary z.2.val) := Poly.index
  have hk : Poly input (fun z => unary (k z.1.1).val) := index.underIndex.underIndex
  have hm : Poly input (fun z => matrix (edges z.1.1)) := prev.underIndex.underIndex
  have hn : Poly input (fun z => unary (n z.1.1)) := size.underIndex.underIndex
  have ha : Poly input (fun z => [a z.1.1 (k z.1.1)]) :=
    (allowed.getBit index).underIndex.underIndex
  exact (hm.getCell hn hi hj).or (ha.and ((hm.getCell hn hi hk).and (hm.getCell hn hk hj)))

private theorem poly_removeLoops (size : Poly src (fun x => unary (n x)))
    (prev : Poly src (fun x => matrix (edges x))) :
    Poly src (fun x => matrix fun i j => decide (i ≠ j) && edges x i j) := by
  apply size.matrix size
  let input : Index₂ n n → Bits := indexed (indexed src)
  have hi : Poly input (fun z => unary z.1.2.val) := Poly.index.underIndex
  have hj : Poly input (fun z => unary z.2.val) := Poly.index
  have hm : Poly input (fun z => matrix (edges z.1.1)) := prev.underIndex.underIndex
  have hn : Poly input (fun z => unary (n z.1.1)) := size.underIndex.underIndex
  have hne : Poly input (fun z => [decide (z.1.2 ≠ z.2)]) := by
    refine (hi.beq hj).not.congr (fun _ => rfl) ?_
    intro z
    simp [Fin.ext_iff, beq_eq_decide]
  exact hne.and (hm.getCell hn hi hj)

/-- One polynomial-time stack program for all dimensions. At step k the
previous matrix is the run on the suffix of pivots strictly above k. -/
theorem Poly.closure :
    Poly (fun x => pack (List.ofFn (a x)) (Stack.matrix (edges x)))
      (fun x => Stack.matrix (Closure.read (Closure.table (edges x) (a x)))) := by
  let src (x : X) := pack (List.ofFn (a x)) (Stack.matrix (edges x))
  let layer (x : X) (k : ℕ) :=
    Closure.read (Closure.run (edges x) (a x) (((List.finRange (n x)).drop k).map Closure.pivot))
  let F (x : X) (k : ℕ) := Stack.matrix (layer x k)
  have mask : Poly src (fun x => List.ofFn (a x)) := (Poly.refl src).left
  have count : Poly src (fun x => unary (n x)) := by simpa only [List.length_ofFn] using mask.length
  have init : Poly src (fun x => F x (n x)) := by
    refine (Poly.refl src).right.congr (fun _ => rfl) ?_
    intro x
    unfold F layer
    rw [List.drop_eq_nil_of_le (by simp)]
    congr 1
    funext i j
    simp [Closure.run]
  let ix (z : LoopIndex n) : Fin (n z.val.1) := ⟨z.val.2, z.property⟩
  let input (z : LoopIndex n) :=
    pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 (z.val.2+1))
  have step : Poly input (fun z => F z.val.1 z.val.2) := by
    have h := Poly.refl input
    have hm := h.left.left.trans (mask.reindex fun z : LoopIndex n => z.val.1)
    have hn := h.left.left.trans (count.reindex fun z : LoopIndex n => z.val.1)
    have hp := poly_pivot (k := ix) (edges := fun z : LoopIndex n => layer z.val.1 (z.val.2+1))
      hn hm h.right h.left.right
    refine hp.congr (fun _ => rfl) ?_
    intro z
    have hk : z.val.2 < (List.finRange (n z.val.1)).length := by simpa using z.property
    unfold F layer
    rw [List.drop_eq_getElem_cons hk, List.getElem_finRange, List.map_cons, Closure.run]
    congr 1
    funext i j
    rw [Closure.read_tabulate]
    rfl
  have size (x : X) (k : ℕ) (_ : k ≤ n x) :
      (F x k).length ≤ ((src x).length+2)^1 := by
    simp only [F, src, length_matrix, pack_length, pow_one]
    omega
  have layers := count.descend init step size
  refine (poly_removeLoops (edges := fun x => layer x 0) count layers).congr (fun _ => rfl) ?_
  intro x
  congr 1
  funext i j
  simp [Closure.table, Closure.program, Closure.run, Closure.removeLoops, Closure.Expr.eval, layer]

/-- At retained endpoints the flattened answer is precisely the Boolean
decision used by the reduction. -/
theorem torso_getD {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross]
    (hg : Network.Enumerates G) (Z : Finset H) (u v : Network.Vertex W ↥Z) :
    let ρ := Weights.vertices G hg
    let t := Weights.torsoTable G hg Z
    letI := Weights.torsoDec G hg Z t rfl
    (matrix (Closure.read t)).getD
      ((ρ.symm (Torso.embed Z u)).val * Weights.dim W H + (ρ.symm (Torso.embed Z v)).val) false =
      decide (Torso.net (Network.original G) Z u v) := by
  let _ := Weights.torsoDec G hg Z (Weights.torsoTable G hg Z) rfl
  dsimp only
  rw [getD_matrix]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, Weights.torsoTable]
  exact Closure.table_correct (Torso.embed Z) _ _ _
    (fun _ _ => decide_eq_true_iff) (fun i => Weights.omitted_spec Z _) u v

end OCT.Stack
