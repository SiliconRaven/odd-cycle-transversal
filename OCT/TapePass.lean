import OCT.TapeTrial
import OCT.TapeMasks

namespace OCT.Tape
open Stack

variable {X : Type} {src : X → Bits} {c e : ℕ} {f : ℕ → ℝ} (p : Compressor c e f)

private theorem frontMask {x : X → Batch} {v : (z : X) → Vertex (x z)}
    (hc : Poly src (fun z => (x z).code))
    (hi : Poly src (fun z => unary (v z).val)) :
    Poly src (fun z => mask (front (x z) ((v z).val+1))) := by
  let n := fun z => (x z).n
  have hn : Poly src (fun z => unary (n z)) := hc.left.left
  apply hn.tabulate
  have cmp := (Poly.index (n := n) (src := src)).le hi.underIndex
  exact cmp.congr (fun _ => rfl) (by intro z; simp [front])

private theorem extendPoly (x : X → Batch) (v : (z : X) → Vertex (x z))
    (y : (z : X) → Sol (x z)) (good : ∀ z, Iterative.Valid (x z).graph.graph
      (front (x z) (v z).val) (x z).k (y z))
    (hc : Poly src (fun z => (x z).code)) (hi : Poly src (fun z => unary (v z).val))
    (hy : Poly src (fun z => cert (y z))) :
    Poly src (fun z => reply (extend p (x z) (v z) (y z) (good z)).result) := by
  let s := fun z => enlarge (v z) (y z)
  have maskS : Poly src (fun z => Stack.mask (s z).1) := hy.left.maskInsert hi
  have hS : Poly src (fun z => cert (s z)) := maskS.pair hy.right
  let full := fun z => (s z).1.card = (x z).k+1
  have test : Poly src (fun z => [decide (full z)]) := by
    exact maskS.maskCard.beq hc.right.left.succ
  refine test.branch ?_ ?_
  · let call (z : {z // full z}) : Call :=
      ⟨x z.val, front (x z.val) ((v z.val).val+1), s z.val,
        by rw [front_succ]; exact (good z.val).enlarge _, z.property⟩
    have prep : Poly (fun z : {z // full z} => src z.val) (fun z => (call z).code) :=
      (hc.pair ((frontMask hc hi).pair hS)).reindex Subtype.val
    refine (prep.trans (p.poly.reindex call)).congr (fun _ => rfl) ?_
    intro z
    have h := z.property
    dsimp only [full, s] at h
    simp only [extend, dite_eq_left h, call, s]
  · refine (((Poly.constant src [true]).cons hS).reindex
      (fun z : {z // ¬ full z} => z.val)).congr (fun _ => rfl) ?_
    intro z
    have h := z.property
    dsimp only [full, s] at h
    simp [extend, h, reply, s]

private theorem advancePoly (x : X → Batch) (v : (z : X) → Vertex (x z))
    (s : (z : X) → State c e f (x z) (v z).val)
    (hc : Poly src (fun z => (x z).code)) (hi : Poly src (fun z => unary (v z).val))
    (hs : Poly src (fun z => reply (s z).result)) :
    Poly src (fun z => reply (advance p (x z) (v z) (s z)).result) := by
  let active := fun z => (s z).result.join.isSome = true
  have test : Poly src (fun z => [decide (active z)]) := by
    refine (Poly.classify (fun o => o.getD false) hs).congr (fun _ => rfl) ?_
    intro z
    unfold active
    rcases (s z).result with _ | (_ | b) <;> rfl
  refine test.branch ?_ ?_
  · let y (z : {z // active z}) := (s z.val).result.join.get z.property
    have eq (z : {z // active z}) : (s z.val).result = some (some (y z)) := by
      have h := Option.some_get z.property
      change some (y z) = (s z.val).result.join at h
      cases e : (s z.val).result <;> simp_all
    have ok (z : {z // active z}) := (s z.val).valid.1 _ (eq z)
    have hy : Poly (fun z : {z // active z} => src z.val) (fun z => cert (y z)) := by
      simpa only [eq, reply, List.tail_cons] using hs.tail.reindex (fun z : {z // active z} => z.val)
    have next := extendPoly (X := {z // active z}) p (fun z => x z.val) (fun z => v z.val) y ok
      (hc.reindex Subtype.val) (hi.reindex Subtype.val) hy
    refine next.congr (fun _ => rfl) ?_
    intro z
    have hz := eq z
    unfold advance
    split <;> grind
  · refine (hs.reindex (fun z : {z // ¬ active z} => z.val)).congr (fun _ => rfl) ?_
    intro z
    have h := z.property
    unfold active at h
    unfold advance
    split <;> simp_all

def pass (x : Batch) := (states p x x.n).result

theorem pass_correct (x : Batch) : Accurate x Finset.univ (pass p x) := by
  simpa [pass] using (states p x x.n).valid

theorem pass_ready (x : Batch) : Timely c e f x → pass p x ≠ none := (states p x x.n).ready

theorem pass_poly : Poly Batch.code (fun x => reply (pass p x)) := by
  let F := fun x j => reply (states p x j).result
  have hn : Poly Batch.code (fun x => unary x.n) := (Poly.refl Batch.code).left.left
  apply Poly.ascend (F := F) hn (d := 2)
  · have h := (Poly.constant Batch.code [true]).cons (hn.maskEmpty.pair (hn.replicate false))
    simpa [F, states, reply, cert, mask, Stack.mask] using h
  · let x := fun z : LoopIndex Batch.n => z.val.1
    let v := fun z : LoopIndex Batch.n => (⟨z.val.2,z.property⟩ : Vertex (x z))
    let input := fun z : LoopIndex Batch.n => pack (pack (x z).code (unary (v z).val)) (F (x z) (v z))
    have h := Poly.refl input
    have next := advancePoly p x v (fun z => states p (x z) (v z)) h.left.left h.left.right h.right
    refine next.congr (fun _ => rfl) ?_
    intro z
    simp only [x, v, F, states, dite_eq_left z.property]
  · intro x j _
    have hlen := reply_length (states p x j).result
    have h : 3*x.n+2 ≤ x.code.length+2 := by simp [Batch.code, unary]; omega
    exact hlen.trans (h.trans (Nat.le_pow (by decide)))

end OCT.Tape
