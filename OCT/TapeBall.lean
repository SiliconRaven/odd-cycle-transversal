import OCT.TapeAny
import OCT.CNF
import OCT.TapeNetwork

/-! Materialize the component relation by simultaneous expansion from
every vertex. One iteration scans all potential intermediate vertices. -/

namespace OCT.Stack

variable {X : Type} {src : X → Bits} {n : X → ℕ}

private theorem expand_poly
    (m e : (x : X) → Fin (n x) → Fin (n x) → Bool)
    (hn : Poly src (fun x => unary (n x)))
    (hm : Poly src (fun x => matrix (m x))) (he : Poly src (fun x => matrix (e x))) :
    Poly src (fun x => matrix fun i j => m x i j ||
      decide (∃ k, (m x i k && (e x k j || e x j k)) = true)) := by
  apply hn.matrix hn
  let input : Index₂ n n → Bits := indexed (indexed src)
  have hi : Poly input (fun z => unary z.1.2.val) := Poly.index.underIndex
  have hj : Poly input (fun z => unary z.2.val) := Poly.index
  have size : Poly input (fun z => unary (n z.1.1)) := hn.underIndex.underIndex
  have prev : Poly input (fun z => matrix (m z.1.1)) := hm.underIndex.underIndex
  apply (prev.getCell size hi hj).or
  apply size.anyFin (p := fun z k => m z.1.1 z.1.2 k && (e z.1.1 k z.2 || e z.1.1 z.2 k))
  let M (z : Index₂ n n) := n z.1.1
  have hk : Poly (indexed input) (fun z : Index M => unary z.2.val) := Poly.index
  have adj : Poly (indexed input) (fun z : Index M => matrix (e z.1.1.1)) :=
    he.underIndex.underIndex.underIndex
  exact (prev.underIndex.getCell size.underIndex hi.underIndex hk).and
    ((adj.getCell size.underIndex hk hj.underIndex).or
     (adj.getCell size.underIndex hj.underIndex hk))

variable {W H : X → Type} [∀ x, DecidableEq (H x)]
  (G : ∀ x, Instance (W x) (H x)) [∀ x, DecidableRel (G x).outside]

theorem Poly.ballMatrix (enum : ∀ x, Fin (n x) ≃ H x) (all : ∀ x v, v ∈ (G x).h)
    (hn : Poly src (fun x => unary (n x)))
    (he : Poly src (fun x => Stack.matrix fun i j =>
      decide ((G x).outside (enum x i) (enum x j)))) :
    Poly src (fun x => Stack.matrix fun i j =>
      decide (enum x j ∈ CNF.ball (G x) (enum x i) (n x))) := by
  let m x t i j := decide (enum x j ∈ CNF.ball (G x) (enum x i) t)
  let e x i j := decide ((G x).outside (enum x i) (enum x j))
  have recur (x : X) (t : ℕ) (i j : Fin (n x)) :
      (m x t i j || decide (∃ k, (m x t i k && (e x k j || e x j k)) = true)) =
      m x (t+1) i j := by
    let s := CNF.ball (G x) (enum x i) t
    change _ = decide (enum x j ∈ s ∪ (G x).h.toFinset.filter
      (fun y => ∃ z ∈ s, (G x).outside z y ∨ (G x).outside y z))
    apply Bool.eq_iff_iff.mpr
    simp only [m, e, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff,
      Finset.mem_union, Finset.mem_filter, List.mem_toFinset, all, true_and]
    apply or_congr_right
    constructor
    · rintro ⟨k,h⟩; exact ⟨enum x k,h⟩
    · rintro ⟨v,h⟩; obtain ⟨k,rfl⟩ := (enum x).surjective v; exact ⟨k,h⟩
  let F x t := Stack.matrix (m x t)
  have init : Poly src (fun x => F x 0) := by
    apply hn.matrix hn
    have hi : Poly (indexed (indexed src)) (fun z : Index₂ n n => unary z.1.2.val) :=
      Poly.index.underIndex
    refine (hi.beq Poly.index).congr (fun _ => rfl) ?_
    intro z
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    simp only [m, CNF.ball, decide_eq_true_iff, Finset.mem_singleton, Equiv.apply_eq_iff_eq, beq_iff_eq, Fin.ext_iff]
    exact eq_comm
  have step : Poly (fun z : LoopIndex n => pack (pack (src z.val.1) (unary z.val.2))
        (F z.val.1 z.val.2)) (fun z => F z.val.1 (z.val.2+1)) := by
    have id := Poly.refl (fun z : LoopIndex n => pack (pack (src z.val.1) (unary z.val.2))
      (F z.val.1 z.val.2))
    have count := id.left.left.trans (hn.reindex fun z : LoopIndex n => z.val.1)
    have adj := id.left.left.trans (he.reindex fun z : LoopIndex n => z.val.1)
    have h := expand_poly (fun z : LoopIndex n => m z.val.1 z.val.2)
      (fun z => e z.val.1) count id.right adj
    simpa only [recur] using h
  obtain ⟨d,hd⟩ := he.size
  apply hn.ascend init step (d := d)
  intro x i _
  simp only [F, length_matrix]
  have := hd x
  simp only [length_matrix] at this
  omega

variable [∀ x, DecidableEq (W x)] [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).cross]
  (hg : ∀ x, Network.Enumerates (G x))

theorem Poly.component (h : Poly src (fun x => Parts.fullCode (G x) (hg x))) :
    Poly src (fun x => Stack.matrix fun i j => decide
      (Parts.interiorEnum (G x) (hg x) j ∈ CNF.component (G x) (Parts.interiorEnum (G x) (hg x) i))) := by
  have hn : Poly src (fun x => unary (Fintype.card (H x))) := by
    simpa [Parts.ofInstance] using h.right.right.left.length
  have hall (x : X) (v : H x) : v ∈ (G x).h := by
    simp [← List.mem_toFinset, (hg x).htotal]
  have q := Poly.ballMatrix G (fun x => Parts.interiorEnum (G x) (hg x)) hall hn h.right.right.right.left
  refine q.congr (fun _ => rfl) ?_
  intro x
  simp only [CNF.component, (hg x).htotal, Finset.card_univ]

end OCT.Stack
