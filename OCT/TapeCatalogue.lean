import OCT.TapeLayers
import OCT.TapeTransfer

namespace OCT.Stack

/-- The timed machine returns the set certified in the external premise. -/
theorem coverSpec {P : OracleMachine.Program} {c a : ℕ}
    (hc : OracleMachine.CoverBound P c a) : Preprocess.Spec (TimedCover.procedure (OracleMachine.cover P) a) c := by
  intro n E S T hl hd
  obtain ⟨k,b,Z,h⟩ := hc n E S T
  obtain ⟨first,out,hk,hZ⟩ := h hl hd
  have h' := OracleMachine.cover_first P n k _ _ _ first out
  change Clock.First (OracleMachine.cover P).toMotor ((OracleMachine.cover P).init n E S T) k ⟨n,Z⟩ at h'
  simpa [TimedCover.procedure, TimedCover.execute, Clock.simulate_first _ h', hk] using hZ

namespace Routing
open Network
variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross]
  (hg : Enumerates G) (Z : Finset H)

theorem guard {p : Preprocess.Procedure} {c k I i t : ℕ} (hp : Preprocess.Spec p c)
    (hm : Fintype.card W = k+1) (ht : Preflight.fastBase k I (Envelope.scale c) i ≤ t) :
    let b := Rates.block (k+1) i
    let Z := Preprocess.wrap p W H G hg
    Isolation.bound (input G hg Z).L ≤ t ∧ 2^b ≤ t ∧ ∀ j ≤ b, Dimension.d (Fintype.card W) j ≤ t := by
  rw [Preflight.fastBase_eq] at ht
  obtain ⟨_,_,_,hL,_,hb,hd⟩ := Resources.base_bounds k I (Envelope.M (Envelope.scale c) k) i
  have grid := Envelope.grid hp G hg hm
  have iso := (Envelope.boundM grid).2.trans (hL.trans ht)
  refine ⟨?_, hb.trans ht, fun j hj => ?_⟩
  · simpa only [input, Weights.ofInstance, Fintype.card_coe] using iso
  · rw [hm]
    exact (Dimension.mono (Nat.succ_pos k) hj).trans (hd.trans ht)

private theorem dot_enum {J J' : Type} [Fintype J] [Fintype J']
    (e : J ≃ J') (f g : J' → RatFunc ℚ) :
    (f ∘ e) ⬝ᵥ (g ∘ e) = f ⬝ᵥ g := e.sum_comp (fun j => f j * g j)

/-- Renumbering both port axes preserves every separating test vector. -/
theorem separates {K : Finset W} {c : W → Bool} {D : Finset ↥Z}
    (hc : Canonical (Torso.net (original G) Z) K c D) :
    Shadow.Separates atZero (fun i => toRatFunc ∘ a G hg Z i) (fun i => toRatFunc ∘ b G hg Z i)
      (D.map (input G hg Z).interior.symm.toEmbedding) := by
  let A := input G hg Z
  have val : Shadow.Separates atZero (fun i => toRatFunc ∘ A.a (net G hg Z) i)
      (fun i => toRatFunc ∘ A.b (net G hg Z) i) D :=
    A.separates (E := net G hg Z) (Torso.shape (original_shape G)) hc
  intro Y hY
  have sub : Y.map A.interior.toEmbedding ⊆ D := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    simpa [A] using hY hi
  obtain ⟨p,q,hp,hq⟩ := val _ sub
  have eq (i : Fin (Fintype.card ↥Z)) :
      ((toRatFunc ∘ a G hg Z i) ⬝ᵥ (p ∘ A.ports)) * ((toRatFunc ∘ b G hg Z i) ⬝ᵥ (q ∘ A.ports)) =
      ((toRatFunc ∘ A.a (net G hg Z) (A.interior i)) ⬝ᵥ p) *
        ((toRatFunc ∘ A.b (net G hg Z) (A.interior i)) ⬝ᵥ q) :=
    congrArg₂ (· * ·) (dot_enum A.ports (toRatFunc ∘ A.a (net G hg Z) (A.interior i)) p)
      (dot_enum A.ports (toRatFunc ∘ A.b (net G hg Z) (A.interior i)) q)
  refine ⟨p ∘ A.ports, q ∘ A.ports, fun i hi => ?_, fun i hi => ?_⟩
  · rw [eq]
    exact hp _ (by simpa using hi)
  · rw [eq]
    exact hq _ (by simpa using hi)

noncomputable def catalogue := layerList (a G hg Z) (b G hg Z)

/-- The numeric selection may break ties in its own order. Every small
subset of every canonical separator is still present in its own layer. -/
theorem catalogue_spec (j : ℕ) :
    let L := catalogue G hg Z j
    L.Nodup ∧ L.length ≤ Dimension.d (Fintype.card W) j ∧ (∀ Y ∈ L, Y.card = j) ∧
    ∀ K c D, Canonical (Torso.net (original G) Z) K c D →
      ∀ Y ⊆ D.map (input G hg Z).interior.symm.toEmbedding, Y.card = j → Y ∈ L := by
  obtain ⟨size, listed⟩ := layerList_spec (a G hg Z) (b G hg Z) j
  refine ⟨layerList_nodup _ _ _, ?_, size, fun _ _ _ can => listed _ (separates G hg Z can)⟩
  have card : Fintype.card (PortRow (Fintype.card W * 2) j) = Dimension.d (Fintype.card W) j := by
    simp [PortRow, Sym.card_sym_eq_choose, Dimension.d, pow_two, mul_comm]
  exact (layerList_length _ _ _).trans_eq card

end Routing

/-- Produce all the catalogue masks on the sorted interior. The two
size hypotheses follow from the cheap preflight guard. -/
theorem Poly.torsoLayers {X : Type} {src : X → Bits} {b : X → ℕ}
    {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
    [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
    (G : (x : X) → Instance (W x) (H x))
    [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross]
    (hg : ∀ x, Network.Enumerates (G x)) (Z : (x : X) → Finset (H x))
    (data : Poly src (fun x => (Routing.ofInstance (G x) (hg x) (Z x)).code))
    (hb : Poly src (fun x => unary (b x)))
    {d : ℕ} (hiso : ∀ x, Isolation.bound (Routing.input (G x) (hg x) (Z x)).L ≤ ((src x).length+2)^d)
    (hdim : ∀ x j, j ≤ b x → Dimension.d (Fintype.card (W x)) j ≤ ((src x).length+2)^d) :
    Poly src (fun x => layers (b x) (Routing.catalogue (G x) (hg x) (Z x))) := by
  have cells := Poly.transferCells G hg Z data hiso
  have m : Poly src (fun x => unary (Fintype.card ↥(Z x))) := data.routeCount
  have n : Poly src (fun x => unary (Fintype.card (W x)*2)) :=
    data.right.left.mul (Poly.constant src (unary 2))
  let A := fun x => Routing.a (G x) (hg x) (Z x)
  let B := fun x => Routing.b (G x) (hg x) (Z x)
  have ha : Layer.Cells src A := cells.left
  have hz : Layer.Cells src B := cells.right
  refine m.layerLists n hb ha hz (d := d) ?_
  intro x j hj
  apply le_trans _ (hdim x j hj)
  simp only [Sym.card_sym_eq_choose, Fintype.card_fin, Dimension.d, Nat.mul_comm (Fintype.card (W x)) 2]
  exact Nat.le_self_pow (by decide : 2 ≠ 0) _

end OCT.Stack
