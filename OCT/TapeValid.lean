import OCT.TapeLift
import OCT.TapeGuard
import OCT.TapeCatalogue

/-! Region generation in a successful guarded compression trial. Its
only external machine is the polynomial-time cut-cover solver. -/
namespace OCT.Stack

open Network

section Compression
variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Enumerates G)

noncomputable def validRegions (Q : OracleMachine.Program) (a k i : ℕ) : List (Finset H) :=
  let Z := Preprocess.wrap (TimedCover.procedure (OracleMachine.cover Q) a) W H G hg
  Routing.raised G hg Z k (Rates.block (k+1) i) (Routing.catalogue G hg Z)

theorem validRegions_spec {Q : OracleMachine.Program} {c a k i : ℕ}
    (hq : OracleMachine.CoverBound Q c a) (hm : Fintype.card W = k+1) :
    Reduction.Valid G k (Rates.block (k+1) i) (validRegions G hg Q a k i).toFinset := by
  let Z := Preprocess.wrap (TimedCover.procedure (OracleMachine.cover Q) a) W H G hg
  have levels := Routing.catalogue_spec G hg Z
  have bounds := Rates.block_bounds (i := i) (Nat.succ_pos k)
  apply Routing.raised_valid G hg Z hm bounds.1 bounds.2.1 (Preprocess.covers (coverSpec hq) W H G hg)
  · exact fun j _ => (levels j).2.2.1
  · intro j _
    rw [← hm]
    exact (levels j).2.1
  · exact fun K col D hD j _ => (levels j).2.2.2 K col D hD

end Compression

variable {X : Type} {src : X → Bits} {W H : X → Type}
  [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)] [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).cross] [∀ x, DecidableRel (G x).outside]
  (hg : ∀ x, Enumerates (G x))

/-- Materialize the routing table before evaluating any levels. Fuel in unary
bounds the isolation family, row dimensions and per-set probe enumeration. -/
theorem Poly.validRegions {Q : OracleMachine.Program} {c a : ℕ} {k i t : X → ℕ}
    (hq : OracleMachine.CoverBound Q c a) (hm : ∀ x, Fintype.card (W x) = k x+1)
    (code : Poly src (fun x => Parts.fullCode (G x) (hg x)))
    (hk : Poly src (fun x => unary (k x))) (hi : Poly src (fun x => unary (i x)))
    (ht : Poly src (fun x => unary (t x)))
    (guard : ∀ x, Preflight.fastBase (k x) (Fintype.card (W x)+Fintype.card (H x))
      (Envelope.scale c) (i x) ≤ t x) :
    Poly src (fun x => words ((Stack.validRegions (G x) (hg x) Q a (k x) (i x)).map
      (Region.mask (G x) (hg x)))) := by
  let p := TimedCover.procedure (OracleMachine.cover Q) a
  let Z := fun x => Preprocess.wrap p _ _ (G x) (hg x)
  let b := fun x => Rates.block (k x+1) (i x)
  let table := fun x => (Routing.ofInstance (G x) (hg x) (Z x)).code
  let input := fun x => pack (table x) (pack (unary (k x+1)) (pack (unary (b x)) (unary (t x))))
  have start : Poly src input :=
    (Poly.preprocessRouting G hg hq code.right).pair (hk.succ.pair ((hk.block hi).pair ht))
  apply start.trans
  have bound x := Routing.guard (G x) (hg x) (coverSpec hq) (hm x) (guard x)
  have fuel (x) : t x ≤ ((input x).length+2)^1 := by simp [input, unary]; omega
  have h := Poly.refl input
  have levels := Poly.torsoLayers G hg Z h.left h.right.right.left (d := 1)
    (fun x => (bound x).1.trans (fuel x)) (fun x j hj => ((bound x).2.2 j hj).trans (fuel x))
  have top x := Routing.catalogue_spec (G x) (hg x) (Z x) (b x)
  have numbered := h.right.left.regionList h.right.right.left levels
    (fun x => (top x).1) (fun x => (top x).2.2.1) (d := 1)
    (fun x => (bound x).2.1.trans (fuel x))
  exact Poly.raiseFamily G hg Z h.left numbered

end OCT.Stack
