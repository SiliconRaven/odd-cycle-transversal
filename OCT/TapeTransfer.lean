import OCT.TapeRouting
import OCT.TapeDeterminant
import OCT.TapeLabel

/-! Cramer determinants on the two label grids of the actual reduction. -/
namespace OCT.Stack

variable {X : Type} {src : X → Bits}

private theorem replace_index {U P : Type} [DecidableEq U] {n m : ℕ}
    (ρ : Fin n ≃ U) (π : Fin m ≃ P) (i : U) (p : P) (j : Fin n) :
    ((Weights.sumEnum ρ π).symm (Transfer.replace i p (ρ j))).val =
      if j.val = (ρ.symm i).val then n + (π.symm p).val else j.val := by
  simp only [Transfer.replace, ← Fin.ext_iff, Equiv.eq_symm_apply]
  split
  · rfl
  · change (ρ.symm (ρ j)).val = _
    simp

private theorem power_index {U P : Type} [DecidableEq U] {n : ℕ}
    (ρ : Fin n ≃ U) (rev : Bool) (i : U) (p : P) (r j : Fin n) :
    Transfer.power rev (ρ r) (Transfer.replace i p (ρ j)) =
      if rev && !(j.val == (ρ.symm i).val) && !(r.val == j.val) then 1 else 0 := by
  by_cases h : ρ j = i
  · subst i; simp [Transfer.replace, Transfer.power]
  · simp [Transfer.replace, Transfer.power, h, ← Fin.ext_iff, Equiv.eq_symm_apply]

/-- The selected column is replaced by the requested port before taking
the determinant. Only reverse off-diagonal interior entries get a factor X. -/
theorem Poly.numerator {U P : X → Type} [∀ x, DecidableEq (U x)] [∀ x, Fintype (U x)]
    {n m : X → ℕ} (ρ : (x : X) → Fin (n x) ≃ U x) (π : (x : X) → Fin (m x) ≃ P x)
    (rev : Bool) (M : (x : X) → Transfer.Input (U x) (P x))
    (i : (x : X) → U x) (p : (x : X) → P x)
    (size : Poly src (fun x => unary (n x)))
    (hi : Poly src (fun x => unary ((ρ x).symm (i x)).val))
    (hp : Poly src (fun x => unary ((π x).symm (p x)).val))
    (entry : Poly (indexed (indexed src)) (fun z : Index₂ n (fun x => n x + m x) =>
      enc (M z.1.1 (ρ z.1.1 z.1.2) (Weights.sumEnum (ρ z.1.1) (π z.1.1) z.2)))) :
    Poly src (fun x => polyCode (Transfer.numerator rev (M x) (i x) (p x))) := by
  let mat x := (Transfer.system rev (M x)).submatrix id (Transfer.replace (i x) (p x))
  apply Poly.determinantEquiv (A := mat) ρ size
  let input : Index₂ n n → Bits := indexed (indexed src)
  let col (z : Index₂ n n) := (Weights.sumEnum (ρ z.1.1) (π z.1.1)).symm
    (Transfer.replace (i z.1.1) (p z.1.1) (ρ z.1.1 z.2))
  have row : Poly input (fun z => unary z.1.2.val) := Poly.index.underIndex
  have j : Poly input (fun z => unary z.2.val) := Poly.index
  have eq := j.beq hi.underIndex.underIndex
  have colIx : Poly input (fun z => unary (col z).val) := by
    refine (eq.ite (size.add hp).underIndex.underIndex j).congr (fun _ => rfl) ?_
    intro z
    simp only [col, replace_index, beq_iff_eq]
    split <;> rfl
  let remap (z : Index₂ n n) : Index₂ n (fun x => n x + m x) := ⟨z.1, col z⟩
  have val := ((Poly.refl input).left.pair colIx).trans (entry.reindex remap)
  have power := (((Poly.constant input [rev]).and eq.not).and (row.beq j).not).ite
    (Poly.constant input (unary 1)) (Poly.constant input (unary 0))
  have k : Poly input (fun z => unary (Transfer.power rev (ρ z.1.1 z.1.2)
      (Transfer.replace (i z.1.1) (p z.1.1) (ρ z.1.1 z.2)))) := by
    refine power.congr (fun _ => rfl) ?_
    intro z
    simp only [power_index]
    split <;> rfl
  refine (k.monomial val).congr (fun _ => rfl) ?_
  intro z
  simp only [remap, col, Equiv.apply_symm_apply]
  rfl

section Transfer
open Network

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross]
  (hg : ∀ x, Enumerates (G x)) (Z : (x : X) → Finset (H x))

local notation "A" => fun x => Routing.input (G x) (hg x) (Z x)
local notation "D" => fun x => Routing.ofInstance (G x) (hg x) (Z x)
local notation "E" => fun x => Routing.net (G x) (hg x) (Z x)

private theorem poly_forward {v : (x : X) → ↥(Z x) ⊕ ↥(Z x)}
    {u : (x : X) → (↥(Z x) ⊕ ↥(Z x)) ⊕ Port (W x)}
    (data : Poly src (fun x => ((D) x).code))
    (row : Poly src (fun x => unary (((A) x).fr (v x)).val))
    (col : Poly src (fun x => unary (((A) x).fc (u x)).val))
    {d} (lim : ∀ x, Isolation.bound ((A) x).L ≤ ((src x).length+2)^d) :
    Poly src (fun x => enc (((A) x).F ((E) x) (v x) (u x))) := by
  have h : Poly src (fun x => [decide (forward ((E) x) (v x) (u x))]) := by
    refine (data.routeForward row col).congr (fun _ => rfl) ?_
    exact fun x => congrArg (fun b => [b]) (Routing.forward_eq (G x) (hg x) (Z x) (v x) (u x))
  exact Poly.label data.routeSize row col h lim

private theorem poly_reverse {v : (x : X) → ↥(Z x)} {u : (x : X) → ↥(Z x) ⊕ Port (W x)}
    (data : Poly src (fun x => ((D) x).code))
    (row : Poly src (fun x => unary (((A) x).rr (v x)).val))
    (col : Poly src (fun x => unary (((A) x).rc (u x)).val))
    {d} (lim : ∀ x, Isolation.bound ((A) x).L ≤ ((src x).length+2)^d) :
    Poly src (fun x => enc (((A) x).G ((E) x) (v x) (u x))) := by
  have h : Poly src (fun x => [decide (reverse ((E) x) (v x) (u x))]) := by
    refine (data.routeReverse row col).congr (fun _ => rfl) ?_
    exact fun x => congrArg (fun b => [b]) (Routing.reverse_eq (G x) (hg x) (Z x) (v x) (u x))
  exact Poly.label data.routeSize row col h lim

private theorem length_under {n m : X → ℕ} (z : Index₂ n m) :
    (src z.1.1).length+2 ≤ (indexed (indexed src) z).length+2 := by
  simp only [indexed, pack_length]
  omega

theorem Poly.transfer (i : (x : X) → ↥(Z x)) (p : (x : X) → Port (W x))
    (data : Poly src (fun x => ((D) x).code))
    (row : Poly src (fun x => unary (((A) x).interior.symm (i x)).val))
    (col : Poly src (fun x => unary (((A) x).ports.symm (p x)).val))
    {d} (lim : ∀ x, Isolation.bound ((A) x).L ≤ ((src x).length+2)^d) :
    Poly src (fun x => pack (polyCode (((A) x).a ((E) x) (i x) (p x)))
      (polyCode (((A) x).b ((E) x) (i x) (p x)))) := by
  let n x := Fintype.card ↥(Z x)
  let m x := Fintype.card (W x)*2
  have size : Poly src (fun x => unary (n x)) := data.routeCount
  apply Poly.pair
  · apply Poly.numerator (fun x => ((A) x).forwardRows) (fun x => ((A) x).ports) false
      (fun x => ((A) x).F ((E) x)) (fun x => .inr (i x)) p (size.add size) (size.add row) col
    let Y := Index₂ (fun x => n x+n x) (fun x => n x+n x+m x)
    apply poly_forward (fun z : Y => G z.1.1) (fun z => hg z.1.1) (fun z => Z z.1.1)
      data.underIndex.underIndex (d := d)
    · refine Poly.index.underIndex.congr (fun _ => rfl) ?_
      intro z
      simp [Weights.Input.fr, Weights.Input.indices]
    · refine Poly.index.congr (fun _ => rfl) ?_
      intro z
      simp [Weights.Input.fc, Weights.Input.indices, Weights.Input.forwardCols]
    · exact fun z => (lim z.1.1).trans (Nat.pow_le_pow_left (length_under z) d)
  · apply Poly.numerator (fun x => ((A) x).interior) (fun x => ((A) x).ports) true
      (fun x => ((A) x).G ((E) x)) i p size row col
    let Y := Index₂ n (fun x => n x+m x)
    apply poly_reverse (fun z : Y => G z.1.1) (fun z => hg z.1.1) (fun z => Z z.1.1)
      data.underIndex.underIndex (d := d)
    · refine Poly.index.underIndex.congr (fun _ => rfl) ?_
      intro z
      simp [Weights.Input.rr, Weights.Input.indices]
    · refine Poly.index.congr (fun _ => rfl) ?_
      intro z
      simp [Weights.Input.rc, Weights.Input.indices, Weights.Input.reverseCols]
    · exact fun z => (lim z.1.1).trans (Nat.pow_le_pow_left (length_under z) d)

end Transfer

namespace Routing
variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross]
  (hg : Network.Enumerates G) (Z : Finset H)

/-- The two transfers, with both axes in the solver's order. -/
noncomputable def a (i : Fin (Fintype.card ↥Z)) (j : Fin (Fintype.card W * 2)) :=
  let A := input G hg Z
  A.a (net G hg Z) (A.interior i) (A.ports j)

noncomputable def b (i : Fin (Fintype.card ↥Z)) (j : Fin (Fintype.card W * 2)) :=
  let A := input G hg Z
  A.b (net G hg Z) (A.interior i) (A.ports j)

end Routing

theorem Poly.transferCells {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
    [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
    (G : (x : X) → Instance (W x) (H x))
    [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross]
    (hg : ∀ x, Network.Enumerates (G x)) (Z : (x : X) → Finset (H x))
    (data : Poly src (fun x => (Routing.ofInstance (G x) (hg x) (Z x)).code))
    {d} (lim : ∀ x, Isolation.bound (Routing.input (G x) (hg x) (Z x)).L ≤ ((src x).length+2)^d) :
    Poly (indexed (indexed src))
      (fun z : Index₂ (fun x => Fintype.card ↥(Z x)) (fun x => Fintype.card (W x)*2) =>
        let x := z.1.1
        pack (polyCode (Routing.a (G x) (hg x) (Z x) z.1.2 z.2))
          (polyCode (Routing.b (G x) (hg x) (Z x) z.1.2 z.2))) := by
  let Y := Index₂ (fun x => Fintype.card ↥(Z x)) (fun x => Fintype.card (W x)*2)
  let A (z : Y) := Routing.input (G z.1.1) (hg z.1.1) (Z z.1.1)
  apply Poly.transfer (fun z : Y => G z.1.1) (fun z => hg z.1.1) (fun z => Z z.1.1)
    (fun z => (A z).interior z.1.2) (fun z => (A z).ports z.2) data.underIndex.underIndex (d := d)
  · refine Poly.index.underIndex.congr (fun _ => rfl) ?_
    simp [A]
  · refine Poly.index.congr (fun _ => rfl) ?_
    simp [A]
  · exact fun z => (lim z.1.1).trans (Nat.pow_le_pow_left (length_under z) d)

end OCT.Stack
