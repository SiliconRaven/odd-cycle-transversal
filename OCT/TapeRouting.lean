import OCT.TapeNetwork
import OCT.TapeSubset

/-! Translate label-grid coordinates to the retained rows of the torso.
The copies and port blocks follow the numberings in Weights.Input. -/
namespace OCT.Stack

open Network

structure Routing where
  h : ℕ
  w : ℕ
  u : ℕ
  pos : Fin u → Fin h
  table : Bits

namespace Routing

def positions (d : Routing) := List.ofFn fun i => unary (d.pos i).val
def code (d : Routing) := pack (unary d.h) (pack (unary d.w) (pack (words d.positions) d.table))
abbrev dim (d : Routing) := d.h + (d.w*2 + d.w*2)
abbrev size (d : Routing) := 2*d.u + 2*d.w

def col (d : Routing) (i : ℕ) := (d.positions.getD i []).length
def read (d : Routing) (i j : ℕ) := d.table.getD (i*d.dim+j) false

def forwardBit (d : Routing) (r s : ℕ) :=
  let i := d.col (if d.u ≤ r then r - d.u else r)
  let p := decide (d.u+d.u ≤ s)
  let j := if p then d.h + (s-(d.u+d.u)) else d.col s
  (r == s) || ((!decide (d.u ≤ s) || p) && d.read j i)

def reverseBit (d : Routing) (r s : ℕ) :=
  let j := if d.u ≤ s then d.h + (d.w*2 + (s-d.u)) else d.col s
  (r == s) || d.read (d.col r) j

@[simp] theorem col_pos (d : Routing) (i : Fin d.u) : d.col i.val = (d.pos i).val := by
  simp [col, positions, List.getD_eq_getElem?_getD, i.isLt, unary]

section Instance

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) (hg : Enumerates G) (Z : Finset H)

abbrev input : Weights.Input W ↥Z :=
  letI := Solver.orderH G hg
  Weights.ofInstance G hg Z

def posOf (i : Fin (Fintype.card ↥Z)) :=
  (Parts.interiorEnum G hg).symm ((input G hg Z).interior i).val

theorem posOf_strictMono : StrictMono (posOf G hg Z) := by
  let _ := Solver.orderH G hg
  intro i j h
  exact onOrdered_strictMono ↥Z h

theorem posOf_range (i : Fin (Fintype.card H)) :
    Parts.interiorEnum G hg i ∈ Z ↔ i ∈ Set.range (posOf G hg Z) := by
  constructor
  · intro hi
    refine ⟨(input G hg Z).interior.symm ⟨_, hi⟩, ?_⟩
    simp [posOf]
  · rintro ⟨j,rfl⟩
    simp [posOf]

variable [DecidableRel G.outside] [DecidableRel G.cross]

def ofInstance : Routing :=
  ⟨Fintype.card H, Fintype.card W, Fintype.card ↥Z, posOf G hg Z,
    matrix (Closure.read (Weights.torsoTable G hg Z))⟩

local notation "A" => input G hg Z
local notation "D" => ofInstance G hg Z
def net (G : Instance W H) (_hg : Enumerates G) (Z : Finset H) := Torso.net (original G) Z
local notation "E" => net G hg Z

private abbrev idx (u : Vertex W ↥Z) := ((Weights.vertices G hg).symm (Torso.embed Z u)).val
private abbrev ix (v : ↥Z) := ((input G hg Z).interior.symm v).val
private abbrev ip (p : Port W) := ((input G hg Z).ports.symm p).val

instance : DecidableRel E := Weights.torsoDec G hg Z (Weights.torsoTable G hg Z) rfl

@[local simp] private theorem read_idx (u v : Vertex W ↥Z) :
    (D).read (idx G hg Z u) (idx G hg Z v) = decide (E u v) :=
  torso_getD G hg Z u v

@[local simp] private theorem col_ix (u : ↥Z) : (D).col (ix G hg Z u) = idx G hg Z (.inl u) := by
  rw [show (D).col (ix G hg Z u) = _ from col_pos D ((A).interior.symm u)]
  simp only [ofInstance, posOf, Equiv.apply_symm_apply]
  rfl

@[local simp] private theorem idx_src (p : Port W) :
    (D).h + ip G hg Z p = idx G hg Z (src p) := rfl
@[local simp] private theorem idx_snk (p : Port W) :
    (D).h + ((D).w * 2 + ip G hg Z p) = idx G hg Z (snk p) := rfl

private theorem ix_lt (v : ↥Z) : ix G hg Z v < (D).u := ((A).interior.symm v).isLt

theorem reverse_eq (v : ↥Z) (u : ↥Z ⊕ Port W) :
    (D).reverseBit ((A).rr v).val ((A).rc u).val = decide (reverse E v u) := by
  rcases u with a | p
  · change (D).reverseBit (ix G hg Z v) (ix G hg Z a) = _
    have hn := Nat.not_le_of_gt (ix_lt G hg Z a)
    simp only [reverseBit, hn, ↓reduceIte, col_ix, read_idx]
    apply Bool.eq_iff_iff.mpr
    have eq : ix G hg Z v = ix G hg Z a ↔ a = v := by
      simp only [ix, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]; exact eq_comm
    simp [eq, reverse]
  · change (D).reverseBit (ix G hg Z v) ((D).u + ip G hg Z p) = _
    have h := ix_lt G hg Z v
    have hn : ix G hg Z v ≠ (D).u + ip G hg Z p := by omega
    simp only [reverseBit, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
      col_ix, idx_snk, read_idx]
    apply Bool.eq_iff_iff.mpr
    simp [hn, reverse]

private theorem row_col (v : ↥Z ⊕ ↥Z) :
    let r := ((A).fr v).val
    (D).col (if (D).u ≤ r then r - (D).u else r) =
      idx G hg Z (.inl (Sum.elim id id v)) := by
  rcases v with v | v
  · change (D).col (if (D).u ≤ ix G hg Z v then _ else ix G hg Z v) = _
    simp [Nat.not_le_of_gt (ix_lt G hg Z v)]
  · change (D).col (if (D).u ≤ (D).u + ix G hg Z v then (D).u + ix G hg Z v - (D).u else _) = _
    simp

theorem forward_eq (v : ↥Z ⊕ ↥Z) (u : (↥Z ⊕ ↥Z) ⊕ Port W) :
    (D).forwardBit ((A).fr v).val ((A).fc u).val = decide (forward E v u) := by
  have diag : ((A).fr v).val = ((A).fc u).val ↔ u = .inl v := by
    change ((A).fc (.inl v)).val = ((A).fc u).val ↔ _
    simp [← Fin.ext_iff, eq_comm]
  simp only [forwardBit, row_col]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, diag, decide_eq_true_iff, forward]
  rcases u with (a | a) | p
  · have hi := ix_lt G hg Z a
    have e : ((A).fc (.inl (.inl a))).val = ix G hg Z a := rfl
    simp [e, show ¬ (D).u ≤ ix G hg Z a by omega, show ¬ (D).u + (D).u ≤ ix G hg Z a by omega]
  · have hi := ix_lt G hg Z a
    have e : ((A).fc (.inl (.inr a))).val = (D).u + ix G hg Z a := rfl
    simp [e, show ¬ (D).u + (D).u ≤ (D).u + ix G hg Z a by omega]
  · have e : ((A).fc (.inr p)).val = (D).u + (D).u + ip G hg Z p := rfl
    simp [e]

end Instance
end Routing

variable {X : Type} {src : X → Bits}

section Compression

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross]
  (hg : ∀ x, Enumerates (G x)) (Z : (x : X) → Finset (H x))

theorem Poly.routing
    (h : Poly src (fun x => (Parts.ofInstance (G x) (hg x)).code))
    (mask : Poly src (fun x => List.ofFn fun i => decide (Parts.interiorEnum (G x) (hg x) i ∈ Z x)))
    (table : Poly src (fun x => Stack.matrix (Closure.read (Weights.torsoTable (G x) (hg x) (Z x))))) :
    Poly src (fun x => (Routing.ofInstance (G x) (hg x) (Z x)).code) := by
  have pos := mask.subindices (fun x => Routing.posOf_strictMono (G x) (hg x) (Z x))
    (fun x i => decide_eq_true_iff.trans (Routing.posOf_range (G x) (hg x) (Z x) i))
  have n : Poly src (fun x => unary (Fintype.card (H x))) := by
    simpa only [List.length_ofFn] using mask.length
  exact n.pair (h.left.pair (pos.pair table))

theorem Poly.preprocessRouting {P : OracleMachine.Program} {c a : ℕ}
    (hc : OracleMachine.CoverBound P c a)
    (h : Poly src (fun x => (Parts.ofInstance (G x) (hg x)).code)) :
    let p := TimedCover.procedure (OracleMachine.cover P) a
    Poly src (fun x => (Routing.ofInstance (G x) (hg x) (Preprocess.wrap p _ _ (G x) (hg x))).code) := by
  let p := TimedCover.procedure (OracleMachine.cover P) a
  have prep := Poly.preprocess G hg hc h
  refine Poly.routing G hg _ h ?_ prep.right
  have n : Poly src (fun x => unary (Fintype.card (H x))) := by
    simpa only [List.length_ofFn, Parts.ofInstance] using h.right.left.length
  apply n.tabulate
  refine (prep.left.underIndex.getD Poly.index).congr (fun _ => rfl) ?_
  rintro ⟨x,i⟩
  let j := (Weights.vertices (G x) (hg x)).symm (.inl (Parts.interiorEnum (G x) (hg x) i))
  have he : j.val = i.val := by
    change ((Parts.interiorEnum (G x) (hg x)).symm (Parts.interiorEnum (G x) (hg x) i)).val = _
    simp
  simp only [OracleMachine.mask, ← he, getD_ofFn]
  simp [Preprocess.wrap, j]

end Compression

variable {d : X → Routing} {i j : X → ℕ}

theorem Poly.routeCount (h : Poly src (fun x => (d x).code)) :
    Poly src (fun x => unary (d x).u) := by
  simpa only [Routing.positions, List.length_ofFn] using h.right.right.left.lenWords

theorem Poly.routeSize (h : Poly src (fun x => (d x).code)) :
    Poly src (fun x => unary (d x).size) := by
  have two := Poly.constant src (unary 2)
  exact (two.mul h.routeCount).add (two.mul h.right.left)

private theorem poly_col (h : Poly src (fun x => (d x).code))
    (k : Poly src (fun x => unary (i x))) : Poly src (fun x => unary ((d x).col (i x))) :=
  (h.right.right.left.getWord k).length

private theorem poly_read (h : Poly src (fun x => (d x).code))
    (r : Poly src (fun x => unary (i x))) (s : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [(d x).read (i x) (j x)]) := by
  have ports := h.right.left.mul (Poly.constant src (unary 2))
  exact h.right.right.right.getD ((r.mul (h.left.add (ports.add ports))).add s)

theorem Poly.routeForward (h : Poly src (fun x => (d x).code))
    (r : Poly src (fun x => unary (i x))) (s : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [(d x).forwardBit (i x) (j x)]) := by
  have u := h.routeCount
  have p := (u.add u).le s
  have ri : Poly src (fun x => unary (if (d x).u ≤ i x then i x - (d x).u else i x)) := by
    refine ((u.le r).ite (r.sub u) r).congr (fun _ => rfl) ?_
    intro x
    simp only [decide_eq_true_iff]
    split <;> rfl
  have sj : Poly src (fun x => unary (if decide ((d x).u+(d x).u ≤ j x) then
      (d x).h + (j x-((d x).u+(d x).u)) else (d x).col (j x))) := by
    refine (p.ite (h.left.add (s.sub (u.add u))) (poly_col h s)).congr (fun _ => rfl) ?_
    intro x
    split <;> rfl
  exact (r.beq s).or (((u.le s).not.or p).and (poly_read h sj (poly_col h ri)))

theorem Poly.routeReverse (h : Poly src (fun x => (d x).code))
    (r : Poly src (fun x => unary (i x))) (s : Poly src (fun x => unary (j x))) :
    Poly src (fun x => [(d x).reverseBit (i x) (j x)]) := by
  have u := h.routeCount
  have ports := h.right.left.mul (Poly.constant src (unary 2))
  have sj : Poly src (fun x => unary (if (d x).u ≤ j x then
      (d x).h + ((d x).w*2 + (j x-(d x).u)) else (d x).col (j x))) := by
    refine ((u.le s).ite (h.left.add (ports.add (s.sub u))) (poly_col h s)).congr (fun _ => rfl) ?_
    intro x
    simp only [decide_eq_true_iff]
    split <;> rfl
  exact (r.beq s).or (poly_read h (poly_col h r) sj)

end OCT.Stack
