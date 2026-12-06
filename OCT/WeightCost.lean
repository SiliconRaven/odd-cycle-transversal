import OCT.Weights
import OCT.BareissCost
import OCT.Resources
import OCT.BitWork
import OCT.IsolationCost

/-! Indexed table and arithmetic costs for the two precomputed transfers.
Table extents come from the enumerations passed to tabulate. Bit widths
include a sign bit. The model counts indexed operations, not Lean runtime. -/

namespace OCT.WeightCost

open Weights Network Resources

variable {W U H : Type} [Fintype W] [Fintype U]

/-- Combine a charge over precisely the indices written by tabulate. -/
def visit {V P : Type} {m n : ℕ} (ρ : Fin m ≃ V) (σ : Fin n ≃ P) (cost : V → P → ℕ) :=
  ∑ i : Fin m, ∑ j : Fin n, cost (ρ i) (σ j)

theorem visit_const {V P : Type} {m n : ℕ} (ρ : Fin m ≃ V) (σ : Fin n ≃ P) (c : ℕ) :
    visit ρ σ (fun _ _ => c) = m * n * c := by simp [visit, mul_assoc]

variable (A : Input W U)

def labelCells :=
  visit A.forwardRows A.forwardCols (fun _ _ => 1) + visit A.interior A.reverseCols (fun _ _ => 1)

/-- Each cell of each output table runs one determinant. -/
def transferCells := visit A.interior A.ports (fun _ _ => 1)

def slots := transferCells A * ((2 * Fintype.card U + 1) + (Fintype.card U + 1))

theorem labelCells_le : labelCells A ≤ A.L ^ 2 + A.L ^ 2 := by
  simp only [labelCells, visit_const, mul_one, pow_two]
  have := A.room
  gcongr <;> omega

theorem transferCells_le : transferCells A ≤ A.L ^ 2 := by
  simp only [transferCells, visit_const, mul_one, pow_two]
  have := A.room
  gcongr <;> omega

variable [DecidableEq W] [DecidableEq U] (E : Vertex W U → Vertex W U → Prop) [DecidableRel E]

theorem slots_eq :
    visit A.interior A.ports (fun i j => (A.fa E i j).length + (A.fb E i j).length) = slots A := by
  simp only [Input.fa_length, Input.fb_length, visit_const, slots, transferCells, mul_one]

theorem label_width (i : U ⊕ U) (j : (U ⊕ U) ⊕ Port W) :
    Bareiss.Cost.bits (A.F E i j) ≤ A.labelBits + 2 :=
  Bareiss.Cost.Fits.bits_le (Matching.label_bound _ _ (fun k a b => A.bound k (A.fr a) (A.fc b)) i j)

theorem reverse_width (i : U) (j : U ⊕ Port W) :
    Bareiss.Cost.bits (A.G E i j) ≤ A.labelBits + 2 :=
  Bareiss.Cost.Fits.bits_le (Matching.label_bound _ _ (fun k a b => A.bound k (A.rr a) (A.rc b)) i j)

theorem coefficient_width (i : U) (j : Port W) (k : ℕ) :
    Bareiss.Cost.bits (Dense.get (A.fa E i j) k) ≤ A.bits + 2 ∧
    Bareiss.Cost.bits (Dense.get (A.fb E i j) k) ≤ A.bits + 2 :=
  ⟨(Bareiss.Cost.sized_rep (A.fa_rep E i j) (A.a_small E i j) k).bits_le,
    (Bareiss.Cost.sized_rep (A.fb_rep E i j) (A.b_small E i j) k).bits_le⟩

omit [DecidableEq W] [DecidableEq U] in
theorem labelBits_le {q : ℕ} (hq : 2 ≤ q) (hl : A.L ≤ q) (hn : A.n ≤ q) (hb : A.B ≤ q) :
    Within q 8 A.labelBits := by
  calc
    A.labelBits ≤ q + Matching.exponent q q q * q + q := by
      unfold Input.labelBits Matching.exponent
      gcongr
    _ ≤ q^8 := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hq
      rw [hx]
      unfold Matching.exponent
      ring_nf
      omega

omit [DecidableEq W] [DecidableEq U] in
theorem bits_le {q : ℕ} (hq : 2 ≤ q) (hl : A.L ≤ q) (hn : A.n ≤ q) (hb : A.B ≤ q) :
    Within q 11 A.bits :=
  (Within.linear hl).mul (((labelBits_le A hq hl hn hb).add (Within.linear hl) hq).add
    (Within.linear hl) hq)

/-- These are the hypotheses of the determinant bit-width certificate
for every replacement matrix, including the columns supplied by ports. -/
theorem det_inputs {V P : Type} [DecidableEq V] {n b : ℕ}
    (ρ : Fin n ≃ V) (r : Bool) (M : Transfer.Input V P)
    (h : ∀ i j, |M i j| ≤ 2^b) (i : V) (p : P) :
    let B := ((Transfer.denseSystem r M).submatrix id (Transfer.replace i p)).submatrix ρ ρ
    let C := ((Transfer.system r M).submatrix id (Transfer.replace i p)).submatrix ρ ρ
    (∀ x y, Dense.Rep (B x y) (C x y)) ∧ (∀ x y, Minors.Small (C x y) 1 b) :=
  ⟨fun x y => Transfer.denseSystem_rep r M (ρ x) (Transfer.replace i p (ρ y)),
    fun x y => Transfer.system_small r M h (ρ x) (Transfer.replace i p (ρ y))⟩

/-- Preprocessing for a k by k replacement determinant creates two
coefficient slots per entry (degree zero and one). -/
def detCharge (bird : ℕ → ℕ) (k : ℕ) :=
  k^2 * 2 * (A.labelBits + 2) + bird k

/-- Closure operations, label setup and storage, one replacement
determinant per output entry, and storage of all output coefficients. -/
def indexedCharge (N label : ℕ) (bird : ℕ → ℕ) :=
  Closure.ops (Closure.program N) +
  (labelCells A + 1) * (label + (A.labelBits + 2)) +
  transferCells A * (detCharge A bird (2 * Fintype.card U) + detCharge A bird (Fintype.card U)) +
  slots A * (A.bits + 2)

omit [DecidableEq W] [DecidableEq U] in
theorem indexedCharge_le {q N label : ℕ} {bird : ℕ → ℕ}
    (large : 5 + N + A.L + A.B ≤ q) (hn : A.n ≤ q)
    (hl : Within q 256 label)
    (hd : ∀ k ≤ A.L, bird k ≤ (5 + k + A.labelBits)^24) :
    Within q 264 (indexedCharge A N label bird) := by
  have hq : 2 ≤ q := by omega
  have hlq : A.L ≤ q := by omega
  have hbq : A.B ≤ q := by omega
  have room := A.room
  have h1 : Within q 1 2 := Within.linear hq
  have hL : Within q 2 (A.L^2) := (Within.linear hlq).pow 2
  have hlabel : Within q 3 (labelCells A) := (hL.add hL hq).smaller (labelCells_le A)
  have htrans : Within q 2 (transferCells A) := hL.smaller (transferCells_le A)
  have hslots : Within q 4 (slots A) :=
    htrans.mul ((Within.linear (show 2 * Fintype.card U + 1 ≤ q by omega)).add
      (Within.linear (show Fintype.card U + 1 ≤ q by omega)) hq)
  have hs := labelBits_le A hq hlq hn hbq
  have hw : Within q 9 (A.labelBits + 2) := hs.add h1 hq
  have hbits : Within q 12 (A.bits + 2) := (bits_le A hq hlq hn hbq).add h1 hq
  have hdet (k : ℕ) (hk : k ≤ A.L) : Within q 217 (detCharge A bird k) := by
    have hsize : Within q 9 (5 + k + A.labelBits) :=
      (Within.linear (show 5 + k ≤ q by omega)).add hs hq
    have he : Within q 216 (bird k) := (hsize.pow 24).smaller (hd k hk)
    have hp : Within q 12 (k^2 * 2 * (A.labelBits + 2)) :=
      (((Within.linear (hk.trans hlq)).pow 2).mul h1).mul hw
    exact hp.add he hq
  have hclos : Within q 4 (Closure.ops (Closure.program N)) := by
    rw [Closure.program_ops]
    have hn' : Within q 2 (N^2) := (Within.linear (show N ≤ q by omega)).pow 2
    have he : Within q 2 (8*N+6) := by
      apply ((Within.linear (show N+5 ≤ q by omega)).pow 2).smaller
      nlinarith
    exact he.mul hn'
  have hmat : Within q 261 ((labelCells A + 1) * (label + (A.labelBits + 2))) :=
    (hlabel.succ hq).mul (hl.add hw hq)
  have hrows : Within q 220 (transferCells A *
      (detCharge A bird (2*Fintype.card U) + detCharge A bird (Fintype.card U))) :=
    htrans.mul ((hdet _ (by omega)).add (hdet _ (by omega)) hq)
  exact ((hclos.add hmat hq).add hrows hq).add (hslots.mul hbits) hq

/-- The graph tables and vertex lists, the two label arrays, and both
dense polynomial arrays. Determinant scratch space is charged locally. -/
def storage (N : ℕ) := 8 * (N+1)^2 + labelCells A + slots A

def width (N : ℕ) := storage A N + A.labelBits + A.bits + 2

omit [DecidableEq W] [DecidableEq U] in
theorem addressFits (N : ℕ) : storage A N < 2^(width A N) :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

omit [DecidableEq W] [DecidableEq U] in
theorem storage_le {N q : ℕ} (large : 5 + N + A.L + A.B ≤ q) :
    Within q 7 (storage A N) := by
  have hq : 2 ≤ q := by omega
  have hL : Within q 2 (A.L^2) := (Within.linear (show A.L ≤ q by omega)).pow 2
  have hlabel : Within q 3 (labelCells A) := (hL.add hL hq).smaller (labelCells_le A)
  have htrans : Within q 2 (transferCells A) := hL.smaller (transferCells_le A)
  have room := A.room
  have hslots : Within q 4 (slots A) :=
    htrans.mul ((Within.linear (show 2 * Fintype.card U + 1 ≤ q by omega)).add
      (Within.linear (show Fintype.card U + 1 ≤ q by omega)) hq)
  have h8 : Within q 3 8 := Nat.pow_le_pow_left hq 3
  exact ((h8.mul ((Within.linear (show N+1 ≤ q by omega)).pow 2)).add hlabel hq).add hslots hq

/-- Allow eight scans per indexed operation and per setup slot. The width
covers addressing and signed coefficients throughout these outer tables. -/
def scanCharge (N work : ℕ) :=
  8 * (work + storage A N) * BitWork.scan (storage A N) (width A N)

omit [DecidableEq W] [DecidableEq U] in
theorem scanCharge_le {q N work : ℕ} (large : 5 + N + A.L + A.B ≤ q) (hn : A.n ≤ q)
    (hw : Within q 264 work) : Within q 512 (scanCharge A N work) := by
  have hq : 2 ≤ q := by omega
  have hl : A.L ≤ q := by omega
  have hb : A.B ≤ q := by omega
  have hs := storage_le A large
  have hwd : Within q 13 (width A N) :=
    ((hs.add (labelBits_le A hq hl hn hb) hq).add (bits_le A hq hl hn hb) hq).add
      (Within.linear hq) hq
  have ht : 2 ≤ q^13 := (Within.linear hq).raise (by omega) (by decide : 1 ≤ 13)
  have hscan : Within q 208 (BitWork.scan (storage A N) (width A N)) := by
    have h := BitWork.scan_le ht (hs.raise (by omega) (by decide : 7 ≤ 13)) hwd
    rw [← pow_mul] at h
    exact h
  have h8 : Within q 3 8 := Nat.pow_le_pow_left hq 3
  exact ((h8.mul (hw.add hs hq)).mul hscan).raise (by omega) (by decide)

variable [Fintype H] [DecidableEq H] (G : Instance W H) (hg : Enumerates G)
variable (Z : Finset H) [LinearOrder ↥Z]

theorem graph_size {q : ℕ} (hq : 2 ≤ q) (hw : Fintype.card W ≤ q) (hh : Fintype.card H ≤ q)
    (hb : (ofInstance G hg Z).B ≤ q) :
    5 + dim W H + (ofInstance G hg Z).L + (ofInstance G hg Z).B ≤ q^5 := by
  have hz : Fintype.card ↥Z ≤ Fintype.card H := by
    simpa using Finset.card_le_univ Z
  calc
    _ ≤ 5 + 10*q := by
      have hL : (ofInstance G hg Z).L = 2 * Fintype.card ↥Z + 2 * Fintype.card W := rfl
      unfold dim
      omega
    _ ≤ q^5 := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hq
      rw [hx]
      ring_nf
      omega

/-- The charged instructions compute the entries used by both tabulations. -/
theorem label_certificate (E : Vertex W ↥Z → Vertex W ↥Z → Prop) [DecidableRel E] :
    let A := ofInstance G hg Z
    (∀ i j, ((IsolationCost.label (A.fr i) (A.fc j) (decide (forward E i j))).val : ℤ) =
      A.F E i j ∧ IsolationCost.cost (A.fr i) (A.fc j) (decide (forward E i j)) ≤
        IsolationCost.charge A.L) ∧
    (∀ i j, ((IsolationCost.label (A.rr i) (A.rc j) (decide (reverse E i j))).val : ℤ) =
      A.G E i j ∧ IsolationCost.cost (A.rr i) (A.rc j) (decide (reverse E i j)) ≤
        IsolationCost.charge A.L) := by
  let A := ofInstance G hg Z
  exact ⟨fun i j => ⟨IsolationCost.label_val (forward E) A.fr A.fc i j, IsolationCost.cost_le ..⟩,
    fun i j => ⟨IsolationCost.label_val (reverse E) A.rr A.rc i j, IsolationCost.cost_le ..⟩⟩

def charge :=
  let A := ofInstance G hg Z
  scanCharge A (dim W H) (indexedCharge A (dim W H) (IsolationCost.charge A.L)
    (fun k => Determinant.bitWork k 1 A.labelBits))

theorem charge_le {q : ℕ}
    (large : 5 + dim W H + (ofInstance G hg Z).L + (ofInstance G hg Z).B ≤ q) :
    Within q 512 (charge G hg Z) := by
  let A := ofInstance G hg Z
  change 5 + dim W H + A.L + A.B ≤ q at large
  have hn : A.n ≤ q := (Isolation.count_le A.L).trans (show A.B ≤ q by omega)
  apply scanCharge_le A large hn
  apply indexedCharge_le A large hn
  · exact IsolationCost.charge_le (show 2 + A.L + A.B ≤ q by omega)
  · intro k _
    have he : 4 + k + 1 = 5 + k := by omega
    simpa only [he] using Determinant.bitWork_le k 1 A.labelBits

theorem charge_graph {q : ℕ} (hq : 2 ≤ q) (hw : Fintype.card W ≤ q) (hh : Fintype.card H ≤ q)
    (hb : (ofInstance G hg Z).B ≤ q) : Within q 2560 (charge G hg Z) := by
  have h := charge_le G hg Z (graph_size G hg Z hq hw hh hb)
  rw [Within, ← pow_mul, show (5:ℕ) * 512 = 2560 from rfl] at h
  exact h

end OCT.WeightCost
