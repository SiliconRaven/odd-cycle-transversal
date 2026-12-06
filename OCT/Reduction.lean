import OCT.CNF
import OCT.Torso
import OCT.Transfer
import OCT.Regions
import OCT.Rates

/-! Composition of §§2–7. The output depends only on the matrices of
the full port universes, never on a retained set, its colors, or a cut. -/
namespace OCT.Reduction

open Finset Network Regions
variable {W H : Type} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]

def maxRegions (m b : ℕ) := (∑ j ∈ range (b+1), Dimension.d m j) + 2^b * Dimension.d m b

structure Valid (G : Instance W H) (k b : ℕ) (C : Family H) : Prop where
  correct : solves G k ↔ ∃ J ∈ C, CNF.Restricted G J k
  size : ∀ J ∈ C, J.card * b ≤ 101*(k+1)^2
  count : C.card ≤ maxRegions (k+1) b

def lift (Z : Finset H) (m b : ℕ) (L : ℕ → Family ↥Z) :=
  (build m b L).image (Torso.liftSet Z)

theorem of_layers (G : Instance W H) (hg : Enumerates G) {k b : ℕ}
    (hm : Fintype.card W = k+1) (hb : 0 < b) (hbm : b ≤ k+1)
    {Z : Finset H} (hc : Torso.CutCover (original G) Z)
    (L : ℕ → Family ↥Z)
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card = j)
    (cnt : ∀ j ≤ b, (L j).card ≤ Dimension.d (k+1) j)
    (listed : ∀ K c D, Canonical (Torso.net (original G) Z) K c D →
      ∀ j ≤ b, ∀ Y ⊆ D, Y.card = j → Y ∈ L j) :
    Valid G k b (lift Z (k+1) b L) := by
  obtain ⟨covers, sizes, count⟩ := build_spec _ _ L hb hbm size cnt
  refine ⟨⟨?_, ?_⟩, ?_, card_image_le.trans count⟩
  · intro yes
    obtain ⟨K, c, D, hK, can, hD, ext⟩ := Torso.canonical G hg hm hc yes
    obtain ⟨J, hJ, sub⟩ := covers D (listed K c D can)
    refine ⟨Torso.liftSet Z J, mem_image.mpr ⟨J, hJ, rfl⟩, ?_⟩
    have budget : Fintype.card W - K.card + (Torso.liftSet Z D).card ≤ k := by
      rw [Torso.card_liftSet]
      have := card_le_univ K
      omega
    exact restricted G hg hK.success.1 ext budget (Torso.liftSet_mono sub)
  · rintro ⟨_, _, d, c, x, t, h, hi, ho, he, _⟩
    exact ⟨d, c, x, t, h, hi, ho, he⟩
  · intro J hJ
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hJ
    simpa using sizes D hd

theorem port_rows (j : ℕ) :
    Fintype.card (Shadow.Row (Port W) (Port W) j) = Dimension.d (Fintype.card W) j := by
  rw [Shadow.row_count]
  simp [Port, Dimension.d, pow_two, mul_comm]

variable {Z : Finset H} [LinearOrder ↥Z]

theorem of_tests (G : Instance W H) (hg : Enumerates G) {k b : ℕ}
    (hm : Fintype.card W = k+1) (hb : 0 < b) (hbm : b ≤ k+1)
    (hc : Torso.CutCover (original G) Z)
    (scan : Shadow.Scan ↥Z (Port W) (Port W)) (a t : ↥Z → Port W → RatFunc ℚ)
    (tests : ∀ K c D, Canonical (Torso.net (original G) Z) K c D →
      Shadow.Separates atZero a t D) :
    Valid G k b (lift Z (k+1) b (Shadow.layer scan atZero a t)) := by
  apply of_layers G hg hm hb hbm hc
  · exact fun j _ => (Shadow.layer_spec scan atZero a t j).2.1
  · intro j _
    rw [← hm, ← port_rows]
    exact (Shadow.layer_spec scan atZero a t j).1
  · exact fun K c D can j _ => (Shadow.layer_spec scan atZero a t j).2.2 D (tests K c D can)

/-- The two universal matching labels suffice to decide every original
compression instance via a bounded number of bounded-size regions. -/
theorem from_labels (G : Instance W H) (hg : Enumerates G) {k b : ℕ}
    (hm : Fintype.card W = k+1) (hb : 0 < b) (hbm : b ≤ k+1)
    (hc : Torso.CutCover (original G) Z)
    (scan : Shadow.Scan ↥Z (Port W) (Port W))
    {F : Transfer.ForwardMatrix W ↥Z} {B : Transfer.ReverseMatrix W ↥Z}
    (hF : Transfer.Label (forward (Torso.net (original G) Z)) F)
    (hB : Transfer.Label (reverse (Torso.net (original G) Z)) B) :
    Valid G k b (lift Z (k+1) b
      (Shadow.layer scan atZero (Transfer.copies F) (Transfer.originals B))) :=
  of_tests G hg hm hb hbm hc scan _ _ fun _ _ _ can =>
    Transfer.tests hF hB (Torso.shape (original_shape G)) can

omit [Fintype H] [DecidableEq W] [DecidableEq H] in
theorem Valid.padded {G : Instance W H} {i k : ℕ} {C : Family H}
    (h : Valid G k (Rates.block (k+1) i) C) (hm : Fintype.card W = k+1)
    {J : Finset H} (hj : J ∈ C) :
    23*(Fintype.card W + J.card) ≤ Rates.padded (23*102) (k+1) i := by
  apply Rates.padding (by omega)
  have hh := h.size J hj
  have le := (Rates.block_bounds (i := i) (by omega : 0 < k+1)).2.1
  have hs := Nat.mul_le_mul_left (k+1) le
  rw [hm]
  nlinarith only [hh, hs]

end OCT.Reduction
