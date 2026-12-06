import OCT.TapeRegions
import OCT.TapeRegion
import OCT.TapeRouting
import OCT.Reduction

/-! Lift a cover from the ordered torso to the input graph. -/
namespace OCT.Stack

open Network
namespace Routing

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) (hg : Enumerates G) (Z : Finset H)

def raise (J : Finset (Fin (Fintype.card ↥Z))) : Finset H :=
  Torso.liftSet Z (J.map (input G hg Z).interior.toEmbedding)

@[simp] theorem card_raise (J : Finset (Fin (Fintype.card ↥Z))) :
    (raise G hg Z J).card = J.card := by simp [raise]

theorem mem_raise (J : Finset (Fin (Fintype.card ↥Z))) (i : Fin (Fintype.card H)) :
    Parts.interiorEnum G hg i ∈ raise G hg Z J ↔
      unary i.val ∈ (J.sort (· ≤ ·)).map (fun j => unary (posOf G hg Z j).val) := by
  simp only [raise, Torso.liftSet, Finset.mem_map, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, e⟩
    have h : posOf G hg Z j = i := (Parts.interiorEnum G hg).symm_apply_eq.mpr e
    exact ⟨j, hj, by rw [h]⟩
  · rintro ⟨j, hj, e⟩
    have h : posOf G hg Z j = i := Fin.ext (by simpa [unary] using congrArg List.length e)
    exact ⟨_, ⟨j, hj, rfl⟩, (Parts.interiorEnum G hg).symm_apply_eq.mp h⟩

def raised (k b : ℕ) (L : ℕ → List (Finset (Fin (Fintype.card ↥Z)))) :=
  (regionList (k+1) b L).map (raise G hg Z)

theorem raised_valid {k b : ℕ} (hm : Fintype.card W = k+1) (hb : 0 < b) (hbm : b ≤ k+1)
    (cover : Torso.CutCover (original G) Z)
    (L : ℕ → List (Finset (Fin (Fintype.card ↥Z))))
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card = j)
    (cnt : ∀ j ≤ b, (L j).length ≤ Dimension.d (k+1) j)
    (listed : ∀ K c D, Canonical (Torso.net (original G) Z) K c D →
      ∀ j ≤ b, ∀ Y ⊆ D.map (input G hg Z).interior.symm.toEmbedding, Y.card = j → Y ∈ L j) :
    Reduction.Valid G k b (raised G hg Z k b L).toFinset := by
  let rows := fun i => (L i).toFinset
  have eq : (raised G hg Z k b L).toFinset =
      (Regions.build (k+1) b rows).image (raise G hg Z) := by
    rw [← regionList_spec]
    ext; simp [raised]
  rw [eq]
  obtain ⟨all, sizes, number⟩ := Regions.build_spec _ _ rows hb hbm
    (by simpa [rows] using size)
    (fun j hj => (List.toFinset_card_le _).trans (cnt j hj))
  refine ⟨⟨?_, ?_⟩, ?_, Finset.card_image_le.trans number⟩
  · intro yes
    obtain ⟨K, c, D, hK, can, hD, ext⟩ := Torso.canonical G hg hm cover yes
    let e := (input G hg Z).interior
    obtain ⟨J, hJ, sub⟩ := all (D.map e.symm.toEmbedding) (by simpa [rows] using listed K c D can)
    refine ⟨raise G hg Z J, Finset.mem_image.mpr ⟨J, hJ, rfl⟩, ?_⟩
    have budget : Fintype.card W - K.card + (Torso.liftSet Z D).card ≤ k := by
      rw [Torso.card_liftSet]
      have := Finset.card_le_univ K
      omega
    apply Network.restricted G hg hK.success.1 ext budget
    apply Torso.liftSet_mono
    intro v hv
    exact Finset.mem_map.mpr ⟨e.symm v, sub (Finset.mem_map.mpr ⟨v, hv, rfl⟩), e.apply_symm_apply v⟩
  · rintro ⟨_, _, d, c, x, t, h, hi, ho, he, _⟩
    exact ⟨d, c, x, t, h, hi, ho, he⟩
  · intro J hJ
    obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp hJ
    simpa using sizes D hd

end Routing

variable {X : Type} {src : X → Bits}

/-- Scan the position table to translate selected torso indices to interior indices. -/
private theorem raiseMask {d : X → Routing} {J : (x : X) → Finset (Fin (d x).u)}
    (code : Poly src (fun x => (d x).code)) (selected : Poly src (fun x => mask (J x))) :
    Poly src (fun x => List.ofFn (fun i : Fin (d x).h =>
      decide (unary i.val ∈ ((J x).sort (· ≤ ·)).map (fun j => unary ((d x).pos j).val)))) := by
  let items := fun x => (J x).sort (· ≤ ·)
  let label := fun x j => unary ((d x).pos j).val
  have pos : Poly src (fun x => words ((items x).map (label x))) := by
    apply selected.maskList.mapRecords (f := label)
    have h := Poly.refl (fun z : Record items => pack (src z.1) (unary z.2.val.val))
    have indices := h.left.trans (code.right.right.left.reindex (fun z : Record items => z.1))
    exact indices.getEntry (i := fun z => z.2.val) h.right
  apply code.left.tabulate
  exact Poly.index.memWord pos.underIndex

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).outside] [∀ x, DecidableRel (G x).cross]
  (hg : ∀ x, Enumerates (G x)) (Z : (x : X) → Finset (H x))

theorem Poly.raiseFamily {l : (x : X) → List (Finset (Fin (Fintype.card ↥(Z x))))}
    (code : Poly src (fun x => (Routing.ofInstance (G x) (hg x) (Z x)).code))
    (hl : Poly src (fun x => family (l x))) :
    Poly src (fun x => words (((l x).map (Routing.raise (G x) (hg x) (Z x))).map
      (Region.mask (G x) (hg x)))) := by
  simp only [List.map_map, Function.comp_def]
  apply hl.mapRecords
  let h := Poly.refl (fun z : Record l => pack (src z.1) (mask z.2.val))
  have positions := h.left.trans (code.reindex (fun z : Record l => z.1))
  have out := raiseMask (J := fun z => z.2.val) positions h.right
  apply out.congr (fun _ => rfl)
  intro z
  simp only [Routing.ofInstance, Region.mask, Routing.mem_raise]
  rfl

end OCT.Stack
