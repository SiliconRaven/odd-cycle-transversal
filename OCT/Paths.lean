import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Determinants of transfer matrices and their interpretation by bipartite matching. -/

namespace OCT.Paths

open Matrix

variable {U P K : Type*} [Fintype U] [DecidableEq U] [Field K]

/-- Full row rank can be witnessed by a minor using distinct columns. -/
theorem independent_iff_minor [Fintype P] (A : Matrix U P K) :
    LinearIndependent K A.row ↔ ∃ f : U ↪ P, (A.submatrix id f).det ≠ 0 := by
  classical
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_row]
  constructor
  · intro h
    obtain ⟨ι, g, hg, hs, hi⟩ := exists_linearIndependent' K A.col
    let : Fintype ι := Fintype.ofInjective g hg
    have hc : Fintype.card ι = A.rank := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs,
        finrank_span_range_col]
    let e : U ≃ ι := Fintype.equivOfCardEq (h.trans hc.symm)
    refine ⟨⟨g ∘ e, hg.comp e.injective⟩, ?_⟩
    rw [← nonsingular_iff_det_ne_zero, ← linearIndependent_col_iff]
    exact hi.comp e e.injective
  · rintro ⟨f, hf⟩
    exact le_antisymm ((rank_of_det_ne_zero hf) ▸ A.rank_submatrix_le id f)
      A.rank_le_card_height

/-- Columns outside the target set retain their positions. A target column
is replaced by its assigned active port column. -/
def replacement (X : Finset U) (Q : Finset P) (f : ↥X ↪ ↥Q) : U ↪ U ⊕ P where
  toFun u := if h : u ∈ X then .inr (f ⟨u, h⟩).val else .inl u
  inj' := by
    intro u v h
    dsimp only at h
    split at h <;> split at h
    · exact congrArg Subtype.val (f.injective (Subtype.ext (Sum.inr.inj h)))
    · contradiction
    · contradiction
    · exact Sum.inl.inj h

omit [Fintype U] in
@[simp] theorem replacement_mem {X : Finset U} {Q : Finset P} (f : ↥X ↪ ↥Q)
    {u : U} (h : u ∈ X) : replacement X Q f u = .inr (f ⟨u, h⟩).val :=
  dite_eq_left h

omit [Fintype U] in
@[simp] theorem replacement_not_mem {X : Finset U} {Q : Finset P} (f : ↥X ↪ ↥Q)
    {u : U} (h : u ∉ X) : replacement X Q f u = .inl u :=
  dite_eq_right h

def Matchable (E : U → U ⊕ P → Prop) (X : Finset U) (Q : Finset P) : Prop :=
  ∃ f : ↥X ↪ ↥Q, ∃ σ : Equiv.Perm U, ∀ u, E (σ u) (replacement X Q f u)

noncomputable def transfer (A : Matrix U (U ⊕ P) K) : Matrix U P K :=
  (A.submatrix id Sum.inl)⁻¹ * A.submatrix id Sum.inr

/-- The determinant identity has no sign because the replacement columns
are ordered by the target to which they are assigned. -/
theorem det_replacement (A : Matrix U (U ⊕ P) K)
    (hA : (A.submatrix id Sum.inl).det ≠ 0)
    (X : Finset U) (Q : Finset P) (f : ↥X ↪ ↥Q) :
    (A.submatrix id (replacement X Q f)).det =
      (A.submatrix id Sum.inl).det *
        ((transfer A).submatrix Subtype.val (fun x : ↥X => (f x).val) : Matrix X X K).det := by
  let M := A.submatrix id Sum.inl
  let C := A.submatrix id (replacement X Q f)
  let N := M⁻¹ * C
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hA
  have hC : C = M * N := by
    rw [show N = M⁻¹ * C from rfl, ← Matrix.mul_assoc, mul_nonsing_inv M hu, Matrix.one_mul]
  have hn (i j : U) (h : j ∉ X) : N i j = (1 : Matrix U U K) i j := by
    rw [← nonsing_inv_mul M hu]
    simp [N, C, M, Matrix.mul_apply, h]
  have hp : Nᵀ = Matrix.of (X.piecewise Nᵀ.row (1 : Matrix U U K).row) := by
    ext i j
    by_cases h : i ∈ X
    · simp [Finset.piecewise, h]
    · simp [Finset.piecewise, h, hn j i h, Matrix.one_apply, eq_comm]
  have hx : (N.submatrix Subtype.val Subtype.val : Matrix X X K) =
      (transfer A).submatrix Subtype.val (fun x : ↥X => (f x).val) := by
    ext i j
    simp [N, C, M, transfer, Matrix.mul_apply]
  change C.det = M.det * _
  rw [hC, det_mul, ← det_transpose N, hp, det_piecewise_one_eq_submatrix_det,
    ← transpose_submatrix, det_transpose, hx]

theorem transfer_independent_iff (A : Matrix U (U ⊕ P) K)
    (hA : (A.submatrix id Sum.inl).det ≠ 0) (X : Finset U) (Q : Finset P) :
    LinearIndependent K ((transfer A).submatrix (↑) (↑) : Matrix X Q K).row ↔
      ∃ f : ↥X ↪ ↥Q, (A.submatrix id (replacement X Q f)).det ≠ 0 := by
  rw [independent_iff_minor]
  apply exists_congr
  intro f
  rw [det_replacement A hA, mul_ne_zero_iff, and_iff_right hA]
  rfl

theorem transfer_independent_iff_matchable (A : Matrix U (U ⊕ P) K)
    (E : U → U ⊕ P → Prop) (hdiag : ∀ u, E u (.inl u))
    (hlabel : ∀ c : U ↪ U ⊕ P, (A.submatrix id c).det ≠ 0 ↔
      ∃ σ : Equiv.Perm U, ∀ u, E (σ u) (c u))
    (X : Finset U) (Q : Finset P) :
    LinearIndependent K ((transfer A).submatrix (↑) (↑) : Matrix X Q K).row ↔
      Matchable E X Q := by
  have hA : (A.submatrix id Sum.inl).det ≠ 0 :=
    (hlabel Function.Embedding.inl).mpr ⟨Equiv.refl _, hdiag⟩
  rw [transfer_independent_iff A hA]
  exact exists_congr fun f => hlabel (replacement X Q f)

/-- Lift full rank through a specialization without ever evaluating the
inverse. The determinants of the system and replacement matrices suffice. -/
theorem transfer_independent_lift {R L : Type*} [CommRing R] [Field L]
    (A : Matrix U (U ⊕ P) R) (e : R →+* K) (g : R →+* L) (hg : Function.Injective g)
    (X : Finset U) (Q : Finset P)
    (hA : ((A.map e).submatrix id Sum.inl).det ≠ 0)
    (hi : LinearIndependent K ((transfer (A.map e)).submatrix (↑) (↑) : Matrix X Q K).row) :
    ((A.map g).submatrix id Sum.inl).det ≠ 0 ∧
      LinearIndependent L ((transfer (A.map g)).submatrix (↑) (↑) : Matrix X Q L).row := by
  have hd (c : U → U ⊕ P) (h : ((A.map e).submatrix id c).det ≠ 0) :
      ((A.map g).submatrix id c).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix] at h ⊢
    intro hzero
    have : (A.submatrix id c).det = 0 := hg (hzero.trans (map_zero g).symm)
    exact h (by rw [this, map_zero])
  obtain ⟨f, hf⟩ := (transfer_independent_iff _ hA X Q).mp hi
  exact ⟨hd _ hA, (transfer_independent_iff _ (hd _ hA) X Q).mpr ⟨f, hd _ hf⟩⟩

/-- Put the variable on each off-diagonal internal label. -/
noncomputable def pencil (A : Matrix U (U ⊕ P) ℚ) : Matrix U (U ⊕ P) (Polynomial ℚ) :=
  fun i j => match j with
    | .inl u => (if i = u then 1 else Polynomial.X) * Polynomial.C (A i (.inl u))
    | .inr p => Polynomial.C (A i (.inr p))

noncomputable def rationalSystem (A : Matrix U (U ⊕ P) ℚ) : Matrix U (U ⊕ P) (RatFunc ℚ) :=
  (pencil A).map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

omit [Fintype U] in
@[simp] theorem rationalSystem_inl (A : Matrix U (U ⊕ P) ℚ) (i j : U) :
    rationalSystem A i (.inl j) =
      (if i = j then 1 else RatFunc.X) * RatFunc.C (A i (.inl j)) := by
  by_cases h : i = j <;> simp [rationalSystem, pencil, h, -Polynomial.X_mul_C]

omit [Fintype U] in
@[simp] theorem rationalSystem_inr (A : Matrix U (U ⊕ P) ℚ) (i : U) (p : P) :
    rationalSystem A i (.inr p) = RatFunc.C (A i (.inr p)) := by
  simp [rationalSystem, pencil]

theorem rational_independent (A : Matrix U (U ⊕ P) ℚ)
    (hA : (A.submatrix id Sum.inl).det ≠ 0) (X : Finset U) (Q : Finset P)
    (hi : LinearIndependent ℚ ((transfer A).submatrix (↑) (↑) : Matrix X Q ℚ).row) :
    ((rationalSystem A).submatrix id Sum.inl).det ≠ 0 ∧
      LinearIndependent (RatFunc ℚ)
        ((transfer (rationalSystem A)).submatrix (↑) (↑) : Matrix X Q (RatFunc ℚ)).row := by
  have he : (pencil A).map (Polynomial.evalRingHom 1) = A := by
    ext i (u | p)
    · by_cases h : i = u <;> simp [pencil, h]
    · simp [pencil]
  exact transfer_independent_lift (pencil A) (Polynomial.evalRingHom 1)
    (algebraMap _ _) (RatFunc.algebraMap_injective ℚ) X Q (by rwa [he]) (by rwa [he])

/-! A cut characterization. A certificate lists a source side closed under
surviving arcs. Ports and targets may themselves be deleted. -/

abbrev Blocked (E : U → U ⊕ P → Prop) (X : Finset U) (Q : Finset P)
    (Y : Finset (U ⊕ P)) : Prop :=
  ∃ R : U ⊕ P → Prop, (∀ p ∈ Q, Sum.inr p ∉ Y → R (.inr p)) ∧
    (∀ u v, E v u → R u → Sum.inl v ∉ Y → R (.inl v)) ∧
    (∀ x ∈ X, ¬ R (.inl x))

variable {E : U → U ⊕ P → Prop} {X : Finset U} {Q : Finset P}

/-- Among the non-source-side rows, each surviving row uses a distinct
non-target predecessor on that side or a deleted port. -/
theorem Matchable.le_blocker (hm : Matchable E X Q) {Y : Finset (U ⊕ P)}
    (hb : Blocked E X Q Y) : X.card ≤ Y.card := by
  classical
  obtain ⟨f, σ, hσ⟩ := hm
  obtain ⟨R, hp, he, hx⟩ := hb
  let S := Finset.univ.filter (fun u : U => ¬ R (.inl u))
  have hX : X ⊆ S := by simpa [S, Finset.subset_iff] using hx
  let g := σ.symm.toEmbedding.trans (replacement X Q f)
  have hsubset : ((S \ Y.toLeft).map g) ⊆ (S \ X).disjSum Y.toRight := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hc
    simp only [Finset.mem_sdiff, Finset.mem_toLeft, S, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv
    have hg : E v (g v) := by simpa [g] using hσ (σ.symm v)
    have hn : ¬ R (g v) := fun h => hv.1 (he _ v hg h hv.2)
    by_cases h : σ.symm v ∈ X
    · have hp' := hp (f ⟨_, h⟩).val (f ⟨_, h⟩).prop
      simp [g, h] at hn ⊢
      exact Classical.byContradiction fun hh => hn (hp' hh)
    · simpa [g, h, S] using hn
  have hh := Finset.card_le_card hsubset
  rw [Finset.card_map, Finset.card_disjSum, Finset.card_sdiff_of_subset hX] at hh
  have h₁ := Finset.card_le_card hX
  have h₂ := Finset.card_sdiff_add_card_inter S Y.toLeft
  have h₃ := Finset.card_le_card (Finset.inter_subset_right : S ∩ Y.toLeft ⊆ Y.toLeft)
  have h₄ := Y.card_toLeft_add_card_toRight
  omega

/-- Square Hall instance. Each dummy port row consumes either its own
column (unused port) or a target column (used port). -/
private def augmented (E : U → U ⊕ P → Prop) (X : Finset U) (Q : Finset P) :
    U ⊕ P → U ⊕ P → Prop
  | .inl v, .inl u => u ∉ X ∧ E v (.inl u)
  | .inl v, .inr p => p ∈ Q ∧ E v (.inr p)
  | .inr _, .inl u => u ∈ X
  | .inr p, .inr q => p = q

variable [Fintype P]

private theorem augmented_matching (hdiag : ∀ u, E u (.inl u))
    (hb : ∀ Y, Blocked E X Q Y → X.card ≤ Y.card) :
    ∃ τ : Equiv.Perm (U ⊕ P), ∀ u, augmented E X Q u (τ u) := by
  classical
  let r := augmented E X Q
  suffices h : ∃ f, Function.Injective f ∧ ∀ u, r u (f u) by
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, hr⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
  intro A
  let N := Finset.univ.filter fun c => ∃ a ∈ A, r a c
  change A.card ≤ N.card
  have hn {a c} (ha : a ∈ A) (hc : r a c) : c ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hc⟩
  by_cases h : A.toRight.Nonempty
  · obtain ⟨p, hp⟩ := h
    apply Finset.card_le_card
    rintro (v | q) ha
    · by_cases hx : v ∈ X
      · exact hn (Finset.mem_toRight.mp hp) hx
      · exact hn ha ⟨hx, hdiag v⟩
    · exact hn ha rfl
  let S := A.toLeft
  have hA : S.card = A.card := by
    simpa [S, Finset.not_nonempty_iff_eq_empty.mp h] using A.card_toLeft_add_card_toRight
  have hsub : S \ X ⊆ N.toLeft := by
    intro u hu
    obtain ⟨hs, hx⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_toLeft.mpr (hn (Finset.mem_toLeft.mp hs) ⟨hx, hdiag u⟩)
  -- Block entrance into S at its external predecessors and delete targets outside S.
  let Y := ((X \ S) ∪ (N.toLeft \ S)).disjSum N.toRight
  have hy : Blocked E X Q Y := by
    refine ⟨Sum.elim (fun u => u ∉ S ∧ Sum.inl u ∉ Y)
      (fun p => p ∈ Q ∧ Sum.inr p ∉ Y), fun _ hq hy => ⟨hq, hy⟩, ?_, ?_⟩
    · intro c v he hc hv
      refine ⟨?_, hv⟩
      intro hs
      have ha : Sum.inl v ∈ A := Finset.mem_toLeft.mp hs
      rcases c with u | p
      · have hx : u ∉ X := fun hx => hc.2 (by simp [Y, hx, hc.1])
        have hu : Sum.inl u ∈ N := hn ha ⟨hx, he⟩
        exact hc.2 (by simp [Y, hu, hc.1])
      · have hp : Sum.inr p ∈ N := hn ha ⟨hc.1, he⟩
        exact hc.2 (by simpa [Y] using hp)
    · intro x hx hr
      exact hr.2 (by simp [Y, hx, hr.1])
  have h₁ := hb _ hy
  simp only [Y, Finset.card_disjSum] at h₁
  have h₂ := Finset.card_union_le (X \ S) (N.toLeft \ S)
  have h₃ := Finset.card_sdiff_add_card_inter N.toLeft S
  have h₄ := Finset.card_sdiff_add_card_inter X S
  have h₅ := Finset.card_sdiff_add_card_inter S X
  rw [Finset.inter_comm S X] at h₅
  have h₆ := Finset.card_le_card (Finset.subset_inter hsub Finset.sdiff_subset)
  have h₇ := N.card_toLeft_add_card_toRight
  omega

/-- Hall proves the cut criterion directly, including unit capacity at both ends. -/
theorem matchable_iff_le_blocker (hdiag : ∀ u, E u (.inl u)) :
    Matchable E X Q ↔ ∀ Y, Blocked E X Q Y → X.card ≤ Y.card := by
  refine ⟨fun h _ => h.le_blocker, fun hb => ?_⟩
  obtain ⟨τ, hτ⟩ := augmented_matching hdiag hb
  -- A target column is used by a dummy row. Its own port column
  -- is therefore used by an internal row and the port must be active.
  have hport (x : ↥X) : ∃ p : ↥Q, τ (.inr p.val) = .inl x.val := by
    obtain ⟨(u | p), hu⟩ := τ.surjective (.inl x.val)
    · have hh := hτ (.inl u)
      rw [hu] at hh
      exact (hh.1 x.prop).elim
    obtain ⟨(v | q), hv⟩ := τ.surjective (.inr p)
    · have hh := hτ (.inl v)
      rw [hv] at hh
      exact ⟨⟨p, hh.1⟩, hu⟩
    · have hh := hτ (.inr q)
      rw [hv] at hh
      change q = p at hh
      rw [hh, hu] at hv
      contradiction
  choose p hp using hport
  let f : ↥X ↪ ↥Q := ⟨p, by
    intro x y h
    apply Subtype.ext
    exact Sum.inl.inj ((hp x).symm.trans (h ▸ hp y))⟩
  have hnext (u : U) : ∃ v : U, τ (.inl v) = replacement X Q f u := by
    obtain ⟨(v | q), hv⟩ := τ.surjective (replacement X Q f u)
    · exact ⟨v, hv⟩
    have hh := hτ (.inr q)
    rw [hv] at hh
    by_cases h : u ∈ X
    · rw [replacement_mem f h] at hh hv
      change q = (p ⟨u, h⟩).val at hh
      rw [hh, hp] at hv
      contradiction
    · rw [replacement_not_mem f h] at hh
      exact (h hh).elim
  choose next hnext using hnext
  have hi : Function.Injective next := by
    intro u v h
    apply (replacement X Q f).injective
    rw [← hnext, ← hnext, h]
  refine ⟨f, Equiv.ofBijective next ⟨hi, Finite.surjective_of_injective hi⟩, ?_⟩
  intro u
  change E (next u) (replacement X Q f u)
  have hh := hτ (.inl (next u))
  rw [hnext] at hh
  generalize replacement X Q f u = c at hh ⊢
  cases c <;> exact hh.2

end OCT.Paths

