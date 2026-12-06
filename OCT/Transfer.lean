import OCT.Matching
import OCT.Network
import OCT.Paths
import OCT.Separation
import OCT.Order

/-! Transfer matrices on the full port sets. They are fixed independently
of the active sources, sinks, canonical separator, and tested subset. -/

namespace OCT.Transfer

open Network Matrix

variable {U P W H : Type} [Fintype U] [DecidableEq U]

/-- The entry pattern and the full row minors needed by the path test. -/
structure Label (E : U → U ⊕ P → Prop) (A : Matrix U (U ⊕ P) ℚ) : Prop where
  entry : ∀ i j, A i j ≠ 0 ↔ E i j
  minor : ∀ c : U ↪ U ⊕ P, (A.submatrix id c).det ≠ 0 ↔
    ∃ σ : Equiv.Perm U, ∀ u, E (σ u) (c u)

theorem fromWeights {L n B : ℕ} {w : Fin n → Fin L → Fin L → ℕ}
    (hu : Matching.Universal w) (hw : ∀ j a b, w j a b ≤ B)
    (E : U → U ⊕ P → Prop) [DecidableRel E] (u : U ↪ Fin L) (v : U ⊕ P ↪ Fin L) :
    Label E ((Matching.label E (fun j a b => w j (u a) (v b)) L B).map
      (Int.castRingHom ℚ)) :=
  ⟨fun i j => hu.label_ne_zero_map hw E u v i j ℚ,
    fun c => hu.label_det_map hw E u v (.refl U) c ℚ⟩

theorem Label.invertible {E : U → U ⊕ P → Prop} {A : Matrix U (U ⊕ P) ℚ}
    (h : Label E A) (diag : ∀ u, E u (.inl u)) :
    (A.submatrix id Sum.inl).det ≠ 0 :=
  (h.minor .inl).mpr ⟨.refl _, diag⟩

theorem Label.independent [Fintype P] {E : U → U ⊕ P → Prop}
    {A : Matrix U (U ⊕ P) ℚ} (h : Label E A) (diag : ∀ u, E u (.inl u))
    (X : Finset U) (Q : Finset P) :
    LinearIndependent ℚ ((Paths.transfer A).submatrix (↑) (↑) : Matrix X Q ℚ).row ↔
      ∀ Y, Network.Blocked E X Q Y → X.card ≤ Y.card :=
  (Paths.transfer_independent_iff_matchable A E diag h.minor X Q).trans
    (Paths.matchable_iff_le_blocker diag)

theorem C_eq_map : RatFunc.C = algebraMap ℚ (RatFunc ℚ) :=
  Subsingleton.elim _ _

variable [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
variable {E : Vertex W H → Vertex W H → Prop}
variable {K : Finset W} {c : W → Bool} {D : Finset H}

abbrev ForwardMatrix (W H : Type) := Matrix (H ⊕ H) ((H ⊕ H) ⊕ Port W) ℚ
abbrev ReverseMatrix (W H : Type) := Matrix H (H ⊕ Port W) ℚ

noncomputable def copies (F : ForwardMatrix W H) (i : H) : Port W → RatFunc ℚ :=
  algebraMap ℚ (RatFunc ℚ) ∘ Paths.transfer F (.inr i)

noncomputable def originals (G : ReverseMatrix W H) : Matrix H (Port W) (RatFunc ℚ) :=
  Paths.transfer (Paths.rationalSystem G)

/-- For any canonical separator of the network, every subset can be
distinguished using the same two transfers. -/
theorem tests {F : ForwardMatrix W H} {G : ReverseMatrix W H}
    (hF : Label (Network.forward E) F) (hG : Label (Network.reverse E) G)
    (s : Shape E) (can : Canonical E K c D) :
    ∀ Y ⊆ D, ∃ p q : Port W → RatFunc ℚ,
      (∀ i ∈ Y, atZero ((copies F i ⬝ᵥ p) * (originals G i ⬝ᵥ q)) = 1) ∧
      (∀ i ∉ Y, atZero ((copies F i ⬝ᵥ p) * (originals G i ⬝ᵥ q)) < 1) := by
  let R := reachable E K c D
  let P := sources K c
  let Q := sinks K c
  have hfor (X : Finset (H ⊕ H)) := hF.independent (fun _ => .inl rfl) X P
  have hrev := (hG.independent (fun _ => .inl rfl) D Q).mpr (can.reverse s)
  have hGdet := hG.invertible (fun _ => .inl rfl)
  obtain ⟨hdet, hi⟩ := Paths.rational_independent G hGdet D Q hrev
  let M := Paths.rationalSystem G
  let d := fun i => RatFunc.C (G i (.inl i))
  let A : Matrix H H (RatFunc ℚ) := fun i j =>
    RatFunc.C (if i = j then 0 else -G i (.inl j))
  have hm : diagonal d - (RatFunc.X : RatFunc ℚ) • A = M.submatrix id Sum.inl := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [M, d, A, h]
  apply Separation.lift_tests atZero D (Paths.transfer F) (originals G)
  refine Separation.separate atZero D R P Q (Paths.transfer F) (originals G)
    ((hfor _).mpr (can.forward s)) (fun _ hx => (hfor _).mpr (can.forward_extra s hx))
    ?_ hi d RatFunc.X A (M.submatrix id Sum.inr) atZero_X ?_ ?_ ?_ ?_ ?_
  · intro i hx hr hind
    obtain ⟨Y, hy, hlt⟩ := forward_blocked hx hr
    exact hlt.not_ge ((hfor _).mp hind Y hy)
  · intro i _
    simp only [d, C_eq_map]
    exact atZero_const (G i (.inl i)) ((hG.entry i (.inl i)).mpr (.inl rfl))
  · intro i _ j
    have hc (r : ℚ) : atZero (RatFunc.C r) ≤ 1 := by
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · rw [C_eq_map, atZero_const _ hr]
    exact hc (if i = j then 0 else -G i (.inl j))
  · intro i hi j hj hx
    have hz : G i (.inl j) = 0 := by
      by_contra hn
      rcases (hG.entry _ _).mp hn with he | he
      · exact hj ((Sum.inl.inj he).symm ▸ hi)
      · exact hj (reachable_step hi he hx)
    simp [A, hz]
  · intro i hi j hj
    have hz : G i (.inr j) = 0 := by
      by_contra hn
      rcases (hG.entry _ _).mp hn with he | he
      · cases he
      · exact can.cut.no_sink hi hj he
    simp [M, hz]
  · rw [hm]
    change M.submatrix id Sum.inl * ((M.submatrix id Sum.inl)⁻¹ * M.submatrix id Sum.inr) = _
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

end OCT.Transfer
