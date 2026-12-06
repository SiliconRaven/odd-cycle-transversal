import IOCT.Basic

namespace IOCT

private theorem triangle :
    ∀ a b d : Option Bool, a ≠ none → a ≠ b → a ≠ d → b ≠ d → b = none ∨ d = none := by
  decide

/-- More triangles than rare vertices force their common anchor to be rare
if their remaining vertices are disjoint across triangles. -/
theorem anchor_of_triangles {V : Type} [Fintype V] {c : V → Option Bool}
    {z : V} {m : ℕ} (pad : Fin m → Bool → V)
    (disj : ∀ i j a b, pad i a = pad j b → i = j)
    (incident : ∀ i b, c z ≠ c (pad i b))
    (pairs : ∀ i, c (pad i false) ≠ c (pad i true))
    (hk : (rare c).card < m) : c z = none := by
  by_contra hn
  have hp (i : Fin m) : ∃ b, c (pad i b) = none := by
    rcases triangle _ _ _ hn (incident i false) (incident i true) (pairs i) with h₀ | h₁
    · exact ⟨false,h₀⟩
    · exact ⟨true,h₁⟩
  choose b hb using hp
  let f (i : Fin m) : ↥(rare c) :=
    ⟨pad i (b i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb i⟩⟩
  have inj : Function.Injective f := fun _ _ e => disj _ _ _ _ (congrArg Subtype.val e)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  omega

end IOCT
