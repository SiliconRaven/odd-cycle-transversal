import IOCT.Cut

/-!
# Protected vertices in a pinned separator instance

Give each protected vertex `k` extra false twins. Every feasible separator
then leaves at least one representative of each protected vertex alive.
-/

namespace IOCT.Pinned

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Copies (Q : Finset V) (k : ℕ) := V ⊕ (↥Q × Fin k)

def project {Q : Finset V} {k : ℕ} : Copies Q k → V
  | .inl v => v
  | .inr (v, _) => v.val

def expand (G : SimpleGraph V) (Q : Finset V) (k : ℕ) : SimpleGraph (Copies Q k) :=
  G.comap project

omit [DecidableEq V] in
theorem card_copies (Q : Finset V) (k : ℕ) :
    Fintype.card (Copies Q k) = Fintype.card V + Q.card * k := by simp [Copies]

private theorem representative {Q : Finset V} {k : ℕ} (c : Copies Q k → Option Bool)
    (hk : (rare c).card ≤ k) (v : V) :
    ∃ u, project u = v ∧ (v ∈ Q → c u ≠ none) ∧ (c (.inl v) ≠ none → u = .inl v) := by
  by_cases h : v ∈ Q ∧ c (.inl v) = none
  · have hex : ∃ i : Fin k, c (.inr (⟨v,h.1⟩,i)) ≠ none := by
      by_contra! hn
      let m : Option (Fin k) → ↥(rare c)
        | none => ⟨.inl v, by simp [rare, h.2]⟩
        | some i => ⟨.inr (⟨v,h.1⟩,i), by simp [rare, hn]⟩
      have inj : Function.Injective m := by
        intro x y eq
        have := congrArg Subtype.val eq
        cases x <;> cases y <;> simp_all [m]
      have := Fintype.card_le_of_injective m inj
      simp only [Fintype.card_coe, Fintype.card_option, Fintype.card_fin] at this
      omega
    obtain ⟨i, hi⟩ := hex
    exact ⟨.inr (⟨v,h.1⟩,i), rfl, fun _ => hi, fun e => (e h.2).elim⟩
  · exact ⟨.inl v, rfl, fun hv hc => h ⟨hv,hc⟩, fun _ => rfl⟩

theorem expand_iff (G : SimpleGraph V) (s t : V) (Q : Finset V) (k : ℕ) :
    Feasible (expand G Q k) (.inl s) (.inl t) k ↔
      ∃ c, Separated G s t c ∧ (∀ v ∈ Q, c v ≠ none) ∧ (rare c).card ≤ k := by
  rw [feasible_iff_separated]
  constructor
  · rintro ⟨c,hc,hk⟩
    choose f hf hl hr using representative c hk
    have inj : Function.Injective f := fun u v eq => by
      rw [← hf u, ← hf v, eq]
    have hs : f s = .inl s := hr s (by simp [hc.1])
    have ht : f t = .inl t := hr t (by simp [hc.2.1])
    refine ⟨c ∘ f, ⟨by simpa [hs] using hc.1, by simpa [ht] using hc.2.1, ?_⟩, hl, ?_⟩
    · intro u v e
      apply hc.2.2
      change G.Adj (project (f u)) (project (f v))
      rwa [hf, hf]
    · have sub : (rare (c ∘ f)).image f ⊆ rare c := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        simpa [rare] using hv
      rw [← Finset.card_image_of_injective _ inj]
      exact (Finset.card_le_card sub).trans hk
  · rintro ⟨c,hc,hl,hk⟩
    let d : Copies Q k → Option Bool := c ∘ project
    have sub : rare d ⊆ (rare c).image Sum.inl := by
      rintro (v | ⟨v,i⟩) he
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
      · exact (hl v v.property (Finset.mem_filter.mp he).2).elim
    exact ⟨d, ⟨hc.1, hc.2.1, fun _ _ e => hc.2.2 _ _ e⟩,
      ((Finset.card_le_card sub).trans Finset.card_image_le).trans hk⟩

/-- For terminals on the false side, proper ordinary colors must differ
at the terminals. Twisting by the side turns a coloring into a separation. -/
theorem expand_iff_color (G : SimpleGraph V) (s t : V) (Q : Finset V) (k : ℕ)
    (side : V → Bool) (cross : ∀ u v, G.Adj u v → side u ≠ side v)
    (hs : side s = false) (ht : side t = false) :
    Feasible (expand G Q k) (.inl s) (.inl t) k ↔
      ∃ c, Colored G c ∧ c s = some true ∧ c t = some false ∧
        (∀ v ∈ Q, c v ≠ none) ∧ (rare c).card ≤ k := by
  let f (c : V → Option Bool) (v : V) := twist (side v) (c v)
  have hrare (c : V → Option Bool) : rare (f c) = rare c := by ext; simp [rare, f]
  rw [expand_iff]
  constructor
  · rintro ⟨c,⟨h₁,h₂,h₃⟩,hl,hk⟩
    refine ⟨f c, ?_, by simp [f,hs,h₁,twist], by simp [f,ht,h₂,twist], ?_, by rwa [hrare]⟩
    · intro u v e
      apply (twist_iff (cross _ _ e) _ _).mp
      simpa [f] using h₃ _ _ e
    · simpa [f] using hl
  · rintro ⟨c,hc,h₁,h₂,hl,hk⟩
    refine ⟨f c, ⟨by simp [f,hs,h₁,twist], by simp [f,ht,h₂,twist], ?_⟩, ?_, by rwa [hrare]⟩
    · exact fun u v e => (twist_iff (cross _ _ e) _ _).mpr (hc _ _ e)
    · simpa [f] using hl

end IOCT.Pinned
