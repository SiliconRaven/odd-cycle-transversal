import IOCT.Basic
import IOCT.Graph

namespace IOCT
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

omit [DecidableEq U] [DecidableEq V] in
theorem rare_card (e : U ≃ V) (c : V → Option Bool) :
    (rare (c ∘ e)).card = (rare c).card := by
  classical
  apply Finset.card_bij (fun u _ => e u)
  · simp [rare]
  · exact fun a _ b _ hab => e.injective hab
  · intro v hv
    exact ⟨e.symm v, by simpa [rare] using hv, e.apply_symm_apply v⟩

theorem feasible_comap (G : SimpleGraph V) (e : U ≃ V) (k : ℕ) :
    Feasible (G.comap e) k ↔ Feasible G k := by
  simp only [feasible_iff_color]
  constructor
  · rintro ⟨c,hc,hk⟩
    refine ⟨c ∘ e.symm, ?_, by simpa only [rare_card] using hk⟩
    exact fun u v h => hc _ _ (by simpa using h)
  · rintro ⟨c,hc,hk⟩
    exact ⟨c ∘ e,fun u v h => hc _ _ h,by simpa only [rare_card] using hk⟩

namespace Clique

variable {r n : ℕ} (G : SimpleGraph (Fin n)) (p : 0 < n)

def Has (r : ℕ) := ∃ A : Finset (Fin n), G.IsNClique r A

theorem label_surjective : Function.Surjective (label p) := by
  intro v
  refine ⟨⟨v.val, v.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)⟩, ?_⟩
  apply Fin.ext
  change min (n-1) v.val = v.val
  exact min_eq_right (by have := v.isLt; omega)

theorem consistent_iff :
    (∃ f, Selector.Consistent (clash (r := r) G p) f) ↔ Has G r := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let e : Fin r → Fin n := fun i => label p (f i)
    have adj {i j : Fin r} (h : i ≠ j) : G.Adj (e i) (e j) :=
      Classical.byContradiction (hf i j h)
    have inj : Function.Injective e := fun i j eq =>
      Classical.byContradiction fun h => (adj h).ne eq
    refine ⟨Finset.univ.image e, ?_, by simp [Finset.card_image_of_injective _ inj]⟩
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact adj (fun eq => ne (congrArg e eq))
  · rintro ⟨A,hA,cnt⟩
    let e : Fin r ≃ ↥A := Fintype.equivOfCardEq (by simp [cnt])
    choose f hf using fun i : Fin r => label_surjective p (e i).val
    refine ⟨f,fun i j ne bad => ?_⟩
    unfold clash at bad
    rw [hf i,hf j] at bad
    exact bad (hA (e i).property (e j).property
      (fun eq => ne (e.injective (Subtype.ext eq))))

theorem graph_iff :
    Feasible (Selector.graph (clash (r := r) G p)) (1+r*(Nat.clog 2 n+2)) ↔ Has G r :=
  (Selector.feasible_graph _).trans (consistent_iff G p)

end Clique
end IOCT
