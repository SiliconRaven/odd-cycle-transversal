import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Log
import OCT.Iterative

/-! The third color denotes deletion. The constraint also applies to an
edge whose endpoints would both be deleted. -/
namespace IOCT

variable {V : Type} [Fintype V] [DecidableEq V]

def Good (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsIndepSet (↑D) ∧ (G.induce {v | v ∉ D}).IsBipartite

def Feasible (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ k ∧ Good G D

def Colored (G : SimpleGraph V) (c : V → Option Bool) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def rare (c : V → Option Bool) : Finset V := Finset.univ.filter fun u => c u = none

omit [DecidableEq V] in
theorem good_rare {G : SimpleGraph V} {c : V → Option Bool} (hc : Colored G c) :
    Good G (rare c) := by
  constructor
  · intro u hu v hv _ e
    exact hc u v e ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · let D := rare c
    have live : ∀ u, u ∉ D → c u = some ((c u).getD false) := by
      intro u hu
      cases h : c u <;> simp [D, rare, h] at *
    have valid : OCT.Iterative.Valid G Finset.univ D.card (D,fun u => (c u).getD false) :=
      ⟨Finset.subset_univ _,le_rfl, fun u v e _ _ hu hv eq =>
        hc u v e ((live u hu).trans ((congrArg some eq).trans (live v hv).symm))⟩
    have b := ((OCT.Iterative.valid_iff_bipartite D).mp ⟨_,valid⟩).2.2
    rw [show {v : V | v ∈ Finset.univ ∧ v ∉ D} = {v | v ∉ D} by ext; simp] at b
    exact b

theorem good_iff_color (G : SimpleGraph V) (D : Finset V) :
    Good G D ↔ ∃ c, Colored G c ∧ rare c = D := by
  constructor
  · rintro ⟨ind, bip⟩
    have b : (G.induce {v | v ∈ (Finset.univ : Finset V) ∧ v ∉ D}).IsBipartite := by
      rw [show {v : V | v ∈ Finset.univ ∧ v ∉ D} = {v | v ∉ D} by ext; simp]
      exact bip
    obtain ⟨t,_,_,ht⟩ := (OCT.Iterative.valid_iff_bipartite D).mpr
      ⟨Finset.subset_univ _,le_rfl,b⟩
    let c := fun v => if v ∈ D then none else some (t v)
    refine ⟨c, ?_, by ext; simp [rare,c]⟩
    intro u v hadj
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
    · exact (ind hu hv hadj.ne hadj).elim
    · simp [c,hu,hv]
    · simp [c,hu,hv]
    · simpa [c,hu,hv] using ht u v hadj (Finset.mem_univ _) (Finset.mem_univ _) hu hv
  · rintro ⟨c,hc,rfl⟩
    exact good_rare hc

theorem feasible_iff_color (G : SimpleGraph V) (k : ℕ) :
    Feasible G k ↔ ∃ c, Colored G c ∧ (rare c).card ≤ k := by
  constructor
  · rintro ⟨D,hk,hD⟩
    obtain ⟨c,hc,rfl⟩ := (good_iff_color G D).mp hD
    exact ⟨c,hc,hk⟩
  · rintro ⟨c,hc,hk⟩
    exact ⟨_,hk,good_rare hc⟩

namespace Clique

def label {n : ℕ} (p : 0 < n) (u : Fin (2^Nat.clog 2 n)) : Fin n :=
  ⟨min (n-1) u.val, by omega⟩

def clash {r n : ℕ} (G : SimpleGraph (Fin n)) (p : 0 < n)
    (_ : Fin r) (x : Fin (2^Nat.clog 2 n)) (_ : Fin r) (y : Fin (2^Nat.clog 2 n)) : Prop :=
  ¬ G.Adj (label p x) (label p y)

instance {r n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : 0 < n)
    (i j : Fin r) (x y : Fin (2^Nat.clog 2 n)) : Decidable (clash G p i x j y) :=
  inferInstanceAs (Decidable (¬ G.Adj (label p x) (label p y)))

end Clique
end IOCT
