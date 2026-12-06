import OCT.EdgeTheorem
import OCT.TapeTrial

/-! Padded OCT gadget for edge bipartization. The second block has
one private vertex per ordered pair. Nonedges give isolated vertices. -/
namespace OCT.Tape
open Stack EdgeTheorem

variable {n : ℕ} (x : GraphInput n)

def edgeMask (D : Finset x.graph.edgeSet) : Bits :=
  matrix (fun u v => decide (s(u,v) ∈ D.image Subtype.val))

def EdgeValidOutput (k : ℕ) (out : Bits) : Prop :=
  (out = [false] ∧ ¬ ∃ D : Finset x.graph.edgeSet,
    D.card ≤ k ∧ (x.graph.deleteEdges (removed _ D)).IsBipartite) ∨
  ∃ D : Finset x.graph.edgeSet, D.card ≤ k ∧
    (x.graph.deleteEdges (removed _ D)).IsBipartite ∧ out = true :: edgeMask x D

namespace EdgeModel

def order (n k : ℕ) := n*(k+1)+n*n

def number (n k : ℕ) : (Fin n × Fin (k+1)) ⊕ (Fin n × Fin n) ≃ Fin (order n k) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def priv (k : ℕ) (a b : Fin n) := number n k (.inr (a,b))
def copy (k : ℕ) (a : Fin n) (l : Fin (k+1)) := number n k (.inl (a,l))

theorem priv_val (k : ℕ) (a b : Fin n) : (priv k a b).val = n*(k+1)+(b.val+n*a.val) := rfl
theorem copy_val (k : ℕ) (a : Fin n) (l : Fin (k+1)) : (copy k a l).val = l.val+(k+1)*a.val := rfl

def arc (k : ℕ) (i j : Fin (order n k)) :=
  ∃ a b, x.graph.Adj a b ∧ i = priv k a b ∧ (j = priv k b a ∨ ∃ l, j = copy k a l)

instance (k : ℕ) : DecidableRel (arc x k) := by unfold arc; infer_instance

def graph (k : ℕ) : SimpleGraph (Fin (order n k)) where
  Adj i j := arc x k i j ∨ arc x k j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro i h
    obtain ⟨a,b,ha,rfl,hb | ⟨l,hl⟩⟩ := h.elim id id
    · exact ha.ne (congrArg Prod.fst (Sum.inr.inj ((number n k).injective hb)))
    · cases (number n k).injective hl⟩

instance (k : ℕ) : DecidableRel (graph x k).Adj := by unfold graph; infer_instance

def gadget (k : ℕ) := GraphInput.ofGraph (graph x k)

private abbrev ends := endpoint x.graph

theorem all_bound : Fintype.card x.graph.edgeSet ≤ n*n := by
  have inj : Function.Injective (fun e => (ends x e false, ends x e true)) := by
    intro e f h
    apply Subtype.ext
    simpa using congrArg (fun p => s(p.1,p.2)) h
  simpa using Fintype.card_le_of_injective _ inj

theorem all_valid {k : ℕ} (hk : n*n ≤ k) :
    EdgeValidOutput x k (true :: matrix (Closure.read x.edges)) := by
  have h := (bipartite x.graph Finset.univ k).mp
    ⟨_, Edge.delete_all (ends x) k ((all_bound x).trans hk)⟩
  refine .inr ⟨Finset.univ,h.1,h.2,?_⟩
  unfold edgeMask
  congr 2
  funext u v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => ⟨⟨s(u,v),h⟩, rfl⟩
  · rintro ⟨e,he⟩
    exact show s(u,v) ∈ x.graph.edgeSet from he ▸ e.property

/-- Delete one private vertex for each removed edge. -/
theorem forward {k : ℕ} {D : Finset x.graph.edgeSet}
    (h : D.card ≤ k ∧ (x.graph.deleteEdges (removed x.graph D)).IsBipartite) :
    ∃ a, Iterative.Valid (gadget x k).graph Finset.univ k a := by
  obtain ⟨c,_,hc⟩ := (bipartite x.graph D k).mpr h
  let cut := D.image (fun e => priv k (ends x e false) (ends x e true))
  let color := fun i => Sum.elim (fun p => c p.1) (fun p => !(c p.1)) ((number n k).symm i)
  have ne {i j} (a : arc x k i j) (hi : i ∉ cut) (hj : j ∉ cut) : color i ≠ color j := by
    obtain ⟨u,v,hu,rfl,rfl | ⟨l,rfl⟩⟩ := a
    · let e : x.graph.edgeSet := ⟨s(u,v),hu⟩
      have hp : s(ends x e false, ends x e true) = s(u,v) := endpoint_spec _ e
      have he : e ∉ D := by
        intro hx
        have hm := Finset.mem_image_of_mem (fun e => priv k (ends x e false) (ends x e true)) hx
        rcases Sym2.eq_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact hi (by simpa [cut,h₁,h₂] using hm)
        · exact hj (by simpa [cut,h₁,h₂] using hm)
      have he' : c (ends x e false) ≠ c (ends x e true) := hc e he
      rcases Sym2.eq_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · simpa [color,priv,h₁,h₂] using he'
      · simpa [color,priv,h₁,h₂] using he'.symm
    · simp [color,priv,copy]
  rw [gadget, GraphInput.ofGraph_eq]
  refine ⟨(cut,color), Finset.subset_univ _, Finset.card_image_le.trans h.1, ?_⟩
  exact fun _ _ adj _ _ hi hj => adj.elim (fun a => ne a hi hj) (fun a => (ne a hj hi).symm)

def damage {k : ℕ} (D : Finset (Fin (order n k))) : Finset x.graph.edgeSet :=
  Finset.univ.filter fun e => priv k (ends x e false) (ends x e true) ∈ D ∨
    priv k (ends x e true) (ends x e false) ∈ D

private theorem damage_card {k : ℕ} (D : Finset (Fin (order n k))) :
    (damage x D).card ≤ D.card := by
  let pair := fun e => if priv k (ends x e false) (ends x e true) ∈ D
    then (ends x e false, ends x e true) else (ends x e true, ends x e false)
  have eq (e) : s((pair e).1,(pair e).2) = e.val := by
    unfold pair
    split
    · exact endpoint_spec _ _
    · exact Sym2.eq_swap.trans (endpoint_spec _ _)
  apply Finset.card_le_card_of_injOn (fun e => number n k (.inr (pair e)))
  · intro e he
    change number n k (.inr (pair e)) ∈ D
    have ok := (Finset.mem_filter.mp he).2
    unfold pair
    split
    · assumption
    · exact ok.resolve_left (by assumption)
  · intro a _ b _ hab
    have H := Sum.inr.inj ((number n k).injective hab)
    exact Subtype.ext ((eq a).symm.trans (H ▸ eq b))

private theorem survives {k : ℕ} (D : Finset (Fin (order n k))) (hk : D.card ≤ k) (v : Fin n) :
    ∃ l, copy k v l ∉ D := by
  by_contra! h
  have hh : (Finset.univ : Finset (Fin (k+1))).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (copy k v)
    · exact fun i _ => h i
    · exact fun i _ j _ eq => congrArg Prod.snd (Sum.inl.inj ((number n k).injective eq))
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  omega

theorem backward {k : ℕ} {a : Iterative.Solution (Fin (order n k))}
    (h : Iterative.Valid (gadget x k).graph Finset.univ k a) :
    (damage x a.1).card ≤ k ∧ (x.graph.deleteEdges (removed x.graph (damage x a.1))).IsBipartite := by
  rw [gadget, GraphInput.ofGraph_eq] at h
  choose l hl using survives a.1 h.2.1
  apply (bipartite x.graph _ _).mp
  refine ⟨fun u => a.2 (copy k u (l u)), (damage_card x _).trans h.2.1, ?_⟩
  intro e he
  let u := ends x e false
  let v := ends x e true
  have uv : x.graph.Adj u v := by
    rw [← SimpleGraph.mem_edgeSet, show s(u,v) = e.val from endpoint_spec _ _]; exact e.property
  have H : priv k u v ∉ a.1 ∧ priv k v u ∉ a.1 := by simpa [damage, u, v] using he
  have ne {i j} (ha : arc x k i j) (hi : i ∉ a.1) (hj : j ∉ a.1) :=
    h.2.2 i j (.inl ha) (Finset.mem_univ _) (Finset.mem_univ _) hi hj
  have h₁ := ne ⟨u,v,uv,rfl,.inr ⟨l u,rfl⟩⟩ H.1 (hl u)
  have h₂ := ne ⟨u,v,uv,rfl,.inl rfl⟩ H.1 H.2
  have h₃ := ne ⟨v,u,uv.symm,rfl,.inr ⟨l v,rfl⟩⟩ H.2 (hl v)
  exact (show ∀ a b c d : Bool, b ≠ a → b ≠ c → c ≠ d → a ≠ d by decide) _ _ _ _ h₁ h₂ h₃

theorem damage_mem {k : ℕ} (D : Finset (Fin (order n k))) (u v : Fin n) :
    s(u,v) ∈ (damage x D).image Subtype.val ↔ x.graph.Adj u v ∧
      (priv k u v ∈ D ∨ priv k v u ∈ D) := by
  have eq (e : x.graph.edgeSet) (he : e.val = s(u,v)) :
      e ∈ damage x D ↔ priv k u v ∈ D ∨ priv k v u ∈ D := by
    rcases Sym2.eq_iff.mp ((endpoint_spec _ e).trans he) with h | h <;>
      simp [damage, ends, h.1, h.2, or_comm]
  constructor
  · rintro h
    obtain ⟨e,hD,he⟩ := Finset.mem_image.mp h
    have ha : s(u,v) ∈ x.graph.edgeSet := he ▸ e.property
    exact ⟨ha,(eq e he).mp hD⟩
  · rintro ⟨ha,hD⟩
    exact Finset.mem_image.mpr ⟨⟨s(u,v),ha⟩,(eq _ rfl).mpr hD,rfl⟩

end EdgeModel
end OCT.Tape
