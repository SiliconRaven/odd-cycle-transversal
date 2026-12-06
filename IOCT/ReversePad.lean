import IOCT.Reverse

/-!
# Uniform indexing for the reverse reduction

Use the same set of slots for every input vertex and every copy index.
Unused slots are isolated. Adjacency only inspects the two indices,
the outside coloring, membership in W and the input edge relation.
-/

namespace IOCT.ReversePad

open Reverse (Room)

abbrev Tag (n : ℕ) := (Bool × Bool) ⊕ (Fin n × Option Room)
abbrev Pad (n K : ℕ) := Fin (K+1) × Tag n

def endpoint (n K : ℕ) (j : Bool) : Pad n K := (0, .inl (false,j))

variable {n K : ℕ}

def enabled (W : Finset (Fin n)) : Pad n K → Prop
  | (i, .inl (q,_)) => i.val = 0 ∨ q = true
  | (i, .inr (v,none)) => v ∉ W ∧ i.val = 0
  | (i, .inr (v,some u)) => v ∈ W ∧ (i.val = 0 ∨ u.forbids = some none)

def side (p : Fin n → Bool) : Tag n → Bool
  | .inl (q,_) => q
  | .inr (v,none) => p v
  | .inr (_,some u) => u.side

def isPort : Option Room → Bool
  | none | some (.port _) => true
  | _ => false

def linked : Option Room → Option Room → Bool
  | some u, some v => Room.link u v
  | _, _ => false

def wire (G : SimpleGraph (Fin n)) : Tag n → Tag n → Prop
  | .inl (q,j), .inl (r,l) => q = true ∧ r = false ∧ l = !j
  | .inr (_,some u), .inl (q,j) => u.forbids = some (some j) ∧ q = !u.side
  | .inr (u,a), .inr (v,b) =>
    (u = v ∧ linked a b) ∨ (G.Adj u v ∧ isPort a ∧ isPort b)
  | _, _ => False

def graph (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (p : Fin n → Bool) (K : ℕ) :
    SimpleGraph (Pad n K) where
  Adj x y := enabled W x ∧ enabled W y ∧ side p x.2 ≠ side p y.2 ∧
    (wire G x.2 y.2 ∨ wire G y.2 x.2)
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

instance (W : Finset (Fin n)) : DecidablePred (enabled (K := K) W) := by
  rintro ⟨i,⟨q,j⟩ | ⟨v,_|u⟩⟩ <;> unfold enabled <;> infer_instance

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : DecidableRel (wire G) := by
  rintro (⟨q,j⟩ | ⟨v,_|u⟩) (⟨r,l⟩ | ⟨w,a⟩) <;> unfold wire <;> infer_instance

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (W : Finset (Fin n))
    (p : Fin n → Bool) (K : ℕ) : DecidableRel (graph G W p K).Adj :=
  fun x y => inferInstanceAs (Decidable (enabled W x ∧ enabled W y ∧ side p x.2 ≠ side p y.2 ∧
    (wire G x.2 y.2 ∨ wire G y.2 x.2)))

theorem bipartite (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (p : Fin n → Bool) (K : ℕ) :
    (graph G W p K).IsBipartite := by
  let H := graph G W p K
  let b : H.Coloring Bool := SimpleGraph.Coloring.mk (side p ∘ Prod.snd) (fun e => e.2.2.1)
  exact ⟨H.recolorOfEquiv finTwoEquiv.symm b⟩

variable {W : Finset (Fin n)}

private def tag : Reverse.Base W → Tag n
  | .inl b => .inl b
  | .inr (.inl v) => .inr (v.val,none)
  | .inr (.inr (w,u)) => .inr (w.val,some u)

private theorem tag_inj : Function.Injective (tag (W := W)) := by
  rintro (b | (v | ⟨w,u⟩)) (b' | (v' | ⟨w',u'⟩)) e <;>
    simp_all [tag]
  exact Subtype.ext e

private theorem side_tag (p : Fin n → Bool) (v : Reverse.Base W) :
    side p (tag v) = Reverse.side p v := by
  rcases v with ⟨q,j⟩ | (v | ⟨w,u⟩) <;> rfl

private theorem enabled_tag (i : Fin (K+1)) (v : Reverse.Base W) :
    enabled W (i,tag v) ↔ i = 0 ∨ v ∈ Reverse.protect W := by
  simp only [Reverse.protect, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v with ⟨q,j⟩ | (v | ⟨w,u⟩)
  · simp [tag,enabled,Reverse.rigid]
  · simp [tag,enabled,Reverse.rigid,v.property]
  · simp [tag,enabled,Reverse.rigid]

private def put : Pinned.Copies (Reverse.protect W) K → Pad n K
  | .inl v => (0,tag v)
  | .inr (v,i) => (i.succ,tag v.val)

private theorem put_tag (x : Pinned.Copies (Reverse.protect W) K) :
    (put x).2 = tag (Pinned.project x) := by
  rcases x with v | ⟨v,i⟩ <;> rfl

private theorem put_inj : Function.Injective (put (W := W) (K := K)) := by
  rintro (v | ⟨v,i⟩) (w | ⟨w,j⟩) h
  · exact congrArg Sum.inl (tag_inj (congrArg Prod.snd h))
  · exact (Fin.succ_ne_zero j (congrArg Prod.fst h).symm).elim
  · exact (Fin.succ_ne_zero i (congrArg Prod.fst h)).elim
  · have hv : v = w := Subtype.ext (tag_inj (congrArg Prod.snd h))
    have hi : i = j := Fin.succ_injective K (congrArg Prod.fst h)
    rw [hv,hi]

private theorem enabled_put (x : Pinned.Copies (Reverse.protect W) K) : enabled W (put x) := by
  rcases x with v | ⟨v,i⟩
  · exact (enabled_tag _ _).mpr (Or.inl rfl)
  · exact (enabled_tag _ _).mpr (Or.inr v.property)

private theorem put_covers (x : Pad n K) (h : enabled W x) :
    ∃ u : Pinned.Copies (Reverse.protect W) K, put u = x := by
  obtain ⟨i,t⟩ := x
  have hh : ∃ v : Reverse.Base W, tag v = t := by
    rcases t with b | ⟨v,_|u⟩
    · exact ⟨.inl b, rfl⟩
    · exact ⟨.inr (.inl ⟨v,h.1⟩),rfl⟩
    · exact ⟨Reverse.block ⟨v,h.1⟩ u,rfl⟩
  obtain ⟨v,rfl⟩ := hh
  by_cases hi : i = 0
  · exact ⟨.inl v, by rw [hi]; rfl⟩
  · have hv := ((enabled_tag i v).mp h).resolve_left hi
    exact ⟨.inr (⟨v,hv⟩,i.pred hi),by simp [put]⟩

private theorem tag_contact (W : Finset (Fin n)) (v : Fin n) (q : Bool) :
    tag (Reverse.contact W v q) = .inr (v, if v ∈ W then some (.port q) else none) := by
  by_cases hv : v ∈ W <;> simp [Reverse.contact, Reverse.block,tag,hv]

private theorem of_port {v : Fin n} {a : Option Room} (x : Reverse.Base W)
    (hx : tag x = .inr (v,a)) (ha : isPort a) : ∃ p, x = Reverse.contact W v p := by
  rcases x with b | (w | ⟨w,u⟩)
  · cases hx
  · cases hx
    exact ⟨false,by simp [Reverse.contact,w.property]⟩
  · cases hx
    cases u <;> simp [isPort] at ha
    rename_i p
    exact ⟨p,by simp [Reverse.contact,Reverse.block]⟩

private theorem wire_tag (G : SimpleGraph (Fin n)) (x y : Reverse.Base W) :
    wire G (tag x) (tag y) ↔ Reverse.wire G x y := by
  constructor
  · intro h
    have old {u v a b} (hx : tag x = .inr (u,a)) (hy : tag y = .inr (v,b))
        (he : G.Adj u v ∧ isPort a ∧ isPort b) : Reverse.wire G x y := by
      obtain ⟨q,hq⟩ := of_port x hx he.2.1
      obtain ⟨r,hr⟩ := of_port y hy he.2.2
      exact Or.inr (Or.inr (Or.inr ⟨u,v,q,r,he.1,hq,hr⟩))
    rcases x with ⟨q,j⟩ | (x | ⟨x,a⟩) <;> rcases y with ⟨r,l⟩ | (y | ⟨y,b⟩)
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact Or.inl ⟨j,rfl,rfl⟩
    · cases h
    · cases h
    · cases h
    · exact old rfl rfl (h.resolve_left (by simp [linked]))
    · exact old rfl rfl (h.resolve_left (by simp [linked]))
    · obtain ⟨hf,rfl⟩ := h
      exact Or.inr (Or.inl ⟨x,a,l,hf,rfl,rfl⟩)
    · exact old rfl rfl (h.resolve_left (by simp [linked]))
    · rcases h with ⟨he,hb⟩ | he
      · have eq : x = y := Subtype.ext he
        subst y
        exact Or.inr (Or.inr (Or.inl ⟨x,a,b,hb,rfl,rfl⟩))
      · exact old rfl rfl he
  · rintro (⟨j,rfl,rfl⟩ | ⟨w,u,j,hf,rfl,rfl⟩ | ⟨w,u,v,hl,rfl,rfl⟩ |
      ⟨u,v,q,r,e,rfl,rfl⟩)
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨hf,rfl⟩
    · exact Or.inl ⟨rfl,hl⟩
    · rw [tag_contact,tag_contact]
      by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [wire,hu,hv,e,isPort]

/-- Relabeling and addition of isolated vertices preserve pinned feasibility. -/
theorem feasible_map {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (f : X → Y) (hi : Function.Injective f)
    (he : ∀ u v, H.Adj (f u) (f v) ↔ G.Adj u v) (hc : ∀ u v, H.Adj u v → ∃ x, f x = u)
    (s t : X) (k : ℕ) :
    Pinned.Feasible G s t k ↔ Pinned.Feasible H (f s) (f t) k := by
  classical
  rw [Pinned.feasible_iff_separated,Pinned.feasible_iff_separated]
  constructor
  · rintro ⟨c,⟨hs,ht,ha⟩,hk⟩
    let d (v : Y) := if h : ∃ x, f x = v then c h.choose else some false
    have hf (u : X) : d (f u) = c u := by
      have h : ∃ x, f x = f u := ⟨u,rfl⟩
      simp only [d,dite_eq_left h,hi h.choose_spec]
    refine ⟨d,⟨by rwa [hf], by rwa [hf], ?_⟩,?_⟩
    · intro u v e
      obtain ⟨x,rfl⟩ := hc _ _ e
      obtain ⟨y,rfl⟩ := hc _ _ e.symm
      rw [hf,hf]
      exact ha _ _ ((he _ _).mp e)
    · have sub : rare d ⊆ (rare c).image f := by
        intro u hu
        by_cases h : ∃ x, f x = u
        · obtain ⟨x,rfl⟩ := h
          exact Finset.mem_image.mpr ⟨x,by simpa [rare,hf] using hu,rfl⟩
        · have hn := (Finset.mem_filter.mp hu).2
          simp [d,h] at hn
      exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans hk
  · rintro ⟨c,⟨hs,ht,ha⟩,hk⟩
    refine ⟨c ∘ f,⟨hs,ht,fun u v e => ha _ _ ((he u v).mpr e)⟩,?_⟩
    have sub : (rare (c ∘ f)).image f ⊆ rare c := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      simpa [rare] using hv
    rw [← Finset.card_image_of_injective _ hi]
    exact (Finset.card_le_card sub).trans hk

theorem reduction (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (p : Fin n → Bool)
    (hp : Reverse.ProperOutside G W p) (k : ℕ) :
    Feasible G k ↔ Pinned.Feasible (graph G W p (Reverse.budget W k))
      (endpoint n (Reverse.budget W k) true) (endpoint n (Reverse.budget W k) false)
      (Reverse.budget W k) := by
  classical
  rw [Reverse.reduction G W p hp k]
  apply feasible_map (Reverse.graph G W p k) _ put put_inj
  · intro u v
    change (enabled W (put u) ∧ enabled W (put v) ∧
      side p (put u).2 ≠ side p (put v).2 ∧
      (wire G (put u).2 (put v).2 ∨ wire G (put v).2 (put u).2)) ↔ _
    rw [put_tag,put_tag,side_tag,side_tag,wire_tag,wire_tag]
    exact ⟨fun h => h.2.2,fun h => ⟨enabled_put u,enabled_put v,h⟩⟩
  · exact fun u _ e => put_covers u e.1

end IOCT.ReversePad
