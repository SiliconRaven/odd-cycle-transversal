import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import OCT.Iterative

/-!
# Edge Bipartization reduces to vertex OCT (§10)

The input is an indexed edge list. Either ordering of each edge's two
endpoints works. For the OCT instance each original vertex gets k + 1
copies and each edge gets two private vertices.
-/

namespace OCT.Edge

variable {V E : Type}

abbrev Vertex (V E : Type*) (k : ℕ) := (V × Fin (k + 1)) ⊕ (E × Bool)

def Valid (g : E → Bool → V) (k : ℕ) (a : Finset E × (V → Bool)) : Prop :=
  a.1.card ≤ k ∧ ∀ e ∉ a.1, a.2 (g e false) ≠ a.2 (g e true)

abbrev Link (E : Type*) (k : ℕ) := E × Option (Bool × Fin (k + 1))

/-- Oriented representatives of all undirected edges of the OCT graph. -/
def link (g : E → Bool → V) (k : ℕ) : Link E k → Vertex V E k × Vertex V E k
  | (e, none) => (.inr (e, false), .inr (e, true))
  | (e, some (s, i)) => (.inl (g e s, i), .inr (e, s))

def graph (g : E → Bool → V) (k : ℕ) : SimpleGraph (Vertex V E k) where
  Adj u v := ∃ l, link g k l = (u, v) ∨ link g k l = (v, u)
  symm := ⟨fun _ _ ⟨l, h⟩ => ⟨l, h.symm⟩⟩
  loopless := by
    constructor
    rintro u ⟨⟨e, z⟩, h⟩
    have hu := h.elim id id
    have he : (link g k (e, z)).1 = (link g k (e, z)).2 := by rw [hu]
    cases z <;> simp [link] at he

instance [Fintype E] [DecidableEq V] [DecidableEq E] (g : E → Bool → V) (k : ℕ) :
    DecidableRel (graph g k).Adj := by
  unfold graph
  infer_instance

theorem vertex_count [Fintype V] [Fintype E] (k : ℕ) :
    Fintype.card (Vertex V E k) = Fintype.card V * (k + 1) + Fintype.card E * 2 := by
  simp [Vertex]

theorem link_count [Fintype E] (k : ℕ) :
    Fintype.card (Link E k) = Fintype.card E * (2 * (k + 1) + 1) := by
  simp [Link]

private def undirected (g : E → Bool → V) (k : ℕ) (l : Link E k) :=
  s((link g k l).1, (link g k l).2)

private theorem undirected_injective (g : E → Bool → V) (k : ℕ) :
    Function.Injective (undirected g k) := by
  rintro ⟨e, _ | ⟨b, i⟩⟩ ⟨e', _ | ⟨b', i'⟩⟩ h <;>
    simp [undirected, link] at h <;> grind

def edges [Fintype E] [DecidableEq V] [DecidableEq E] (g : E → Bool → V) (k : ℕ) :
    Finset (Sym2 (Vertex V E k)) := Finset.univ.image (undirected g k)

theorem edges_eq [Fintype E] [DecidableEq V] [DecidableEq E] (g : E → Bool → V) (k : ℕ) :
    ↑(edges g k) = (graph g k).edgeSet := by
  ext uv
  induction uv using Sym2.ind with
  | _ u v =>
    simp [edges, undirected, graph, Prod.ext_iff]

theorem edge_count [Fintype E] [DecidableEq V] [DecidableEq E] (g : E → Bool → V) (k : ℕ) :
    (edges g k).card = Fintype.card E * (2 * (k + 1) + 1) := by
  rw [edges, Finset.card_image_of_injective _ (undirected_injective g k),
    Finset.card_univ, link_count]

theorem size_bound [Fintype V] [Fintype E] (k : ℕ) (hk : k < Fintype.card E) :
    Fintype.card (Vertex V E k) ≤ Fintype.card V * Fintype.card E + Fintype.card E * 2 ∧
    Fintype.card (Link E k) ≤ Fintype.card E * (2 * Fintype.card E + 1) := by
  rw [vertex_count, link_count]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _,
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _)⟩

theorem delete_all [Fintype E] (g : E → Bool → V) (k : ℕ) (hk : Fintype.card E ≤ k) :
    Valid g k (Finset.univ, fun _ => false) :=
  ⟨hk, fun e he => (he (Finset.mem_univ e)).elim⟩

variable [Fintype V] [Fintype E]

private theorem along_links (g : E → Bool → V) (k : ℕ)
    (a : Iterative.Solution (Vertex V E k)) :
    Iterative.Valid (graph g k) Finset.univ k a ↔
    a.1.card ≤ k ∧ ∀ l, (link g k l).1 ∉ a.1 → (link g k l).2 ∉ a.1 →
      a.2 (link g k l).1 ≠ a.2 (link g k l).2 := by
  constructor
  · rintro ⟨_, hk, hc⟩
    exact ⟨hk, fun l => hc _ _ ⟨l, Or.inl rfl⟩ (Finset.mem_univ _) (Finset.mem_univ _)⟩
  · rintro ⟨hk, hc⟩
    refine ⟨Finset.subset_univ _, hk, ?_⟩
    rintro u v ⟨l, h | h⟩ _ _ hu hv <;> specialize hc l <;> rw [h] at hc
    · exact hc hu hv
    · exact (hc hv hu).symm

variable [DecidableEq V] [DecidableEq E]

/-- Use the original color on each copy and the opposite color at the
corresponding private vertex. Cut the first private vertex for a deleted edge. -/
def encode (g : E → Bool → V) (k : ℕ) (a : Finset E × (V → Bool)) :
    Iterative.Solution (Vertex V E k) :=
  (a.1.image (fun e => .inr (e, false)),
   Sum.elim (fun p => a.2 p.1) (fun p => !(a.2 (g p.1 p.2))))

theorem encode_valid {g : E → Bool → V} {k : ℕ} {a : Finset E × (V → Bool)}
    (ha : Valid g k a) :
    Iterative.Valid (graph g k) Finset.univ k (encode g k a) := by
  rw [along_links]
  refine ⟨Finset.card_image_le.trans ha.1, ?_⟩
  rintro ⟨e, _ | ⟨s, i⟩⟩ hu _
  · have he : e ∉ a.1 := fun h => hu (Finset.mem_image.mpr ⟨e, h, rfl⟩)
    have := ha.2 e he
    simp [link, encode, this]
  · simp [link, encode]

/-- Charge every damaged edge to one of its missing private vertices. -/
def damaged {k : ℕ} (D : Finset (Vertex V E k)) : Finset E :=
  Finset.univ.filter (fun e => .inr (e, false) ∈ D ∨ .inr (e, true) ∈ D)

omit [Fintype V] in
theorem damaged_card {k : ℕ} (D : Finset (Vertex V E k)) :
    (damaged D).card ≤ D.card := by
  let f : E → Vertex V E k := fun e => .inr (e, decide (.inr (e, true) ∈ D))
  apply Finset.card_le_card_of_injOn f
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    by_cases ht : .inr (e, true) ∈ D
    · simp [f, ht]
    · simpa [f, ht] using h.resolve_right ht
  · intro e _ e' _ he
    exact congrArg Prod.fst (Sum.inr.inj he)

/-- Pick the first surviving copy. The default is unreachable at cost ≤ k. -/
def first {k : ℕ} (D : Finset (Vertex V E k)) (v : V) : Fin (k + 1) :=
  let s := Finset.univ.filter (fun i => .inl (v, i) ∉ D)
  if h : s.Nonempty then s.min' h else 0

omit [Fintype V] [Fintype E] in
theorem first_survives {k : ℕ} (D : Finset (Vertex V E k)) (hD : D.card ≤ k) (v : V) :
    .inl (v, first D v) ∉ D := by
  let s := Finset.univ.filter (fun i => .inl (v, i) ∉ D)
  have hs : s.Nonempty := by
    by_contra h
    have hh : (Finset.univ : Finset (Fin (k + 1))).card ≤ D.card := by
      apply Finset.card_le_card_of_injOn (fun i => .inl (v, i))
      · intro i hi
        by_contra hn
        exact h ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
      · intro i _ j _ hij
        exact congrArg Prod.snd (Sum.inl.inj hij)
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    omega
  have hv := (Finset.mem_filter.mp (s.min'_mem hs)).2
  simpa only [first, show Finset.univ.filter (fun i => .inl (v, i) ∉ D) = s from rfl,
    dite_eq_left hs] using hv

def decode {k : ℕ} (a : Iterative.Solution (Vertex V E k)) :
    Finset E × (V → Bool) :=
  (damaged a.1, fun v => a.2 (.inl (v, first a.1 v)))

private theorem length_three : ∀ a b c d : Bool, a ≠ b → b ≠ c → d ≠ c → a ≠ d := by decide

theorem decode_valid {g : E → Bool → V} {k : ℕ}
    {a : Iterative.Solution (Vertex V E k)}
    (ha : Iterative.Valid (graph g k) Finset.univ k a) : Valid g k (decode a) := by
  obtain ⟨hk, hc⟩ := (along_links g k a).1 ha
  refine ⟨(damaged_card a.1).trans hk, ?_⟩
  intro e he
  have hf : .inr (e, false) ∉ a.1 ∧ .inr (e, true) ∉ a.1 := by
    simpa [decode, damaged] using he
  exact length_three _ _ _ _
    (hc (e, some (false, first a.1 (g e false))) (first_survives _ hk _) hf.1)
    (hc (e, none) hf.1 hf.2)
    (hc (e, some (true, first a.1 (g e true))) (first_survives _ hk _) hf.2)

/-- Budget-preserving reduction, including the zero-budget case. -/
theorem edge_iff_vertex (g : E → Bool → V) (k : ℕ) :
    (∃ a, Valid g k a) ↔ ∃ b, Iterative.Valid (graph g k) Finset.univ k b :=
  ⟨fun ⟨a, h⟩ => ⟨encode g k a, encode_valid h⟩, fun ⟨b, h⟩ => ⟨decode b, decode_valid h⟩⟩


structure Result (g : E → Bool → V) (k : ℕ) where
  found : Option (Finset E × (V → Bool))
  sound : ∀ a, found = some a → Valid g k a
  complete : found = none → ¬ ∃ a, Valid g k a
  calls : ℕ
  bound : calls ≤ Fintype.card V * Fintype.card E + Fintype.card E * 2

/-- Invoke iterative compression only in the polynomial-size branch.
The number of compression oracle calls is bounded in the original input size. -/
def solve [LinearOrder V] [LinearOrder E] (o : Iterative.Oracle) (ok : Iterative.Correct o)
    (g : E → Bool → V) (k : ℕ) : Result g k := by
  if h : Fintype.card E ≤ k then
    exact ⟨some (Finset.univ, fun _ => false), by simp [delete_all g k h], by simp,
      0, Nat.zero_le _⟩
  else
    letI : LinearOrder (Vertex V E k) :=
      inferInstanceAs (LinearOrder ((V ×ₗ Fin (k + 1)) ⊕ₗ (E ×ₗ Bool)))
    let r := Iterative.solve o ok (graph g k) k
    refine ⟨r.found.map decode, ?_, ?_, r.calls, r.bound.trans (size_bound k (by omega)).1⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact decode_valid (r.sound b hb)
    · intro ha hyes
      exact r.complete (Option.map_eq_none_iff.mp ha) ((edge_iff_vertex g k).1 hyes)

end OCT.Edge
