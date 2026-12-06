import OCT.Network

/-! Directed torsos on retained vertices, including all source and sink ports. -/

namespace OCT.Torso

open Closest

variable {A V : Type} (e : A ↪ V) (E : V → V → Prop)

/-- Nonempty walks whose strictly internal vertices were omitted. -/
inductive Segment (u : V) : V → Prop
  | direct {v} : E u v → Segment u v
  | step {v w} : Segment u v → v ∉ Set.range e → E v w → Segment u w

def arc (u v : A) : Prop :=
  u ≠ v ∧ Segment e E (e u) (e v)

variable {e E} {S : V → Prop} {D : Finset A}

private theorem Segment.expand {u v : V} (s : Segment e E u v)
    (h : Reach E S (· ∈ D.map e) u) (hv : v ∉ D.map e) :
    Reach E S (· ∈ D.map e) v := by
  induction s with
  | direct edge => exact .step h edge hv
  | step _ hn edge ih =>
    apply Reach.step _ edge hv
    apply ih
    intro hm
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hm
    exact hn ⟨x, hx⟩

/-- Sources are retained and deletion is supported on the retained set. -/
theorem reach_iff (hs : ∀ v, S v → v ∈ Set.range e) (v : A) :
    Reach (arc e E) (S ∘ e) (· ∈ D) v ↔ Reach E S (· ∈ D.map e) (e v) := by
  constructor
  · intro h
    induction h with
    | start h hd => exact .start h (by simpa using hd)
    | step _ he hd ih => exact he.2.expand ih (by simpa using hd)
  · intro h
    let R := Reach (arc e E) (S ∘ e) (· ∈ D)
    -- Keep the most recent retained vertex while traversing an omitted segment.
    let C := fun x => ∃ y, R y ∧ (e y = x ∨ Segment e E (e y) x)
    have land (u : A) (hc : C (e u)) (hu : e u ∉ D.map e) : R u := by
      obtain ⟨y, hy, he | he⟩ := hc
      · exact e.injective he ▸ hy
      · by_cases eq : y = u
        · exact eq ▸ hy
        · exact .step hy ⟨eq, he⟩ (by simpa using hu)
    have carry {x} (h : Reach E S (· ∈ D.map e) x) : C x ∧ x ∉ D.map e := by
      induction h with
      | start h hd =>
        obtain ⟨u, rfl⟩ := hs _ h
        exact ⟨⟨u, .start h (by simpa using hd), .inl rfl⟩, hd⟩
      | @step x y _ edge hd ih =>
        refine ⟨?_, hd⟩
        by_cases hx : x ∈ Set.range e
        · obtain ⟨u, rfl⟩ := hx
          exact ⟨u, land u ih.1 ih.2, .inr (.direct edge)⟩
        · obtain ⟨u, hr, he | he⟩ := ih.1
          · exact (hx ⟨u, he⟩).elim
          · exact ⟨u, hr, .inr (.step he hx edge)⟩
    exact land v (carry h).1 (carry h).2

theorem cut_iff {T : V → Prop}
    (hs : ∀ v, S v → v ∈ Set.range e) (ht : ∀ v, T v → v ∈ Set.range e) :
    Cut (arc e E) (S ∘ e) (T ∘ e) (· ∈ D) ↔ Cut E S T (· ∈ D.map e) := by
  constructor
  · intro h v hv hT
    obtain ⟨u, rfl⟩ := ht v hT
    exact h u ((reach_iff hs u).mpr hv) hT
  · intro h u hu
    exact h (e u) ((reach_iff hs u).mp hu)

open Network

variable {W H : Type} (Z : Finset H)

def embed : Vertex W ↥Z ↪ Vertex W H :=
  (Function.Embedding.subtype _).sumMap (Function.Embedding.refl _)

def net (E : Vertex W H → Vertex W H → Prop) (Z : Finset H) :=
  arc (embed Z) E

def liftSet (D : Finset ↥Z) : Finset H :=
  D.map (Function.Embedding.subtype _)

@[simp] theorem card_liftSet (D : Finset ↥Z) : (liftSet Z D).card = D.card :=
  Finset.card_map _

@[simp] theorem map_interior (D : Finset ↥Z) :
    (interior (W := W) D).map (embed Z) = interior (liftSet Z D) := by
  simp only [interior, Finset.disjSum_empty, liftSet, Finset.map_map]
  rfl

variable {Z} {F : Vertex W H → Vertex W H → Prop}

theorem liftSet_mono {D J : Finset ↥Z} (h : D ⊆ J) : liftSet Z D ⊆ liftSet Z J :=
  Finset.map_subset_map.mpr h

private theorem Segment.prepend {u v w : V}
    (s : Segment e E v w) (h : E u v) (hv : v ∉ Set.range e) : Segment e E u w := by
  induction s with
  | direct edge => exact .step (.direct h) hv edge
  | step _ ha edge ih => exact .step ih ha edge

/-- No port can occur strictly inside a segment because every port is retained. -/
theorem interior_symm
    (symm : ∀ x y, F (.inl x) (.inl y) → F (.inl y) (.inl x))
    {u v : ↥Z} (h : net F Z (.inl u) (.inl v)) : net F Z (.inl v) (.inl u) := by
  have rev {w} (s : Segment (embed Z) F (.inl u.val) w) :
      ∀ y, w = Sum.inl y → Segment (embed Z) F (.inl y) (.inl u.val) := by
    induction s with
    | direct edge =>
      rintro y rfl
      exact .direct (symm _ _ edge)
    | @step a b _ ha edge ih =>
      rintro y rfl
      cases a with
      | inr p => exact (ha ⟨.inr p, rfl⟩).elim
      | inl x => exact (ih x rfl).prepend (symm _ _ edge) ha
  exact ⟨h.1.symm, rev h.2 v.val rfl⟩

theorem shape (h : Shape F) : Shape (net F Z) := by
  constructor
  · intro u p hp
    have hs : Segment (embed Z) F (embed Z u) (src p) := hp.2
    cases hs with
    | direct e => exact h.source _ p e
    | step _ _ e => exact h.source _ p e
  · intro p v hp
    have hn {x} (hs : Segment (embed Z) F (snk p) x) : False := by
      induction hs with
      | direct e => exact h.sink p _ e
      | step _ _ _ ih => exact ih
    exact hn hp.2

variable [DecidableEq W] {K : Finset W} {c : W → Bool}

theorem isCut_iff (Y : Finset (Vertex W ↥Z)) :
    IsCut (net F Z) K c Y ↔ IsCut F K c (Y.map (embed Z)) := by
  have hs : ∀ v : Vertex W H, start K c v → v ∈ Set.range (embed Z) := by
    rintro (u | p) hv
    · exact hv.elim
    · exact ⟨.inr p, rfl⟩
  have ht : ∀ v : Vertex W H, finish K c v → v ∈ Set.range (embed Z) := by
    rintro (u | p) hv
    · exact hv.elim
    · exact ⟨.inr p, rfl⟩
  have es : start K c ∘ embed Z = start K c := by
    funext v; rcases v with u | (p | q) <;> rfl
  have et : finish K c ∘ embed Z = finish K c := by
    funext v; rcases v with u | (p | q) <;> rfl
  simpa only [es, et, IsCut, net] using cut_iff (E := F) (D := Y) hs ht

/-- The cut-covering premise, restricted to active source and sink subsets:
on the original network there is a minimum cut supported on the retained
vertices. The size bound for Z is independent of correctness. -/
def CutCover (F : Vertex W H → Vertex W H → Prop) (Z : Finset H) : Prop :=
  ∀ K c, ∃ Y : Finset (Vertex W ↥Z), IsCut F K c (Y.map (embed Z)) ∧
    ∀ X, IsCut F K c X → Y.card ≤ X.card

/-- Equality of minimum cut values, expressed by all feasible budgets. -/
theorem budget_iff (h : CutCover F Z) (n : ℕ) :
    (∃ Y, IsCut (net F Z) K c Y ∧ Y.card ≤ n) ↔
      ∃ X, IsCut F K c X ∧ X.card ≤ n := by
  constructor
  · rintro ⟨Y, hy, hb⟩
    exact ⟨Y.map (embed Z), (isCut_iff Y).mp hy, by simpa using hb⟩
  · rintro ⟨X, hx, hb⟩
    obtain ⟨Y, hy, hmin⟩ := h K c
    exact ⟨Y, (isCut_iff Y).mpr hy, (hmin X hx).trans hb⟩

theorem successful_iff (h : CutCover F Z) (inside : W → W → Prop) :
    Successful inside (net F Z) K c ↔ Successful inside F K c := by
  constructor
  · rintro ⟨hi, Y, hy, hb⟩
    exact ⟨hi, Y.map (embed Z), (isCut_iff Y).mp hy, by simpa using hb⟩
  · rintro ⟨hi, X, hx, hb⟩
    obtain ⟨Y, hy, hb'⟩ := (budget_iff h X.card).mpr ⟨X, hx, le_rfl⟩
    exact ⟨hi, Y, hy, hb'.trans_lt hb⟩

theorem minimumChoice_iff (h : CutCover F Z) (inside : W → W → Prop) :
    MinimumChoice inside (net F Z) K c ↔ MinimumChoice inside F K c := by
  constructor
  · exact fun a => ⟨(successful_iff h inside).mp a.success,
      fun L d b => a.least L d ((successful_iff h inside).mpr b)⟩
  · exact fun a => ⟨(successful_iff h inside).mpr a.success,
      fun L d b => a.least L d ((successful_iff h inside).mp b)⟩

variable [DecidableEq H] [Fintype W] [Fintype H]

/-- One canonical torso cut extends to a coloring on the original graph. -/
theorem canonical (G : Instance W H) (hg : Enumerates G) {k : ℕ}
    (hm : Fintype.card W = k + 1) (hz : CutCover (original G) Z) (h : solves G k) :
    ∃ K c D, MinimumChoice G.inside (net (original G) Z) K c ∧
      Canonical (net (original G) Z) K c D ∧ D.card + 1 = K.card ∧
      Extends G K c (liftSet Z D) := by
  obtain ⟨K, c, hK⟩ := exists_minimumChoice ((solves_iff_successful G hg hm).mp h)
  have hK' := (minimumChoice_iff hz G.inside).mpr hK
  obtain ⟨D, hc, hd⟩ := hK'.exists_canonical (shape (original_shape G))
  refine ⟨K, c, D, hK', hc, hd, (interior_iff_extends G _).mp ?_⟩
  simpa only [map_interior] using (isCut_iff _).mp hc.cut

end OCT.Torso

