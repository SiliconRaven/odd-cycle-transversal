import Closest
import Compression
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Find

/-! §§2–3. Ports are deletable. The combinatorics of minimum choices
applies also to a torso, which may have direct source-to-sink edges. -/
namespace OCT.Network

/-- Row-column pattern E. A closed side is equivalent to absence of a path
from the active ports Q to the targets X after deleting Y. -/
def Blocked {U P : Type*} (E : U → U ⊕ P → Prop) (X : Finset U)
    (Q : Finset P) (Y : Finset (U ⊕ P)) : Prop :=
  ∃ R : U ⊕ P → Prop, (∀ p ∈ Q, Sum.inr p ∉ Y → R (.inr p)) ∧
    (∀ u v, E v u → R u → Sum.inl v ∉ Y → R (.inl v)) ∧
    (∀ x ∈ X, ¬ R (.inl x))

abbrev Port (W : Type) := W × Bool
abbrev Vertex (W H : Type) := H ⊕ (Port W ⊕ Port W)
variable {W H : Type}

abbrev src (p : Port W) : Vertex W H := .inr (.inl p)
abbrev snk (p : Port W) : Vertex W H := .inr (.inr p)

structure Shape (E : Vertex W H → Vertex W H → Prop) : Prop where
  source : ∀ u p, ¬ E u (src p)
  sink : ∀ p v, ¬ E (snk p) v

def original (G : Instance W H) : Vertex W H → Vertex W H → Prop
  | .inl u, .inl v => G.outside u v ∨ G.outside v u
  | .inr (.inl p), .inl v => G.cross p.1 v ∧ G.base v = p.2
  | .inl v, .inr (.inr p) => G.cross p.1 v ∧ G.base v = p.2
  | _, _ => False

theorem original_shape (G : Instance W H) : Shape (original G) := by
  constructor
  · rintro (u | (p | p)) q <;> simp [original]
  · rintro q (u | (p | p)) <;> simp [original]

def ProperOn (inside : W → W → Prop) (K : Finset W) (c : W → Bool) : Prop :=
  ∀ u v, inside u v → u ∈ K → v ∈ K → c u ≠ c v

variable [DecidableEq W]

def sources (K : Finset W) (c : W → Bool) : Finset (Port W) :=
  K.image (fun w => (w, c w))

def sinks (K : Finset W) (c : W → Bool) : Finset (Port W) :=
  sources K (fun w => !(c w))

@[simp] theorem mem_sources {K : Finset W} {c : W → Bool} {w : W} {b : Bool} :
    (w, b) ∈ sources K c ↔ w ∈ K ∧ c w = b := by
  simp [sources]

@[simp] theorem mem_sinks {K : Finset W} {c : W → Bool} {w : W} {b : Bool} :
    (w, b) ∈ sinks K c ↔ w ∈ K ∧ (!c w) = b := by
  simp [sinks]

@[simp] theorem card_sources (K : Finset W) (c : W → Bool) :
    (sources K c).card = K.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

@[simp] theorem card_sinks (K : Finset W) (c : W → Bool) :
    (sinks K c).card = K.card := card_sources K _

def start (K : Finset W) (c : W → Bool) : Vertex W H → Prop
  | .inr (.inl p) => p ∈ sources K c
  | _ => False

def finish (K : Finset W) (c : W → Bool) : Vertex W H → Prop
  | .inr (.inr p) => p ∈ sinks K c
  | _ => False

def interior (X : Finset H) : Finset (Vertex W H) := X.disjSum ∅

def IsCut (E : Vertex W H → Vertex W H → Prop) (K : Finset W) (c : W → Bool)
    (X : Finset (Vertex W H)) : Prop :=
  Closest.Cut E (start K c) (finish K c) (· ∈ X)

def Successful (inside : W → W → Prop) (E : Vertex W H → Vertex W H → Prop)
    (K : Finset W) (c : W → Bool) : Prop :=
  ProperOn inside K c ∧ ∃ X, IsCut E K c X ∧ X.card < K.card

structure MinimumChoice (inside : W → W → Prop)
    (E : Vertex W H → Vertex W H → Prop) (K : Finset W) (c : W → Bool) : Prop where
  success : Successful inside E K c
  least : ∀ K' c', Successful inside E K' c' → K.card ≤ K'.card

variable {inside : W → W → Prop} {E : Vertex W H → Vertex W H → Prop}
variable {K : Finset W} {c : W → Bool} {X : Finset (Vertex W H)}

theorem exists_minimumChoice (h : ∃ K c, Successful inside E K c) :
    ∃ K c, MinimumChoice inside E K c := by
  classical
  have h' : ∃ n, ∃ K c, Successful inside E K c ∧ K.card = n := by
    obtain ⟨K,c,h⟩ := h
    exact ⟨K.card,K,c,h,rfl⟩
  obtain ⟨K,c,hK,hcard⟩ := Nat.find_spec h'
  exact ⟨K,c,hK,fun L d hL => hcard.le.trans (Nat.find_min' h' ⟨L,d,hL,rfl⟩)⟩

private theorem start_mono {L : Finset W} (sub : L ⊆ K) {v : Vertex W H}
    (h : start L c v) : start K c v := by
  rcases v with v | (⟨w,b⟩ | q)
  · exact h
  · exact mem_sources.mpr ⟨sub (mem_sources.mp h).1, (mem_sources.mp h).2⟩
  · exact h

private theorem finish_mono {L : Finset W} (sub : L ⊆ K) {v : Vertex W H}
    (h : finish L c v) : finish K c v := by
  rcases v with v | (p | ⟨w,b⟩)
  · exact h
  · exact h
  · exact mem_sinks.mpr ⟨sub (mem_sinks.mp h).1, (mem_sinks.mp h).2⟩

theorem IsCut.restrict (cut : IsCut E K c X) {L : Finset W} (sub : L ⊆ K) :
    IsCut E L c X := by
  intro v path f
  apply cut v _ (finish_mono sub f)
  clear f
  induction path with
  | start s d => exact .start (start_mono sub s) d
  | step _ e d ih => exact .step ih e d

theorem MinimumChoice.cut_bound (h : MinimumChoice inside E K c)
    (cut : IsCut E K c X) : K.card ≤ X.card + 1 := by
  by_contra! bad
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  have hc := Finset.card_erase_add_one hw
  have smaller := h.least (K.erase w) c
    ⟨fun u v e hu hv => h.success.1 u v e (Finset.mem_of_mem_erase hu)
      (Finset.mem_of_mem_erase hv),
     X,cut.restrict (Finset.erase_subset _ _),by omega⟩
  omega

variable [DecidableEq H]

/-- An inactive source can never be reached. An inactive sink cannot
be used to get to another vertex. -/
private theorem IsCut.erase_port (cut : IsCut E K c X) (s : Shape E)
    (p : Port W ⊕ Port W) (hs : ¬ start (H := H) K c (.inr p))
    (hf : ¬ finish (H := H) K c (.inr p)) : IsCut E K c (X.erase (.inr p)) := by
  have transfer : ∀ v, Closest.Reach E (start K c) (· ∈ X.erase (.inr p)) v →
      Closest.Reach E (start K c) (· ∈ X) v ∨
        (v = Sum.inr p ∧ ∀ z, ¬ E v z) := by
    intro v path
    induction path with
    | @start v hv hd =>
      exact .inl (.start hv (fun h => hd (Finset.mem_erase.mpr
        ⟨fun he => hs (he ▸ hv),h⟩)))
    | @step u v _ e hd ih =>
      rcases ih with ih | ⟨_,hn⟩
      · by_cases hv : v = Sum.inr p
        · subst v
          cases p with
          | inl p => exact (s.source u p e).elim
          | inr p => exact .inr ⟨rfl,s.sink p⟩
        · exact .inl (.step ih e (fun h => hd (Finset.mem_erase.mpr ⟨hv,h⟩)))
      · exact (hn _ e).elim
  intro v path hv
  rcases transfer v path with h | ⟨he,_⟩
  · exact cut v h hv
  · exact hf (he ▸ hv)

theorem MinimumChoice.tight_interior (h : MinimumChoice inside E K c)
    (s : Shape E) (cut : IsCut E K c X) (small : X.card < K.card) :
    X.card + 1 = K.card ∧ X = interior X.toLeft := by
  have lower := h.cut_bound cut
  refine ⟨by omega, ?_⟩
  have noport (p : Port W ⊕ Port W) : Sum.inr p ∉ X := by
    intro hp
    let w := Sum.elim Prod.fst Prod.fst p
    let L := K.erase w
    have sub : L ⊆ K := Finset.erase_subset _ _
    have hs : ¬ start (H := H) L c (.inr p) := by
      rcases p with ⟨u,b⟩ | ⟨u,b⟩ <;> simp [start,L,w]
    have hf : ¬ finish (H := H) L c (.inr p) := by
      rcases p with ⟨u,b⟩ | ⟨u,b⟩ <;> simp [finish,L,w]
    have erased := (cut.restrict sub).erase_port s p hs hf
    have hc := Finset.card_erase_add_one hp
    by_cases hw : w ∈ K
    · have hl : L.card + 1 = K.card := Finset.card_erase_add_one hw
      have hh := h.least L c
        ⟨fun u v e hu hv => h.success.1 u v e (sub hu) (sub hv),_,erased,by omega⟩
      omega
    · have hl : L = K := Finset.erase_eq_of_notMem hw
      rw [hl] at erased
      have hh := h.cut_bound erased
      omega
  ext v
  cases v <;> simp [interior,noport]

/-- An extension colors the surviving vertices of H and respects all
its incidences with retained vertices of W. -/
def Extends (G : Instance W H) (K : Finset W) (c : W → Bool) (D : Finset H) : Prop :=
  ∃ t : H → Bool,
    (∀ u v, G.outside u v → u ∉ D → v ∉ D → t u ≠ t v) ∧
    (∀ u v, G.cross u v → u ∈ K → v ∉ D → c u ≠ t v)

omit [DecidableEq H] in
theorem interior_iff_extends (G : Instance W H) (D : Finset H) :
    IsCut (original G) K c (interior D) ↔ Extends G K c D := by
  classical
  let R := Closest.Reach (original G) (start K c) (· ∈ interior D)
  constructor
  · intro cut
    refine ⟨fun v => if R (.inl v) then !(G.base v) else G.base v, ?_, ?_⟩
    · intro u v e hu hv
      have eqv : R (.inl u) ↔ R (.inl v) :=
        ⟨fun r => .step r (Or.inl e) (by simpa [interior] using hv),
         fun r => .step r (Or.inr e) (by simpa [interior] using hu)⟩
      have h := G.bipartite u v e
      by_cases b : R (.inl v) <;> simp [eqv, b, h]
    · intro u v e hu hv
      by_cases h : G.base v = c u
      · have a : R (src (u,c u)) := .start (mem_sources.mpr ⟨hu,rfl⟩) (by simp [interior])
        have b : R (.inl v) := .step a ⟨e,h⟩ (by simpa [interior] using hv)
        simp [b,h]
      · have hn : G.base v = !(c u) := by
          exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ h
        have b : ¬ R (.inl v) := fun r =>
          cut (snk (u,!c u)) (.step r ⟨e,hn⟩ (by simp [interior]))
            (mem_sinks.mpr ⟨hu,rfl⟩)
        simpa [b] using Ne.symm h
  · rintro ⟨t, ht, hc⟩
    let side : Vertex W H → Prop
      | .inl u => u ∉ D ∧ G.base u ≠ t u
      | .inr (.inl p) => p ∈ sources K c
      | .inr (.inr p) => p ∉ sinks K c
    have reach : ∀ v, R v → side v := by
      intro v path
      induction path with
      | @start v hp hd =>
        rcases v with u | (p | p)
        · exact hp.elim
        · exact hp
        · exact hp.elim
      | @step u v _ e hd ih =>
        rcases u with u | (⟨w,b⟩ | p) <;> rcases v with v | (p | ⟨w',b'⟩)
        · have hv : v ∉ D := by simpa [interior] using hd
          have hb : G.base u ≠ G.base v := e.elim (G.bipartite u v)
            (fun f => (G.bipartite v u f).symm)
          have hh : t u ≠ t v := e.elim (fun f => ht u v f ih.1 hv)
            (fun f => (ht v u f hv ih.1).symm)
          exact ⟨hv, (show ∀ a b c d : Bool, a ≠ b → c ≠ d → a ≠ c → b ≠ d
            by decide) _ _ _ _ hb hh ih.2⟩
        · exact e.elim
        · intro hp
          obtain ⟨hw,hb⟩ := mem_sinks.mp hp
          have hh := hc w' u e.1 hw ih.1
          exact (show ∀ a b c : Bool, b = !a → a ≠ c → b ≠ c → False by decide)
            _ _ _ (e.2.trans hb.symm) hh ih.2
        · obtain ⟨hw,hb⟩ := mem_sources.mp ih
          have hv : v ∉ D := by simpa [interior] using hd
          exact ⟨hv, (e.2.trans hb.symm).symm ▸ hc w v e.1 hw hv⟩
        all_goals exact e.elim
    rintro (u | (p | q)) path hf
    · exact hf
    · exact hf
    · exact reach _ path hf

section Budget
variable [Fintype W] [Fintype H]

/-- The list model of Compression counts each vertex exactly once. -/
structure Enumerates (G : Instance W H) : Prop where
  wnodup : G.w.Nodup
  hnodup : G.h.Nodup
  wtotal : G.w.toFinset = Finset.univ
  htotal : G.h.toFinset = Finset.univ

theorem cost_filter {V : Type} [DecidableEq V] (l : List V) (nd : l.Nodup)
    (d : V → Bool) : cost l d = (l.toFinset.filter (fun v => d v = true)).card := by
  induction l with
  | nil => simp [cost]
  | cons v vs ih =>
    have hn : v ∉ vs.toFinset.filter (fun a => d a = true) := by simp [(List.nodup_cons.mp nd).1]
    rw [List.toFinset_cons, Finset.filter_insert]
    have h := ih nd.of_cons
    simp only [cost, List.map_cons, List.sum_cons] at *
    cases d v <;> simp [hn,h,Nat.add_comm]

/-- Recover a solution with all its interior deletions in the given region. -/
theorem restricted (G : Instance W H) (hg : Enumerates G) {k : ℕ} {D J : Finset H}
    (hi : ProperOn G.inside K c) (ext : Extends G K c D)
    (hb : Fintype.card W - K.card + D.card ≤ k) (sub : D ⊆ J) :
    ∃ (d c : W → Bool) (x t : H → Bool),
      cost G.w d + cost G.h x ≤ k ∧ proper G.inside d c ∧ proper G.outside x t ∧
      (∀ u v, G.cross u v → d u = false → x v = false → c u ≠ t v) ∧
      (∀ v, v ∉ J → x v = false) := by
  obtain ⟨t,ho,hc⟩ := ext
  let d := fun w => decide (w ∉ K)
  let x := fun v => decide (v ∈ D)
  have eq : Finset.univ.filter (fun w => d w = true) = Finset.univ \ K := by
    ext w; simp [d]
  have eq' : Finset.univ.filter (fun v => x v = true) = D := by ext v; simp [x]
  refine ⟨d,c,x,t,?_,?_,?_,?_,?_⟩
  · rw [cost_filter _ hg.wnodup, cost_filter _ hg.hnodup, hg.wtotal, hg.htotal, eq, eq',
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    exact hb
  · simpa [proper,ProperOn,d] using hi
  · simpa [proper,x] using ho
  · simpa [d,x] using hc
  · intro v hv
    have hd : v ∉ D := fun h => hv (sub h)
    simp [x,hd]

theorem solves_iff_interior (G : Instance W H) (hg : Enumerates G) (k : ℕ) :
    solves G k ↔ ∃ K c D, ProperOn G.inside K c ∧ IsCut (original G) K c (interior D) ∧
      Fintype.card W - K.card + D.card ≤ k := by
  constructor
  · rintro ⟨d,c,x,t,hb,hi,ho,hc⟩
    let K := Finset.univ.filter (fun w => d w = false)
    let D := Finset.univ.filter (fun v => x v = true)
    have keep (w) : w ∈ K ↔ d w = false := by simp [K]
    have live (v) : v ∉ D ↔ x v = false := by simp [D]
    have eq : Finset.univ.filter (fun w => d w = true) = Finset.univ \ K := by
      ext w; simp [K]
    rw [cost_filter _ hg.wnodup, cost_filter _ hg.hnodup, hg.wtotal, hg.htotal, eq,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hb
    refine ⟨K,c,D,?_, (interior_iff_extends G D).mpr ⟨t,?_,?_⟩,hb⟩
    · exact fun u v e hu hv => hi u v e ((keep u).mp hu) ((keep v).mp hv)
    · exact fun u v e hu hv => ho u v e ((live u).mp hu) ((live v).mp hv)
    · exact fun u v e hu hv => hc u v e ((keep u).mp hu) ((live v).mp hv)
  · rintro ⟨K,c,D,hi,cut,hb⟩
    obtain ⟨d,c',x,t,hb',hi',ho,hc,_⟩ :=
      restricted G hg hi ((interior_iff_extends G D).mp cut) hb (J := D) (fun _ h => h)
    exact ⟨d,c',x,t,hb',hi',ho,hc⟩

theorem solves_iff_successful (G : Instance W H) (hg : Enumerates G) {k : ℕ}
    (hm : Fintype.card W = k + 1) :
    solves G k ↔ ∃ K c, Successful G.inside (original G) K c := by
  rw [solves_iff_interior G hg]
  constructor
  · rintro ⟨K,c,D,hi,cut,hb⟩
    refine ⟨K,c,hi,_,cut,?_⟩
    simp only [interior, Finset.card_disjSum, Finset.card_empty, Nat.add_zero]
    omega
  · intro h
    obtain ⟨K,c,h⟩ := exists_minimumChoice h
    obtain ⟨X,cut,hb⟩ := h.success.2
    obtain ⟨he,hi⟩ := h.tight_interior (original_shape G) cut hb
    rw [hi] at cut he
    have hk := Finset.card_le_univ K
    simp only [interior, Finset.card_disjSum, Finset.card_empty, Nat.add_zero] at he
    exact ⟨K,c,X.toLeft,h.success.1,cut,by omega⟩
end Budget

/-- A minimum interior cut whose reachable side is inclusion-minimal
among all cuts of at most this size, including deletions of endpoints. -/
structure Canonical (E : Vertex W H → Vertex W H → Prop)
    (K : Finset W) (c : W → Bool) (D : Finset H) : Prop where
  cut : IsCut E K c (interior D)
  minimum : ∀ Y, IsCut E K c Y → D.card ≤ Y.card
  closest : ∀ Y : Finset (Vertex W H), Y.card ≤ D.card → IsCut E K c Y →
    (∀ v, Closest.Reach E (start K c) (· ∈ Y) v →
      Closest.Reach E (start K c) (· ∈ interior D) v) →
    (∀ v, Closest.Reach E (start K c) (· ∈ interior D) v →
      Closest.Reach E (start K c) (· ∈ Y) v)

theorem MinimumChoice.exists_canonical [Fintype W] [Fintype H]
    (h : MinimumChoice inside E K c) (s : Shape E) :
    ∃ D, Canonical E K c D ∧ D.card + 1 = K.card := by
  classical
  let side := fun Y : Finset (Vertex W H) =>
    Finset.univ.filter (Closest.Reach E (start K c) (· ∈ Y))
  have hh : ∃ n, ∃ Y, IsCut E K c Y ∧ Y.card < K.card ∧ (side Y).card = n := by
    obtain ⟨Y,hy,hc⟩ := h.success.2
    exact ⟨_,Y,hy,hc,rfl⟩
  obtain ⟨Y,hy,hc,eq⟩ := Nat.find_spec hh
  obtain ⟨ht,he⟩ := h.tight_interior s hy hc
  rw [he] at ht hy eq
  simp only [interior, Finset.card_disjSum, Finset.card_empty, Nat.add_zero] at ht
  refine ⟨Y.toLeft, ⟨hy,?_,?_⟩,ht⟩
  · intro Z hz
    have := h.cut_bound hz
    omega
  · intro Z hb hz sub
    have le : (side (interior Y.toLeft)).card ≤ (side Z).card :=
      eq.le.trans (Nat.find_min' hh ⟨Z,hz,by omega,rfl⟩)
    have incl : side Z ⊆ side (interior Y.toLeft) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub v (Finset.mem_filter.mp hv).2⟩
    have back := (Finset.eq_of_subset_of_card_le incl le).symm.subset
    intro v hv
    exact (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))).2

variable {D : Finset H}

theorem Canonical.extra (h : Canonical E K c D) {x : H} (hx : x ∈ D)
    {Y : Finset (Vertex W H)} (hy : Y.card ≤ D.card)
    (blocks : Closest.Cut E (start K c) (· ∈ interior D) (· ∈ Y)) :
    ∃ u, Closest.Reach E (start K c) (· ∈ Y) u ∧ E u (.inl x) := by
  let allowed := fun z : Vertex W H → Prop =>
    ∃ Z : Finset (Vertex W H), Z.card ≤ D.card ∧ z = (· ∈ Z)
  apply Closest.extra_target E (start K c) allowed h.cut _ (x := .inl x) (fun hf => hf) _
    (· ∈ Y) ⟨Y, hy, rfl⟩ blocks
  · rintro _ ⟨Z,hz,rfl⟩
    exact h.closest Z hz
  · intro hc
    have hc' : IsCut E K c ((interior D).erase (.inl x)) := by
      simpa only [IsCut, Finset.mem_erase, and_comm] using hc
    have hb := h.minimum _ hc'
    have he := Finset.card_erase_add_one (show Sum.inl x ∈ interior (W := W) D
      by simpa [interior] using hx)
    have hd : (interior (W := W) D).card = D.card := by simp [interior]
    omega

/-- The list of reachable interior vertices is only needed in the proof. -/
noncomputable def reachable [Fintype H] (E : Vertex W H → Vertex W H → Prop)
    (K : Finset W) (c : W → Bool) (D : Finset H) : Finset H := by
  classical
  exact Finset.univ.filter (fun u => Closest.Reach E (start K c) (· ∈ interior D) (.inl u))

omit [DecidableEq H] in
@[simp] theorem mem_reachable [Fintype H] {u : H} :
    u ∈ reachable E K c D ↔ Closest.Reach E (start K c) (· ∈ interior D) (.inl u) := by
  classical simp [reachable]

private theorem not_deleted {V : Type} {e : V → V → Prop} {p g : V → Prop} {u : V}
    (h : Closest.Reach e p g u) : ¬ g u := by cases h <;> assumption

omit [DecidableEq H] in
theorem reachable_disjoint [Fintype H] : Disjoint (reachable E K c D) D := by
  apply Finset.disjoint_left.mpr
  intro u hu
  simpa [interior] using not_deleted (mem_reachable.mp hu)

omit [DecidableEq H] in
theorem reachable_step [Fintype H] {u v : H} (hu : u ∈ reachable E K c D)
    (e : E (.inl u) (.inl v)) (hv : v ∉ D) : v ∈ reachable E K c D :=
  mem_reachable.mpr (.step (mem_reachable.mp hu) e (by simpa [interior] using hv))

omit [DecidableEq H] in
theorem IsCut.no_sink [Fintype H] (h : IsCut E K c (interior D))
    {u : H} (hu : u ∈ reachable E K c D) {q} (hq : q ∈ sinks K c) :
    ¬ E (.inl u) (snk q) :=
  fun e => h _ (.step (mem_reachable.mp hu) e (by simp [interior])) hq

omit [DecidableEq H] in
theorem IsCut.no_direct (h : IsCut E K c (interior D))
    {p q} (hp : p ∈ sources K c) (hq : q ∈ sinks K c) : ¬ E (src p) (snk q) :=
  fun e => h _ (.step (.start (v := src p) hp (by simp [interior])) e (by simp [interior])) hq

/-- These patterns include the free diagonal. Columns are predecessors.
The forward rows are split into originals and sink-only copies. -/
def forward (E : Vertex W H → Vertex W H → Prop)
    (v : H ⊕ H) (u : (H ⊕ H) ⊕ Port W) : Prop :=
  u = .inl v ∨
  match u with
  | .inl (.inl a) => E (.inl a) (.inl (Sum.elim id id v))
  | .inl (.inr _) => False
  | .inr p => E (src p) (.inl (Sum.elim id id v))

def reverse (E : Vertex W H → Vertex W H → Prop) (v : H) (u : H ⊕ Port W) : Prop :=
  u = .inl v ∨
  match u with
  | .inl a => E (.inl v) (.inl a)
  | .inr p => E (.inl v) (snk p)

private def onForward (R : (H ⊕ H) ⊕ Port W → Prop) : Vertex W H → Prop
  | .inl u => R (.inl (.inl u))
  | .inr (.inl p) => R (.inr p)
  | .inr (.inr _) => True

private def forwardDeleted (Y : Finset ((H ⊕ H) ⊕ Port W)) : Finset (Vertex W H) :=
  Y.toLeft.toLeft.disjSum (Y.toRight.disjSum ∅)

omit [DecidableEq H] in
private theorem project_forward (s : Shape E) {T : Finset H} {Y}
    (b : Blocked (forward E) (D.disjSum T) (sources K c) Y) :
    Closest.Cut E (start K c) (· ∈ interior D) (· ∈ forwardDeleted Y) ∧
      ∀ x ∈ T, (∃ u, Closest.Reach E (start K c) (· ∈ forwardDeleted Y) u ∧ E u (.inl x)) →
        x ∈ Y.toLeft.toRight := by
  obtain ⟨R,hp,he,ht⟩ := b
  have step (u) (v : H ⊕ H) (e : E u (.inl (Sum.elim id id v)))
      (r : onForward R u) (hd : Sum.inl v ∉ Y) : R (.inl v) := by
    rcases u with u | (p | q)
    · exact he (.inl (.inl u)) v (Or.inr e) r hd
    · exact he (.inr p) v (Or.inr e) r hd
    · exact (s.sink q _ e).elim
  have reach : ∀ v, Closest.Reach E (start K c) (· ∈ forwardDeleted Y) v →
      onForward R v := by
    intro v path
    induction path with
    | @start v hv hd =>
      rcases v with u | (p | q)
      · exact hv.elim
      · exact hp p hv (by simpa [forwardDeleted] using hd)
      · exact hv.elim
    | @step u v _ e hd ih =>
      rcases v with v | (p | q)
      · exact step u (.inl v) e ih (by simpa [forwardDeleted] using hd)
      · exact (s.source u p e).elim
      · trivial
  constructor
  · rintro (u | p) path hd
    · exact ht (.inl u) (by simpa [interior] using hd) (reach _ path)
    · simp [interior] at hd
  · rintro x hx ⟨u,path,e⟩
    by_contra hd
    exact ht (.inr x) (by simpa using hx)
      (step u (.inr x) e (reach _ path) (by simpa using hd))

omit [DecidableEq H] in
private theorem Canonical.bound (h : Canonical E K c D) {Y : Finset (Vertex W H)}
    (blocks : Closest.Cut E (start K c) (· ∈ interior D) (· ∈ Y)) :
    D.card ≤ Y.card := by
  apply h.minimum
  intro v path
  apply h.cut
  induction path with
  | start hv hd => exact .start hv (blocks _ (.start hv hd))
  | step prev e hd ih => exact .step ih e (blocks _ (.step prev e hd))

omit [DecidableEq W] [DecidableEq H] in
private theorem card_forwardDeleted (Y : Finset ((H ⊕ H) ⊕ Port W)) :
    (forwardDeleted Y).card + Y.toLeft.toRight.card = Y.card := by
  have := Finset.card_toLeft_add_card_toRight (u := Y)
  have := Finset.card_toLeft_add_card_toRight (u := Y.toLeft)
  simp only [forwardDeleted, Finset.card_disjSum, Finset.card_empty, Nat.add_zero]
  omega

omit [DecidableEq H] in
theorem Canonical.forward (h : Canonical E K c D) (s : Shape E) :
    ∀ Y, Blocked (Network.forward E) (D.disjSum ∅) (sources K c) Y →
      (D.disjSum (∅ : Finset H)).card ≤ Y.card := by
  intro Y b
  have := h.bound (project_forward s b).1
  have := card_forwardDeleted Y
  simp only [Finset.card_disjSum, Finset.card_empty, Nat.add_zero]
  omega

theorem Canonical.forward_extra (h : Canonical E K c D) (s : Shape E)
    {x : H} (hx : x ∈ D) :
    ∀ Y, Blocked (Network.forward E) (D.disjSum {x}) (sources K c) Y →
      (D.disjSum {x}).card ≤ Y.card := by
  intro Y b
  obtain ⟨blocks,copy⟩ := project_forward s b
  have low := h.bound blocks
  have eq := card_forwardDeleted Y
  simp only [Finset.card_disjSum, Finset.card_singleton]
  by_contra! bad
  have pred := h.extra hx (by omega) blocks
  have pos := Finset.card_pos.mpr ⟨x,copy x (by simp) pred⟩
  omega

omit [DecidableEq H] in
theorem forward_blocked [Fintype H] {x : H} (hx : x ∉ D)
    (hv : x ∉ reachable E K c D) :
    ∃ Y, Blocked (forward E) (D.disjSum {x}) (sources K c) Y ∧
      Y.card < (D.disjSum {x}).card := by
  let side : (H ⊕ H) ⊕ Port W → Prop
    | .inl (.inl a) => a ∈ reachable E K c D
    | .inl (.inr a) => a ≠ x
    | .inr p => p ∈ sources K c
  let Y : Finset ((H ⊕ H) ⊕ Port W) := (D.disjSum ∅).disjSum ∅
  refine ⟨Y, ⟨side,fun p hp _ => hp,?_,?_⟩, by simp [Y]⟩
  · intro u v e r hd
    rcases e with eq | e
    · exact eq ▸ r
    have go (live : Sum.elim id id v ∉ D) : Sum.elim id id v ∈ reachable E K c D := by
      rcases u with (u | u) | p
      · exact reachable_step r e live
      · exact e.elim
      · exact mem_reachable.mpr (.step (.start (v := src p) r (by simp [interior])) e
          (by simpa [interior] using live))
    rcases v with v | v
    · exact go (by simpa [Y] using hd)
    · intro eq
      subst v
      exact hv (go hx)
  · rintro (v | v) hm r
    · exact Finset.disjoint_left.mp reachable_disjoint r (by simpa using hm)
    · exact r (by simpa using hm)

omit [DecidableEq H] in
theorem Canonical.reverse (h : Canonical E K c D) (s : Shape E) :
    ∀ Y, Blocked (Network.reverse E) D (sinks K c) Y → D.card ≤ Y.card := by
  rintro Y ⟨R,hq,he,ht⟩
  let Z : Finset (Vertex W H) := Y.toLeft.disjSum (Finset.disjSum ∅ Y.toRight)
  let side : Vertex W H → Prop
    | .inl u => R (.inl u)
    | .inr (.inl _) => True
    | .inr (.inr q) => R (.inr q)
  have free : ∀ v, side v → v ∉ interior D := by
    rintro (u | p) r hd
    · exact ht u (by simpa [interior] using hd) r
    · simp [interior] at hd
  have back : ∀ u v, E u v → u ∉ Z → side v → side u := by
    rintro (u | (p | q)) v e hu rv
    · have nd : Sum.inl u ∉ Y := by simpa [Z] using hu
      rcases v with v | (p | q)
      · exact he (.inl v) u (.inr e) rv nd
      · exact (s.source _ p e).elim
      · exact he (.inr q) u (.inr e) rv nd
    · trivial
    · exact (s.sink q _ e).elim
  have transfer : ∀ v, Closest.Reach E (start K c) (· ∈ Z) v → side v →
      Closest.Reach E (start K c) (· ∈ interior D) v := by
    intro v path
    induction path with
    | start hv _ => exact fun rv => .start hv (free _ rv)
    | step prev e _ ih =>
      exact fun rv => .step (ih (back _ _ e (not_deleted prev) rv)) e (free _ rv)
  have sep : IsCut E K c Z := by
    rintro (u | (p | q)) path f
    · exact f
    · exact f
    · have live : Sum.inr q ∉ Y := by simpa [Z] using not_deleted path
      exact h.cut _ (transfer _ path (hq q f live)) f
  simpa only [Z, Finset.card_disjSum, Finset.card_empty, Nat.zero_add,
    Finset.card_toLeft_add_card_toRight] using h.minimum Z sep

end OCT.Network
