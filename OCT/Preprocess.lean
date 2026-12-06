import OCT.Solver

/-! Section 2. The external deterministic cut-cover theorem of
[Koana and Kumabe, Theorem 1.2](https://arxiv.org/html/2609.29141v1)
is stated on Boolean adjacency tables, independently of OCT. The reduction
uses one call on the full port universes. No choice of colors is enumerated. -/

namespace OCT.Preprocess

open Network Finset

abbrev Procedure := (n : Nat) → Closure.Table n → Finset (Fin n) → Finset (Fin n) → Finset (Fin n)
abbrev Cost := (n : Nat) → Closure.Table n → Finset (Fin n) → Finset (Fin n) → Nat

def Loopless {n} (E : Closure.Table n) : Prop := ∀ i, Closure.read E i i = false

/-- Deletion includes possible path endpoints. A surviving source reaches
itself and propagates reachability along surviving directed edges. -/
def Cut {n} (E : Closure.Table n) (A B X : Finset (Fin n)) : Prop :=
  Closest.Cut (fun i j => Closure.read E i j = true) (· ∈ A) (· ∈ B) (· ∈ X)

/-- The external procedure works for every pair of disjoint terminal sets;
one output contains a minimum cut for every pair of active subsets. -/
def Spec (p : Procedure) (c : Nat) : Prop :=
  ∀ n (E : Closure.Table n) (S T : Finset (Fin n)), Loopless E → Disjoint S T →
    let Z := p n E S T
    S ∪ T ⊆ Z ∧ Z.card ≤ c*(S.card+T.card)^3 ∧
      ∀ A ⊆ S, ∀ B ⊆ T, ∃ X ⊆ Z, Cut E A B X ∧ ∀ Y, Cut E A B Y → X.card ≤ Y.card

def Polynomial (ticks : Cost) (a : Nat) : Prop :=
  ∀ n (E : Closure.Table n) (S T : Finset (Fin n)), Loopless E → Disjoint S T →
    ticks n E S T ≤ (2+n)^a

private theorem transport {α β : Type} (e : α ≃ β)
    {E : α → α → Prop} {F : β → β → Prop} {A B : α → Prop} {P Q : β → Prop}
    (edges : ∀ u v, E u v ↔ F (e u) (e v))
    (starts : ∀ u, A u ↔ P (e u)) (ends : ∀ u, B u ↔ Q (e u)) (D : Finset α) :
    Closest.Cut E A B (· ∈ D) ↔ Closest.Cut F P Q (· ∈ D.map e.toEmbedding) := by
  have out (u : α) (h : Closest.Reach E A (· ∈ D) u) :
      Closest.Reach F P (· ∈ D.map e.toEmbedding) (e u) := by
    induction h with
    | start hs hd => exact .start ((starts _).mp hs) (by simpa using hd)
    | step _ he hd ih => exact .step ih ((edges _ _).mp he) (by simpa using hd)
  have back (v : β) (h : Closest.Reach F P (· ∈ D.map e.toEmbedding) v) :
      Closest.Reach E A (· ∈ D) (e.symm v) := by
    induction h with
    | start hs hd => exact .start ((starts _).mpr (by simpa)) (by simpa using hd)
    | step _ he hd ih => exact .step ih ((edges _ _).mpr (by simpa)) (by simpa using hd)
  constructor
  · intro h u hu he
    exact h _ (back u hu) ((ends _).mpr (by simpa))
  · intro h u hu he
    exact h _ (out u hu) ((ends u).mp he)

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) (hg : Enumerates G)

def source : Port W ↪ Fin (Weights.dim W H) :=
  (Function.Embedding.inl.trans Function.Embedding.inr).trans
    (Weights.vertices G hg).symm.toEmbedding

def sink : Port W ↪ Fin (Weights.dim W H) :=
  (Function.Embedding.inr.trans Function.Embedding.inr).trans
    (Weights.vertices G hg).symm.toEmbedding

def S := Finset.univ.map (source G hg)
def T := Finset.univ.map (sink G hg)

theorem disjoint : Disjoint (S G hg) (T G hg) := by
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  obtain ⟨p,_,rfl⟩ := mem_map.mp h₁
  obtain ⟨q,_,eq⟩ := mem_map.mp h₂
  have bad := (Weights.vertices G hg).symm.injective eq
  cases bad

theorem terminal_count : (S G hg).card + (T G hg).card = 4*Fintype.card W := by
  simp [S,T,Port,Fintype.card_prod]
  omega

private theorem start_iff (K : Finset W) (c : W → Bool) (i : Fin (Weights.dim W H)) :
    i ∈ (sources K c).map (source G hg) ↔ start K c (Weights.vertices G hg i) := by
  obtain ⟨v,rfl⟩ := (Weights.vertices G hg).symm.surjective i
  rcases v with v | (p | q) <;> simp [source, start, mem_map]

private theorem finish_iff (K : Finset W) (c : W → Bool) (i : Fin (Weights.dim W H)) :
    i ∈ (sinks K c).map (sink G hg) ↔ finish K c (Weights.vertices G hg i) := by
  obtain ⟨v,rfl⟩ := (Weights.vertices G hg).symm.surjective i
  rcases v with v | (p | q) <;> simp [sink, finish, mem_map]

variable [DecidableRel G.cross] [DecidableRel G.outside]

def adjacency : Closure.Table (Weights.dim W H) :=
  let e := Weights.vertices G hg
  Closure.tabulate (fun i j => decide (original G (e i) (e j)))

theorem loopless : Loopless (adjacency G hg) := by
  intro i
  simp only [adjacency, Closure.read_tabulate, decide_eq_false_iff_not]
  rcases Weights.vertices G hg i with v | (p | q)
  · rintro (e|e) <;> exact G.bipartite _ _ e rfl
  · exact id
  · exact id

theorem cut_iff (K : Finset W) (c : W → Bool) (X : Finset (Fin (Weights.dim W H))) :
    Cut (adjacency G hg) ((sources K c).map (source G hg)) ((sinks K c).map (sink G hg)) X ↔
      IsCut (original G) K c (X.map (Weights.vertices G hg).toEmbedding) :=
  transport (Weights.vertices G hg) (by simp [adjacency]) (start_iff G hg K c)
    (finish_iff G hg K c) X

def output (p : Procedure) := p _ (adjacency G hg) (S G hg) (T G hg)

/-- Keep only original interior vertices. The torso always retains all ports. -/
def wrap (p : Procedure) : Solver.Preprocess :=
  fun _ _ _ _ _ _ G _ _ hg =>
    ((output G hg p).map (Weights.vertices G hg).toEmbedding).toLeft

omit [Fintype H] in
private theorem lift_cut (X Z : Finset (Vertex W H)) (h : X ⊆ Z) :
    ∃ Y : Finset (Vertex W ↥Z.toLeft), Y.map (Torso.embed Z.toLeft) = X := by
  let f := Torso.embed (W := W) Z.toLeft
  refine ⟨univ.filter (fun y => f y ∈ X), ?_⟩
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    rcases x with v | p
    · exact ⟨.inl ⟨v,mem_toLeft.mpr (h hx)⟩,hx,rfl⟩
    · exact ⟨.inr p,hx,rfl⟩

theorem covers {p : Procedure} {c : Nat} (hp : Spec p c) : Solver.Covers (wrap p) := by
  intro W H _ _ _ _ G _ _ hg K color
  let e := Weights.vertices G hg
  let Z := (output G hg p).map e.toEmbedding
  let A := (sources K color).map (source G hg)
  let B := (sinks K color).map (sink G hg)
  have a : A ⊆ S G hg := map_subset_map.mpr (subset_univ _)
  have b : B ⊆ T G hg := map_subset_map.mpr (subset_univ _)
  have h := hp _ _ _ _ (loopless G hg) (disjoint G hg)
  obtain ⟨X,hs,hcut,hmin⟩ := h.2.2 A a B b
  obtain ⟨Y,hy⟩ := lift_cut (X.map e.toEmbedding) Z (map_subset_map.mpr hs)
  change ∃ Y : Finset (Vertex W ↥Z.toLeft),
    IsCut (original G) K color (Y.map (Torso.embed Z.toLeft)) ∧
      ∀ D, IsCut (original G) K color D → Y.card ≤ D.card
  refine ⟨Y,hy.symm ▸ (cut_iff G hg K color X).mp hcut,?_⟩
  intro D hd
  let D' := D.map e.symm.toEmbedding
  have eq : D'.map e.toEmbedding = D := by ext x; simp [D']
  have h' := hmin D' ((cut_iff G hg K color _).mpr (eq.symm ▸ hd))
  have len : Y.card = X.card := by simpa using congrArg Finset.card hy
  simpa only [len, D', card_map] using h'

theorem card_le {p : Procedure} {c : Nat} (hp : Spec p c)
    (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Enumerates G) :
    (wrap p W H G hg).card ≤ (64*c)*(Fintype.card W)^3 := by
  have h := (hp _ _ _ _ (loopless G hg) (disjoint G hg)).2.1
  rw [terminal_count] at h
  calc
    _ ≤ ((output G hg p).map (Weights.vertices G hg).toEmbedding).card := card_toLeft_le
    _ = (output G hg p).card := card_map _
    _ ≤ c*(4*Fintype.card W)^3 := h
    _ = _ := by ring

/-- Input encoding, terminal masks and output conversion. -/
def codecCharge (n : Nat) := 64*(n+1)^2

/-- Build the whole Boolean table, then map the two universes and decode
the returned set. Per entry allow full list scans for index conversion
and bounded scalar operations including the edge and base-color queries.
The adjacency table and terminal sets are materialized once. -/
def work (p : Procedure) (ticks : Cost)
    (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Enumerates G)
    (wordCost : Nat) :=
  let n := Weights.dim W H
  let E := adjacency G hg
  let A := S G hg
  let B := T G hg
  let Z := p n E A B
  ticks n E A B + (wordCost+1)*16*(n+1)*(n^2 + A.card + B.card + Z.card + 1) +
    (wordCost+1)*codecCharge n

private theorem poly (n a t s z wordCost : Nat) (ht : t ≤ (2+n)^a)
    (hs : s ≤ n) (hz : z ≤ n) :
    t + (wordCost+1)*16*(n+1)*(n^2 + s + z + 1) + (wordCost+1)*codecCharge n ≤ (2+n+wordCost)^(a+12) := by
  let x := 2+n+wordCost
  have hm : 2 ≤ x := by omega
  have a' : 1 ≤ x^a := Nat.one_le_pow _ _ (by omega)
  have w : 16 ≤ x^4 := (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_left hm _)
  have v : n^2+s+z+1 ≤ x^2 := by
    calc
      _ ≤ n^2 + n + n + 1 := by omega
      _ = (n+1)^2 := by ring
      _ ≤ x^2 := by gcongr; omega
  have a0 : t ≤ x^a := ht.trans (Nat.pow_le_pow_left (by omega) _)
  have charge : (wordCost+1)*16*(n+1)*(n^2+s+z+1) ≤ x^8 := by
    calc
      _ ≤ x*x^4*x*x^2 := by gcongr <;> omega
      _ = _ := by ring
  have codec : (wordCost+1)*codecCharge n ≤ x^9 := by
    have big : 64 ≤ x^6 := (by decide : 64 ≤ 2^6).trans (Nat.pow_le_pow_left hm _)
    unfold codecCharge
    calc
      _ ≤ x*(x^6*x^2) := by gcongr <;> omega
      _ = _ := by ring
  have upper : 1+(x^8+x^9) ≤ x^12 := by
    have prev : x^8 ≤ x^9 := Nat.pow_le_pow_right (by omega) (by decide)
    have low : 1 ≤ x^9 := Nat.one_le_pow _ _ (by omega)
    have big : 3 ≤ x^3 := (by decide : 3 ≤ 2^3).trans (Nat.pow_le_pow_left hm _)
    calc
      _ ≤ 3*x^9 := by omega
      _ ≤ x^3*x^9 := Nat.mul_le_mul_right _ big
      _ = _ := (pow_add x 3 9).symm
  calc
    _ ≤ x^a + (x^8+x^9) := by omega
    _ ≤ x^a*(1+(x^8+x^9)) := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ a') _
    _ ≤ x^a*x^12 := Nat.mul_le_mul_left _ upper
    _ = _ := (pow_add x a 12).symm

/-- The cost bound needs no premise on the procedure's answers. -/
theorem work_le (p : Procedure) {ticks : Cost} {a : Nat} (ht : Polynomial ticks a)
    (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Enumerates G)
    (wordCost : Nat) :
    work p ticks G hg wordCost ≤ (2+Weights.dim W H+wordCost)^(a+12) := by
  have s : (S G hg).card + (T G hg).card ≤ Weights.dim W H := by
    rw [terminal_count]; unfold Weights.dim; omega
  have z : (output G hg p).card ≤ Weights.dim W H :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have h := poly _ _ _ _ _ wordCost (ht _ _ _ _ (loopless G hg) (disjoint G hg)) s z
  simpa only [work, output, Nat.add_assoc] using h

end OCT.Preprocess
