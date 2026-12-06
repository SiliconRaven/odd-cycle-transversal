import OCT.TapeNetwork
import OCT.TapeLists

/-! Transfer the three adjacency matrices to the ordered vertex lists of
a candidate region. Both lists carry indices back to the input graph. -/
namespace OCT.Stack
open Parts Network

namespace Region
variable {α β : Type}

theorem list_order [Fintype α] [DecidableEq α] (l : List α) (nd : l.Nodup)
    (all : l.toFinset = Finset.univ) (f : α → β) :
    List.ofFn (fun i => f (Weights.onList l nd all i)) = l.map f := by
  have len : l.length = Fintype.card α := by
    rw [← List.toFinset_card_of_nodup nd, all, Finset.card_univ]
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  rw [List.getElem_ofFn, List.getElem_map]
  rfl

theorem select_map (p : α → Prop) [DecidablePred p] (l : List α) (f : α → β) :
    (CNF.select p l).map (fun x => f x.val) =
      l.flatMap (fun x => if p x then [f x] else []) := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases e : p x <;> simp [CNF.select,e,ih]

theorem select_nodup (p : α → Prop) [DecidablePred p] {l : List α} (h : l.Nodup) :
    (CNF.select p l).Nodup := by
  have eq : (CNF.select p l).map Subtype.val = l.filter (fun x => decide (p x)) := by
    clear h
    induction l with
    | nil => rfl
    | cons x xs ih => by_cases e : p x <;> simp [CNF.select,e,ih]
  exact List.Nodup.of_map Subtype.val (eq.symm ▸ h.filter _)

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) (hg : Enumerates G) (J : Finset H)

include hg in
theorem enumerates : Enumerates (CNF.region G J) := by
  obtain ⟨w,h⟩ := CNF.region_all G J
    (by intro x; simp [← List.mem_toFinset,hg.wtotal])
    (by intro x; simp [← List.mem_toFinset,hg.htotal])
  refine ⟨?_,select_nodup _ hg.hnodup, by ext; simp [w], by ext; simp [h]⟩
  simp only [CNF.region, List.nodup_append]
  exact ⟨hg.wnodup.map Sum.inl_injective,
    (select_nodup _ hg.hnodup).map Sum.inr_injective, by simp⟩

abbrev m' (W : Type) [Fintype W] (J : Finset H) := Fintype.card (CNF.Region W J)
abbrev n' (J : Finset H) := Fintype.card {v // v ∉ J}

def oldW : CNF.Region W J → ℕ
  | .inl u => ((boundaryEnum G hg).symm u).val
  | .inr v => Fintype.card W + ((interiorEnum G hg).symm v).val

def oldH (v : {v // v ∉ J}) := ((interiorEnum G hg).symm v).val
abbrev bnd := boundaryEnum (CNF.region G J) (enumerates G hg J)
abbrev ext := interiorEnum (CNF.region G J) (enumerates G hg J)

def iw (i : Fin (m' W J)) := oldW G hg J (bnd G hg J i)
def ih (i : Fin (n' J)) := oldH G hg J (ext G hg J i)

def mask := List.ofFn (fun i => decide (interiorEnum G hg i ∈ J))

theorem words_flat {α : Type} (xs : List α) (f : α → List Bits) :
    words (xs.flatMap f) = (xs.map (fun a => words (f a))).flatten := by
  induction xs <;> simp_all [words]

theorem promote :
    words (List.ofFn (fun i => unary (iw G hg J i))) =
      words (List.ofFn (fun i : Fin (Fintype.card W) => unary i.val)) ++
        (List.ofFn (fun i : Fin (Fintype.card H) =>
          if interiorEnum G hg i ∈ J then pack (unary (Fintype.card W + i.val)) [] else [])).flatten := by
  let ow := fun u => unary (oldW G hg J u)
  change words (List.ofFn fun i => ow (bnd G hg J i)) = _
  rw [show List.ofFn (fun i => ow (bnd G hg J i)) = (CNF.region G J).w.map ow
    from list_order _ _ _ ow]
  simp only [CNF.region, List.map_append, List.map_map, words_append, Function.comp_def, ow, oldW]
  rw [← list_order G.w hg.wnodup hg.wtotal]
  let f := fun v => unary (Fintype.card W + ((interiorEnum G hg).symm v).val)
  rw [select_map (· ∈ J) G.h f, words_flat, ← list_order G.h hg.hnodup hg.htotal]
  simp [boundaryEnum, interiorEnum, f, apply_ite words, words]

theorem retain :
    words (List.ofFn (fun i => unary (ih G hg J i))) =
      (List.ofFn (fun i : Fin (Fintype.card H) =>
        if interiorEnum G hg i ∈ J then [] else pack (unary i.val) [])).flatten := by
  let oh := fun v => unary (oldH G hg J v)
  change words (List.ofFn fun i => oh (ext G hg J i)) = _
  rw [show List.ofFn (fun i => oh (ext G hg J i)) = (CNF.region G J).h.map oh
    from list_order _ _ _ oh]
  let f := fun v => unary ((interiorEnum G hg).symm v).val
  change words ((CNF.select (· ∉ J) G.h).map (fun v => f v.val)) = _
  rw [select_map, words_flat, ← list_order G.h hg.hnodup hg.htotal]
  simp [interiorEnum, f, apply_ite words, words]

variable [DecidableRel G.inside] [DecidableRel G.outside] [DecidableRel G.cross]

/-- Row-major input arrays. Regional indices below m are old boundary
vertices, and the rest refer to the interior with offset m. -/
structure Graph where
  m : ℕ
  n : ℕ
  base : Bits
  inside : Bits
  outside : Bits
  cross : Bits

def graph : Graph :=
  let p := ofInstance G hg
  ⟨p.m, p.n, List.ofFn p.base,
    matrix (fun i j => decide (G.inside (boundaryEnum G hg i) (boundaryEnum G hg j))),
    matrix p.outside, matrix p.cross⟩

def atCell (a : Bits) (width i j : ℕ) := a.getD (i*width+j) false
def Graph.oo (g : Graph) := atCell g.outside g.n
def Graph.wo (g : Graph) := atCell g.cross g.n
def Graph.ww (g : Graph) := atCell g.inside g.m

def Graph.inner (g : Graph) (i j : ℕ) :=
  if g.m ≤ i then
    if g.m ≤ j then g.oo (i-g.m) (j-g.m) else g.wo j (i-g.m)
  else if g.m ≤ j then g.wo i (j-g.m) else g.ww i j

def Graph.edge (g : Graph) (i j : ℕ) :=
  if g.m ≤ i then g.oo (i-g.m) j || g.oo j (i-g.m) else g.wo i j

theorem inner_eq (i j : CNF.Region W J) :
    (graph G hg).inner (oldW G hg J i) (oldW G hg J j) =
      decide ((CNF.region G J).inside i j) := by
  cases i <;> cases j <;> simp [-List.getD_eq_getElem?_getD, Graph.inner, Graph.oo, Graph.wo, Graph.ww, atCell, oldW,
    graph, ofInstance, CNF.region, Nat.not_le.mpr (Fin.isLt _)]

theorem edge_eq (i : CNF.Region W J) (j : {v // v ∉ J}) :
    (graph G hg).edge (oldW G hg J i) (oldH G hg J j) =
      decide ((CNF.region G J).cross i j) := by
  cases i <;> simp [-List.getD_eq_getElem?_getD, Graph.edge, Graph.oo, Graph.wo, atCell, oldW, oldH,
    graph, ofInstance, CNF.region, Nat.not_le.mpr (Fin.isLt _)]

theorem outside_eq (i j : {v // v ∉ J}) :
    (graph G hg).oo (oldH G hg J i) (oldH G hg J j) =
      decide ((CNF.region G J).outside i j) := by
  simp [-List.getD_eq_getElem?_getD, Graph.oo, atCell, oldH, graph, ofInstance, CNF.region]
  rfl

theorem base_eq (i : {v // v ∉ J}) :
    (graph G hg).base.getD (oldH G hg J i) false = (CNF.region G J).base i := by
  simp [oldH, graph, ofInstance, CNF.region]

end Region

open Region

variable {X : Type} {src : X → Bits} {m n : X → ℕ}

theorem Poly.getEntry {f : (x : X) → Fin (n x) → Bits} {i : (x : X) → Fin (n x)}
    (h : Poly src (fun x => words (List.ofFn (f x)))) (ix : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => f x (i x)) := by
  refine (h.getWord ix).congr (fun _ => rfl) (fun x => ?_)
  simp [List.getD_eq_getElem?_getD, (i x).isLt]

namespace Region

variable {g : X → Graph}

structure Given (src : X → Bits) (g : X → Graph) : Prop where
  m : Poly src (fun x => unary (g x).m)
  n : Poly src (fun x => unary (g x).n)
  base : Poly src (fun x => (g x).base)
  inside : Poly src (fun x => (g x).inside)
  outside : Poly src (fun x => (g x).outside)
  cross : Poly src (fun x => (g x).cross)

theorem Given.underIndex (a : Given src g) :
    Given (indexed src) (fun z : Index n => g z.1) :=
  ⟨a.m.underIndex, a.n.underIndex, a.base.underIndex, a.inside.underIndex,
    a.outside.underIndex, a.cross.underIndex⟩

variable {i j : X → ℕ}

theorem Given.oo (a : Given src g) (b : Poly src (fun x => unary (i x)))
    (c : Poly src (fun x => unary (j x))) : Poly src (fun x => [(g x).oo (i x) (j x)]) :=
  a.outside.getD ((b.mul a.n).add c)

theorem Given.wo (a : Given src g) (b : Poly src (fun x => unary (i x)))
    (c : Poly src (fun x => unary (j x))) : Poly src (fun x => [(g x).wo (i x) (j x)]) :=
  a.cross.getD ((b.mul a.n).add c)

theorem Given.inner (a : Given src g) (b : Poly src (fun x => unary (i x)))
    (c : Poly src (fun x => unary (j x))) : Poly src (fun x => [(g x).inner (i x) (j x)]) := by
  have left := (a.m.le c).ite (a.oo (b.sub a.m) (c.sub a.m)) (a.wo c (b.sub a.m))
  have right := (a.m.le c).ite (a.wo b (c.sub a.m)) (a.inside.getD ((b.mul a.m).add c))
  refine ((a.m.le b).ite left right).congr (fun _ => rfl) (fun x => ?_)
  by_cases h : (g x).m ≤ i x <;> by_cases k : (g x).m ≤ j x <;>
    simp [Graph.inner, Graph.ww, atCell,h,k]

theorem Given.edge (a : Given src g) (b : Poly src (fun x => unary (i x)))
    (c : Poly src (fun x => unary (j x))) : Poly src (fun x => [(g x).edge (i x) (j x)]) := by
  have l := (a.oo (b.sub a.m) c).or (a.oo c (b.sub a.m))
  refine ((a.m.le b).ite l (a.wo b c)).congr (fun _ => rfl) (fun x => ?_)
  by_cases h : (g x).m ≤ i x <;> simp [Graph.edge,h]

variable {u : (x : X) → Fin (m x) → ℕ} {v : (x : X) → Fin (n x) → ℕ}

theorem count_indices (h : Poly src (fun x => words (List.ofFn fun i => unary (u x i)))) :
    Poly src (fun x => unary (m x)) := by simpa only [List.length_ofFn] using h.lenWords

theorem read_indices (h : Poly src (fun x => words (List.ofFn fun i => unary (u x i)))) :
    Poly (indexed src) (fun z : Index m => unary (u z.1 z.2)) :=
  h.underIndex.getEntry Poly.index

theorem remap (a : Given src g)
    (hw : Poly src (fun x => words (List.ofFn fun i => unary (u x i))))
    (hh : Poly src (fun x => words (List.ofFn fun i => unary (v x i)))) :
    Poly src (fun x =>
      pack (matrix (fun i j => (g x).inner (u x i) (u x j)))
      (pack (unary (m x)) (pack (List.ofFn (fun i => (g x).base.getD (v x i) false))
      (pack (matrix (fun i j => (g x).oo (v x i) (v x j)))
        (matrix (fun i j => (g x).edge (u x i) (v x j))))))) := by
  have w := count_indices hw
  have h := count_indices hh
  refine (w.matrix w ?_).pair (w.pair ((h.tabulate ?_).pair ((h.matrix h ?_).pair (w.matrix h ?_))))
  · exact a.underIndex.underIndex.inner (read_indices hw).underIndex (read_indices hw.underIndex)
  · exact a.base.underIndex.getD (read_indices hh)
  · exact a.underIndex.underIndex.oo (read_indices hh).underIndex (read_indices hh.underIndex)
  · exact a.underIndex.underIndex.edge (read_indices hw).underIndex (read_indices hh.underIndex)

end Region

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Enumerates (G x)) (J : (x : X) → Finset (H x))

theorem Region.given (h : Poly src (fun x => fullCode (G x) (hg x))) :
    Given src (fun x => graph (G x) (hg x)) := by
  unfold fullCode Parts.code at h
  have n : Poly src (fun x => unary (Fintype.card (H x))) := by
    simpa only [List.length_ofFn, ofInstance] using h.right.right.left.length
  exact ⟨h.right.left, n, h.right.right.left, h.left, h.right.right.right.left,
    h.right.right.right.right⟩

theorem Region.indices (h : Poly src (fun x => fullCode (G x) (hg x)))
    (j : Poly src (fun x => mask (G x) (hg x) (J x))) :
    Poly src (fun x => words (List.ofFn fun i => unary (iw (G x) (hg x) (J x) i))) ∧
    Poly src (fun x => words (List.ofFn fun i => unary (ih (G x) (hg x) (J x) i))) := by
  let n := fun x => Fintype.card (H x)
  let m := fun x => Fintype.card (W x)
  have a := Region.given G hg h
  have hn : Poly src (fun x => unary (n x)) := a.n
  have hm : Poly src (fun x => unary (m x)) := a.m
  let sel := fun x i => decide (interiorEnum (G x) (hg x) i ∈ J x)
  have ix := Poly.index (src := src) (n := n)
  have test : Poly (indexed src) (fun z : Index n => [sel z.1 z.2]) :=
    j.underIndex.getBit ix
  have blank := Poly.constant (indexed (n := n) src) []
  have add := test.ite ((hm.underIndex.add ix).pair blank) blank
  have rest := test.ite blank (ix.pair blank)
  constructor
  · have keep := hm.ofFnWords (f := fun _ i => unary i.val) Poly.index
    have picked := hn.flatten (f := fun x i =>
      if sel x i then pack (unary (m x + i.val)) [] else []) add
    refine (keep.append picked).congr (fun _ => rfl) (fun x => ?_)
    rw [promote]
    simp only [sel, m, decide_eq_true_eq]
  · have kept := hn.flatten (f := fun x i =>
      if sel x i then [] else pack (unary i.val) []) rest
    refine kept.congr (fun _ => rfl) (fun x => ?_)
    rw [retain]
    simp only [sel, decide_eq_true_eq]

theorem Poly.region (h : Poly src (fun x => fullCode (G x) (hg x)))
    (j : Poly src (fun x => mask (G x) (hg x) (J x))) :
    Poly src (fun x => fullCode (CNF.region (G x) (J x)) (enumerates (G x) (hg x) (J x))) := by
  obtain ⟨w,v⟩ := Region.indices G hg J h j
  have result := remap (Region.given G hg h) w v
  refine result.congr (fun _ => rfl) (fun x => ?_)
  simp only [iw, ih, inner_eq, base_eq, outside_eq, Region.edge_eq]
  rfl

namespace Parts

variable {T V : Type} [DecidableEq T] [DecidableEq V] [Fintype T] [Fintype V]
    (G : Instance T V) (hg : Enumerates G)

def assignmentCode (a : CNF.Solution T V) :=
  pack (List.ofFn (a.1 ∘ boundaryEnum G hg)) (pack (List.ofFn (a.2.1 ∘ boundaryEnum G hg))
    (pack (List.ofFn (a.2.2.1 ∘ interiorEnum G hg)) (List.ofFn (a.2.2.2 ∘ interiorEnum G hg))))

def resultCode : Option (Option (CNF.Solution T V)) → Bits
  | none => []
  | some none => [false]
  | some (some a) => true :: assignmentCode G hg a

end Parts
end OCT.Stack
