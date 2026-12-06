import OCT.Reduction
import OCT.Iterative
import OCT.Layers
import OCT.Weights
import OCT.RegionSearch

/-! Compose the explicit algorithms. Only the deterministic cut-cover
procedure and a decision oracle for width-3 formulas are supplied. -/
namespace OCT.Solver

open Network

variable {W H U : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
variable (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
  [DecidableRel G.outside] (hg : Enumerates G)

@[instance_reducible]
def orderH : LinearOrder H :=
  Scan.orderOfList G.h (by intro v; simpa using show v ∈ G.h.toFinset from hg.htotal.symm ▸ Finset.mem_univ v)

@[instance_reducible]
def orderP [Fintype U] (A : Weights.Input W U) : LinearOrder (Port W) :=
  LinearOrder.lift' A.ports.symm A.ports.symm.injective

def data [Fintype U] [DecidableEq U] (A : Weights.Input W U)
    (E : Vertex W U → Vertex W U → Prop) [DecidableRel E] : Layers.Input U (Port W) (Port W) :=
  let t := A.tables E
  ⟨A.L, A.readA t, A.readB t⟩

theorem data_bounds [Fintype U] [DecidableEq U] (A : Weights.Input W U)
    (E : Vertex W U → Vertex W U → Prop) [DecidableRel E] :
    Layers.Bounds (data A E) A.bits (A.a E) (A.b E) :=
  ⟨A.a_small E, A.b_small E, A.fa_rep E, A.fb_rep E⟩

def regions (Z : Finset H) (m b : ℕ) : Regions.Family H :=
  letI := orderH G hg
  let A := Weights.ofInstance G hg Z
  letI := orderP A
  let t := Weights.torsoTable G hg Z
  letI := Weights.torsoDec G hg Z t rfl
  let D := data A (Torso.net (original G) Z)
  Reduction.lift Z m b (Layers.layer D)

omit [DecidableRel G.inside] in
theorem regions_valid {k b : ℕ} (hm : Fintype.card W = k+1) (hb : 0 < b) (hbm : b ≤ k+1)
    (Z : Finset H) (hc : Torso.CutCover (original G) Z) :
    Reduction.Valid G k b (regions G hg Z (k+1) b) := by
  let _ := orderH G hg
  let A := Weights.ofInstance G hg Z
  let _ := orderP A
  let t := Weights.torsoTable G hg Z
  let _ := Weights.torsoDec G hg Z t rfl
  let E := Torso.net (original G) Z
  change Reduction.Valid G k b (Reduction.lift Z (k+1) b (Layers.layer (data A E)))
  rw [funext (Layers.layer_eq (data_bounds A E))]
  exact Reduction.of_tests G hg hm hb hbm hc _ _ _ fun _ _ _ can =>
    A.separates (Torso.shape (original_shape G)) can

abbrev factor : ℕ := 23*102

def queries (Z : Finset H) (k i : ℕ) : List (Finset H) :=
  letI := orderH G hg
  Scan.columnList (regions G hg Z (k+1) (Rates.block (k+1) i))

omit [DecidableRel G.inside] in
theorem queries_spec {k : ℕ} (hm : Fintype.card W = k+1) (i : ℕ)
    (Z : Finset H) (hc : Torso.CutCover (original G) Z) :
    let rs := queries G hg Z k i
    (solves G k ↔ ∃ J ∈ rs, CNF.Restricted G J k) ∧
      (∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ Rates.padded factor (k+1) i) ∧
      rs.length ≤ Reduction.maxRegions (k+1) (Rates.block (k+1) i) := by
  obtain ⟨hb, hbm, _⟩ := Rates.block_bounds (i := i) (by omega : 0 < k+1)
  have h := regions_valid G hg hm hb hbm Z hc
  simp only [queries, Scan.mem_columnList, Scan.length_columnList]
  exact ⟨h.correct, fun J hJ => h.padded hm hJ, h.count⟩

abbrev Preprocess := (W H : Type) → [DecidableEq W] → [DecidableEq H] →
  [Fintype W] → [Fintype H] → (G : Instance W H) →
  [DecidableRel G.cross] → [DecidableRel G.outside] → Enumerates G → Finset H

def Covers (pre : Preprocess) : Prop :=
  ∀ (W H : Type) [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Enumerates G),
    Torso.CutCover (original G) (pre W H G hg)

instance : Decidable (Enumerates G) := decidable_of_iff
  (G.w.Nodup ∧ G.h.Nodup ∧ G.w.toFinset = Finset.univ ∧ G.h.toFinset = Finset.univ)
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩, fun h => ⟨h.wnodup,h.hnodup,h.wtotal,h.htotal⟩⟩

def compress (pre : Preprocess) (sat : SatSearch.SAT) (i : ℕ) : Iterative.Oracle :=
  fun W H _ _ _ _ G _ _ _ k =>
    if hg : Enumerates G then
      let Z := pre W H G hg
      RegionSearch.run sat G hg k (Rates.padded factor (k+1) i) (queries G hg Z k i)
    else none

theorem compress_correct {pre : Preprocess} (hp : Covers pre) {sat : SatSearch.SAT}
    (hs : SatSearch.Spec sat) (i : ℕ) : Iterative.Correct (compress pre sat i) := by
  intro W H _ _ _ _ G _ _ _ k hg hm
  simp only [compress, dite_eq_left hg]
  let Z := pre W H G hg
  have h := queries_spec G hg hm i Z (hp W H G hg)
  refine ⟨fun a ha => RegionSearch.run_valid _ _ _ _ _ _ hs a ha, ?_⟩
  intro hn yes
  have success := (RegionSearch.run_spec sat G hg k (Rates.padded factor (k+1) i)
    (queries G hg Z k i) hs).mpr (h.1.mp yes)
  rw [hn] at success
  cases success

variable {V : Type} [Fintype V] [LinearOrder V]

def solve (pre : Preprocess) (hp : Covers pre) (sat : SatSearch.SAT) (hs : SatSearch.Spec sat)
    (g : SimpleGraph V) [DecidableRel g.Adj] (k i : ℕ) :=
  Iterative.solve (compress pre sat i) (compress_correct hp hs i) g k

theorem solve_iff (pre : Preprocess) (hp : Covers pre) (sat : SatSearch.SAT) (hs : SatSearch.Spec sat)
    (g : SimpleGraph V) [DecidableRel g.Adj] (k i : ℕ) :
    (solve pre hp sat hs g k i).found.isSome = true ↔
      ∃ D : Finset V, D.card ≤ k ∧ (g.induce {u | u ∉ D}).IsBipartite :=
  Iterative.solve_iff _ _ _ _

end OCT.Solver
