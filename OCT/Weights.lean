import OCT.Tabulate
import OCT.DenseTransfer
import OCT.Isolation
import OCT.Shadow

/-! Build both transfers from an isolating family. All integer labels
and dense polynomial rows are materialized before coefficient selection. -/

namespace OCT.Weights

open Network

variable {W U H : Type} [Fintype W] [Fintype U]

structure Input (W U : Type) [Fintype W] [Fintype U] where
  L : ℕ
  B : ℕ
  n : ℕ
  w : Fin n → Fin L → Fin L → ℕ
  uni : Matching.Universal w
  bound : ∀ j a b, w j a b ≤ B
  room : 2 * Fintype.card U + 2 * Fintype.card W ≤ L
  interior : Fin (Fintype.card U) ≃ U
  base : Fin (Fintype.card W) ≃ W

/-- The explicit isolating family depends only on the sizes. -/
def ofInstance [Fintype H] [DecidableEq W] [DecidableEq H] (G : Instance W H)
    (hg : Enumerates G) (Z : Finset H) [LinearOrder ↥Z] : Input W ↥Z :=
  let L := 2 * Fintype.card ↥Z + 2 * Fintype.card W
  ⟨L, Isolation.bound L, Isolation.count L, Isolation.weights L, Isolation.universal L,
    Isolation.weights_le L, le_rfl, onOrdered ↥Z, onList G.w hg.wnodup hg.wtotal⟩

namespace Input

variable (A : Input W U)

def labelBits := A.n + Matching.exponent A.L A.n A.B * A.n + A.B
def bits := A.L * (A.labelBits + A.L + A.L)
def ports := portEnum A.base
def forwardRows := sumEnum A.interior A.interior
def forwardCols := sumEnum A.forwardRows A.ports
def reverseCols := sumEnum A.interior A.ports

def indices {V : Type} {k : ℕ} (e : Fin k ≃ V) (hk : k ≤ A.L) : V ↪ Fin A.L :=
  e.symm.toEmbedding.trans (Fin.castLEEmb hk)

def fr := A.indices A.forwardRows (by have := A.room; omega)
def fc := A.indices A.forwardCols (by have := A.room; omega)
def rr := A.indices A.interior (by have := A.room; omega)
def rc := A.indices A.reverseCols (by have := A.room; omega)

variable [DecidableEq W] [DecidableEq U] (E : Vertex W U → Vertex W U → Prop) [DecidableRel E]

def F : Transfer.Input (U ⊕ U) (Port W) :=
  Matching.label (forward E) (fun j a b => A.w j (A.fr a) (A.fc b)) A.L A.B

def G : Transfer.Input U (Port W) :=
  Matching.label (reverse E) (fun j a b => A.w j (A.rr a) (A.rc b)) A.L A.B

noncomputable def a := Transfer.polyCopies (A.F E)
noncomputable def b := Transfer.polyOriginals (A.G E)

theorem a_small (i : U) (j : Port W) : Minors.Small (A.a E i j) A.L A.bits :=
  Transfer.numerator_bound false (A.F E) (by rw [Fintype.card_sum]; have := A.room; omega)
    (fun x y => Matching.label_bound _ _ (fun k a b => A.bound k (A.fr a) (A.fc b)) x y)
    (.inr i) j

theorem b_small (i : U) (j : Port W) : Minors.Small (A.b E i j) A.L A.bits :=
  Transfer.numerator_bound true (A.G E) (by have := A.room; omega)
    (fun x y => Matching.label_bound _ _ (fun k a b => A.bound k (A.rr a) (A.rc b)) x y) i j

theorem separates {E : Vertex W U → Vertex W U → Prop} [DecidableRel E]
    {K : Finset W} {c : W → Bool} {D : Finset U} (s : Shape E) (can : Canonical E K c D) :
    Shadow.Separates atZero (fun i => toRatFunc ∘ A.a E i) (fun i => toRatFunc ∘ A.b E i) D :=
  Transfer.poly_tests (Transfer.fromWeights A.uni A.bound (forward E) A.fr A.fc)
    (Transfer.fromWeights A.uni A.bound (reverse E) A.rr A.rc) s can

abbrev RowTable (W U : Type) [Fintype W] [Fintype U] :=
  Table (Fintype.card U) (Fintype.card W * 2) (List ℤ)

abbrev Tables (W U : Type) [Fintype W] [Fintype U] := RowTable W U × RowTable W U

def tables : Tables W U :=
  let f := tabulate A.forwardRows A.forwardCols (A.F E)
  let g := tabulate A.interior A.reverseCols (A.G E)
  (tabulate A.interior A.ports
    (Transfer.denseCopies A.forwardRows (lookup A.forwardRows A.forwardCols f)),
   tabulate A.interior A.ports
    (Transfer.denseOriginals A.interior (lookup A.interior A.reverseCols g)))

def readA (t : Tables W U) := lookup A.interior A.ports t.1
def readB (t : Tables W U) := lookup A.interior A.ports t.2

def fa := A.readA (A.tables E)
def fb := A.readB (A.tables E)

theorem fa_eq : A.fa E = Transfer.denseCopies A.forwardRows (A.F E) := by
  simp only [fa, readA, tables, lookup_tabulate]
  exact congrArg (Transfer.denseCopies A.forwardRows) (lookup_tabulate ..)

theorem fb_eq : A.fb E = Transfer.denseOriginals A.interior (A.G E) := by
  simp only [fb, readB, tables, lookup_tabulate]
  exact congrArg (Transfer.denseOriginals A.interior) (lookup_tabulate ..)

theorem fa_rep (i : U) (j : Port W) : Dense.Rep (A.fa E i j) (A.a E i j) := by
  rw [fa_eq]
  exact Transfer.denseNumerator_rep A.forwardRows false (A.F E) (.inr i) j

theorem fb_rep (i : U) (j : Port W) : Dense.Rep (A.fb E i j) (A.b E i j) := by
  rw [fb_eq]
  exact Transfer.denseNumerator_rep A.interior true (A.G E) i j

theorem fa_length (i : U) (j : Port W) : (A.fa E i j).length = 2 * Fintype.card U + 1 := by
  rw [fa_eq, Transfer.denseCopies, Transfer.denseNumerator_length, two_mul]

theorem fb_length (i : U) (j : Port W) : (A.fb E i j).length = Fintype.card U + 1 := by
  rw [fb_eq, Transfer.denseOriginals, Transfer.denseNumerator_length]

end Input
end OCT.Weights
