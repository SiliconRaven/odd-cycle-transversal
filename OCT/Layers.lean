import OCT.Bareiss
import OCT.Order
import OCT.Coefficients

/-! Executable subset selection using dense integer coefficients and
fraction-free elimination. The rational functions occur only in proofs. -/
namespace OCT.Layers

variable {U S T : Type} [Fintype U] [Fintype S] [Fintype T]
variable [LinearOrder U] [LinearOrder S] [LinearOrder T] [DecidableEq S] [DecidableEq T]

structure Input (U S T : Type) where
  degree : ℕ
  left : U → S → List ℤ
  right : U → T → List ℤ

structure Bounds (data : Input U S T) (B : ℕ)
    (a : U → S → Polynomial ℤ) (t : U → T → Polynomial ℤ) : Prop where
  left : ∀ u i, Minors.Small (a u i) data.degree B
  right : ∀ u i, Minors.Small (t u i) data.degree B
  repA : ∀ u i, Dense.Rep (data.left u i) (a u i)
  repT : ∀ u i, Dense.Rep (data.right u i) (t u i)

def cell (data : Input U S T) (j : ℕ) (Y : Finset U) (r : Shadow.Row S T j) : List ℤ :=
  Coefficients.read (Coefficients.build data.degree data.left data.right j (Y.sort (· ≤ ·))).1 r

def next (data : Input U S T) (j : ℕ) (s : Finset (Finset U)) :=
  Bareiss.run (Scan.rows S T j).card (Coefficients.deg data.degree j)
    ((Scan.scan U S T).entries j s) (cell data j)

def layer (data : Input U S T) : ℕ → Finset (Finset U)
  | 0 => {∅}
  | j+1 => next data (j+1) (Shadow.extend (layer data j))

variable {data : Input U S T} {B : ℕ} {a : U → S → Polynomial ℤ} {t : U → T → Polynomial ℤ}

omit [Fintype U] in
theorem rectangle (j : ℕ) (s : Finset (Finset U)) :
    Minors.Rectangle ((Scan.scan U S T).entries j s) := by
  rintro ⟨x, r⟩ hx ⟨y, r'⟩ _
  simpa only [Shadow.Scan.mem] using hx

omit [Fintype U] in
theorem cell_rep (h : Bounds data B a t) (j : ℕ) (Y : Finset U) (r : Shadow.Row S T j) :
    Dense.Rep (cell data j Y r) (Shadow.column a t j Y r) :=
  Coefficients.build_rep a t h.left h.right data.left data.right h.repA h.repT j _ _

omit [Fintype U] in
theorem next_eq (h : Bounds data B a t) (j : ℕ) (s : Finset (Finset U)) :
    next data j s = Selection.pivots atZero (Fintype.card (Shadow.Row S T j))
      ((Scan.scan U S T).entries j s)
      (Shadow.column (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ t u) j) := by
  have eqn : (fun Y r => toRatFunc (Shadow.column a t j Y r)) =
      Shadow.column (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ t u) j := by
    funext Y r
    exact Coefficients.map_coeff toRatFunc a t j _ r
  unfold next
  rw [Scan.rows_eq_univ, Finset.card_univ, ← eqn]
  exact Bareiss.run_eq toRatFunc_injective atZero_compare_lt rfl (rectangle j s)
    (fun e _ => Coefficients.coeff_small a t h.left h.right j (e.1.sort (· ≤ ·)) e.2)
    (fun e _ => cell_rep h j e.1 e.2)

theorem layer_eq (h : Bounds data B a t) (j : ℕ) :
    layer data j = Shadow.layer (Scan.scan U S T) atZero
      (fun u => toRatFunc ∘ a u) (fun u => toRatFunc ∘ t u) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer, ih, next_eq h, Shadow.layer]

end OCT.Layers
