import OCT.Coefficients
import OCT.Resources
import OCT.BitWork

/-! A charge for the materialized coefficient tables (§6). Input entries
are stored lists indexed by integer labels, with a linear lookup charged
for each access. Arithmetic and comparisons use BitWork.word. This is
a resource model for the specified operations. It does not assign
costs to arbitrary Lean functions passed as lookup parameters. -/
namespace OCT.CoeffCost

open Coefficients Shadow Resources

/-- The sizes at the final depth. With nonempty coordinate types, earlier
tables are no bigger. The parameter w covers the label representations. -/
structure Frame where
  u : ℕ
  s : ℕ
  t : ℕ
  j : ℕ
  d : ℕ
  b : ℕ
  rows : ℕ
  w : ℕ

namespace Frame

def size (f : Frame) : ℕ := 2 + f.u + f.s + f.t + f.j + f.d + f.b + f.rows + f.w

def degree (f : Frame) : ℕ := f.d + deg f.d f.j

def magnitude (f : Frame) : ℕ := f.b + bits f.s f.t f.d f.b f.j

/-- Enough for signed convolution accumulators, list positions, comparison
keys, and operation counters. The last term covers label widths and
the indices used in the loops. -/
def width (f : Frame) : ℕ := 2 + 2 * f.magnitude + f.degree + f.size^8

theorem two (f : Frame) : 2 ≤ f.size := by unfold size; omega

private theorem four (f : Frame) : Within f.size 2 4 :=
  (Within.linear f.two).mul (Within.linear f.two)

private theorem deg_bound (f : Frame) : Within f.size 3 (deg f.d f.j) := by
  have h : Within f.size 1 f.d := Within.linear (by unfold size; omega)
  exact (Within.linear (show f.j ≤ f.size by unfold size; omega)).mul (h.add h f.two)

theorem degree_bound (f : Frame) : Within f.size 4 f.degree :=
  (Within.linear (show f.d ≤ f.size by unfold size; omega)).add f.deg_bound f.two

theorem magnitude_bound (f : Frame) : Within f.size 7 f.magnitude := by
  have hb : Within f.size 1 f.b := Within.linear (by unfold size; omega)
  have hd : Within f.size 1 f.d := Within.linear (by unfold size; omega)
  have hj : Within f.size 1 f.j := Within.linear (by unfold size; omega)
  have h : Within f.size 1 (f.s+f.t+f.j) := Within.linear (by unfold size; omega)
  have hh := ((hb.add hb f.two).add (hd.add hd f.two) f.two).add f.deg_bound f.two
  exact hb.add (hj.mul (hh.add ((Within.linear f.two).mul h) f.two)) f.two

theorem width_bound (f : Frame) : Within f.size 11 f.width := by
  have h := Within.linear f.two
  exact ((h.add (h.mul f.magnitude_bound) f.two).add f.degree_bound f.two).add
    (show Within f.size 8 (f.size^8) from le_rfl) f.two

theorem word_bound (f : Frame) : Within f.size 34 (BitWork.word f.width) :=
  ((Within.linear f.two).pow 10).mul ((f.width_bound.succ f.two).pow 2)

/-- Two multisets of length j and scalar labels. This allows sorting
the constituents afresh by quadratic insertion sort for each comparison. -/
def key (f : Frame) : ℕ := (2*f.j+4)^3

/-- Maximum length of the three tables consulted by a contributing
triple, including the two pretabulated input matrices. -/
def entries (f : Frame) : ℕ := f.u*(f.s+f.t) + f.rows

/-- For each convolution slot there are at most degree+1 products.
Both operands are found by linear list scans. -/
def dense (f : Frame) : ℕ := (f.degree+1)^2 * (2*(f.degree+1)+4)

/-- One test or dense call, charging all operand lookups even when the
triple is skipped. Includes the destination comparison and a counter. -/
def visit (f : Frame) : ℕ :=
  4 * (f.entries + 1) * (f.key + (f.degree+1)) + f.dense

theorem key_bound (f : Frame) : Within f.size 9 f.key :=
  (((Within.linear f.two).mul (Within.linear (show f.j ≤ f.size by unfold size; omega))).add
    f.four f.two).pow 3

theorem entries_bound (f : Frame) : Within f.size 3 f.entries :=
  ((Within.linear (show f.u ≤ f.size by unfold size; omega)).mul
    (Within.linear (show f.s+f.t ≤ f.size by unfold size; omega))).add
    (Within.linear (show f.rows ≤ f.size by unfold size; omega)) f.two

theorem dense_bound (f : Frame) : Within f.size 17 f.dense := by
  have h := f.degree_bound.succ f.two
  exact (h.pow 2).mul (((Within.linear f.two).mul h).add f.four f.two)

theorem visit_bound (f : Frame) : Within f.size 18 f.visit :=
  ((f.four.mul (f.entries_bound.succ f.two)).mul
    (f.key_bound.add (f.degree_bound.succ f.two) f.two)).add f.dense_bound f.two

/-- The arithmetic charge also covers a calculation at a smaller degree,
including list reads, multiplications and accumulator additions. -/
theorem convolution_charge (f : Frame) (d : ℕ) (hd : d ≤ f.degree) :
    (∑ k ∈ Finset.range (d+1), (k+1) * (2*(f.degree+1)+4)) ≤ f.dense := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (d+1), (f.degree+1) * (2*(f.degree+1)+4) := by
      apply Finset.sum_le_sum
      intro k hk
      have := Finset.mem_range.mp hk
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ f.dense := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,dense,pow_two,
        Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hd)

end Frame

variable {U S T : Type} [Fintype U] [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T] [LinearOrder S] [LinearOrder T]

def frame (U S T : Type) [Fintype U] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (w d B j : ℕ) : Frame :=
  ⟨Fintype.card U, Fintype.card S, Fintype.card T, j, d, B, Fintype.card (Row S T j), w⟩

/-- Total lengths before deduplication and before sorting the coordinates
and row labels. The product generating the input triples is included. -/
def listTotal (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [LinearOrder S] [LinearOrder T] (l : ℕ) :=
  1 + l + Fintype.card S + Fintype.card T + (Scan.rowList S T l).length +
    (inputs S T l).length + scans S T l

/-- Quadratic insertion-sort and deduplication charge on the lists.
Also covers linear traversals, allocation, and writing the dense entries. -/
def prepare (f : Frame) (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [LinearOrder S] [LinearOrder T] (l : ℕ) : ℕ :=
  16 * (listTotal S T l)^2 * (f.key + (f.degree + 1))

/-- The two scans per positive depth correspond to inputs and tabulate. -/
def setup (f : Frame) (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [LinearOrder S] [LinearOrder T] : ℕ → List U → ℕ
  | 0, _ => prepare f S T 0
  | j+1, [] => prepare f S T (j+1)
  | j+1, _::us => setup f S T j us + prepare f S T j + prepare f S T (j+1)

/-- The counter from the execution of build, plus setup at each level. -/
def charge (f : Frame) (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (j : ℕ) (us : List U) : ℕ :=
  (setup f S T j us + (build f.d aa bb j us).2 * f.visit) * BitWork.word f.width

omit [Fintype U] in
theorem charge_step (f : Frame) (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (j : ℕ) (u : U) (us : List U) :
    let prev := build f.d aa bb j us
    let next := tabulate (fun r => cell f.d (aa u) (bb u) (read prev.1) r (inputs S T j))
      (Scan.rowList S T (j+1))
    charge f aa bb (j+1) (u::us) = charge f aa bb j us +
      (prepare f S T j + prepare f S T (j+1) + next.2 * f.visit) * BitWork.word f.width := by
  simp only [charge,setup,build]
  ring

def work (w d B : ℕ) (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (j : ℕ) (us : List U) : ℕ := charge (frame U S T w d B j) aa bb j us

variable [Nonempty S] [Nonempty T] {w d B j : ℕ}

omit [LinearOrder S] [LinearOrder T] in
private theorem rows_le {l} (hl : l ≤ j) :
    Fintype.card (Row S T l) ≤ Fintype.card (Row S T j) := by
  simp only [Fintype.card_prod]
  exact Nat.mul_le_mul (Scan.degree_mono S hl) (Scan.degree_mono T hl)

theorem listTotal_le (l : ℕ) (hl : l ≤ j) :
    Within (frame U S T w d B j).size 5 (listTotal S T l) := by
  let f := frame U S T w d B j
  have hr := rows_le (S := S) (T := T) hl
  have he : 1 + l + Fintype.card S + Fintype.card T + Fintype.card (Row S T l) ≤ f.size := by
    dsimp only [f,frame,Frame.size]
    omega
  have h₁ : Within f.size 1 (Fintype.card S) := Within.linear (by omega)
  have h₂ : Within f.size 1 (Fintype.card T) := Within.linear (by omega)
  have h₃ : Within f.size 1 (Fintype.card (Row S T l)) := Within.linear (by omega)
  have hi := h₁.mul (h₂.mul h₃)
  have hs : Within f.size 3 (scans S T l) :=
    ((Within.linear (show l ≤ f.size by omega)).mul
      (h₃.mul (Within.linear (show Fintype.card S + Fintype.card T ≤ f.size by omega)))).smaller
      (Scan.row_candidates_total S T l)
  unfold listTotal
  rw [Scan.length_rowList,inputs_length]
  exact ((Within.linear he).add hi f.two).add hs f.two

theorem prepare_le (l : ℕ) (hl : l ≤ j) :
    let f := frame U S T w d B j
    Within f.size 24 (prepare f S T l) := by
  let f := frame U S T w d B j
  have h : Within f.size 5 (listTotal S T l) := listTotal_le l hl
  exact (((Within.linear f.two).pow 4).mul (h.pow 2)).mul
    (f.key_bound.add (f.degree_bound.succ f.two) f.two)

theorem setup_le (us : List U) :
    let f := frame U S T w d B j
    Within f.size 27 (setup f S T j us) := by
  let f := frame U S T w d B j
  have scan (l : ℕ) (hl : l ≤ j) : prepare f S T l ≤ f.size^24 := prepare_le l hl
  have h : ∀ l ≤ j, ∀ vs : List U, setup f S T l vs ≤ (2*l+1)*f.size^24 := by
    intro l
    induction l with
    | zero => intros; simpa [setup] using scan 0 (by omega)
    | succ l ih =>
      intro hl vs
      have h₁ := scan l (by omega)
      have h₂ := scan (l+1) hl
      have eq : (2*(l+1)+1)*f.size^24 = (2*l+1)*f.size^24 + f.size^24 + f.size^24 := by ring
      cases vs with
      | nil => rw [setup,eq]; omega
      | cons v vs =>
        have hp := ih (by omega) vs
        rw [setup,eq]
        omega
  have hj : Within f.size 1 j := Within.linear (by dsimp only [f,frame,Frame.size]; omega)
  exact ((((Within.linear f.two).mul hj).succ f.two).mul
    (show Within f.size 24 (f.size^24) from le_rfl)).smaller (h j le_rfl us)

theorem count_le (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (l : ℕ) (hl : l ≤ j) (us : List U) :
    Within (frame U S T w d B j).size 7 (build d aa bb l us).2 := by
  let f := frame U S T w d B j
  have he : l + Fintype.card S + Fintype.card T + Fintype.card (Row S T l) ≤ f.size := by
    have := rows_le (S := S) (T := T) hl
    dsimp only [f,frame,Frame.size]
    omega
  have h₁ : Within f.size 1 (Fintype.card S) := Within.linear (by omega)
  have h₂ : Within f.size 1 (Fintype.card T) := Within.linear (by omega)
  have h₃ : Within f.size 1 (Fintype.card (Row S T l)) := Within.linear (by omega)
  have h₄ : Within f.size 1 l := Within.linear (by omega)
  exact (h₄.mul (((f.four.mul h₁).mul h₂).mul (h₃.pow 2))).smaller (build_count aa bb l us)

theorem work_le (w d B : ℕ) (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (j : ℕ) (us : List U) :
    work w d B aa bb j us ≤
      (2 + Fintype.card U + Fintype.card S + Fintype.card T + j + d + B +
        Fintype.card (Row S T j) + w)^62 := by
  let f := frame U S T w d B j
  have h : Within f.size 27 (setup f S T j us) := setup_le us
  have c : Within f.size 7 (build d aa bb j us).2 := count_le aa bb j le_rfl us
  exact (h.add (c.mul f.visit_bound) f.two).mul f.word_bound

/-- All lengths scanned and counters updated by the actual build fit in
the word width. A natural below w needs at most w bits. -/
theorem indices_fit (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (l : ℕ) (hl : l ≤ j) (us : List U) :
    let f := frame U S T w d B j
    f.w ≤ f.width ∧ f.entries < 2^f.width ∧
      listTotal S T l < 2^f.width ∧ (build d aa bb l us).2 < 2^f.width := by
  let f := frame U S T w d B j
  have pos : 0 < f.size := by have := f.two; omega
  have aux {n c} (h : Within f.size c n) (hc : c ≤ 8) : n ≤ f.width :=
    (h.raise pos hc).trans (by unfold Frame.width; omega)
  have h := (Nat.lt_two_pow_self (n := f.width))
  exact ⟨aux (Within.linear (show f.w ≤ f.size by unfold Frame.size; omega)) (by decide),
    (aux f.entries_bound (by decide)).trans_lt h,
    (aux (listTotal_le l hl) (by decide)).trans_lt h,
    (aux (count_le aa bb l hl us) (by decide)).trans_lt h⟩

omit [Nonempty S] [Nonempty T] in
/-- Operand bounds for every contributing triple and every suffix. -/
theorem operand_bounds (a : U → S → Polynomial ℤ) (b : U → T → Polynomial ℤ)
    (ha : ∀ u i, Minors.Small (a u i) d B) (hb : ∀ u i, Minors.Small (b u i) d B)
    (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (ra : ∀ u i, Dense.Rep (aa u i) (a u i)) (rb : ∀ u i, Dense.Rep (bb u i) (b u i))
    (la : ∀ u i, (aa u i).length ≤ d+1) (lb : ∀ u i, (bb u i).length ≤ d+1)
    (l : ℕ) (hl : l < j) (u : U) (us : List U) (r : Row S T (l+1)) (i : Index S T l)
    (is : List (Index S T l)) (nd : is.Nodup) :
    let f := frame U S T w d B j
    let cc := read (build d aa bb l us).1
    let ab := Dense.mul (d+d) (aa u i.1) (bb u i.2.1)
    let abc := Dense.mul (deg d (l+1)) ab (cc i.2.2)
    let good := fun A => Fits A f.degree f.magnitude
    d+d ≤ f.degree ∧ deg d (l+1) ≤ f.degree ∧ good (aa u i.1) ∧ good (bb u i.2.1) ∧
      good (cc i.2.2) ∧ good ab ∧ good abc ∧ good (cell d (aa u) (bb u) cc r is).1 := by
  let f := frame U S T w d B j
  have hd : deg d (l+1) ≤ f.degree :=
    (deg_mono d hl).trans (Nat.le_add_left _ _)
  have hd' : d+d ≤ f.degree := by
    have := (deg_mono d (show 1 ≤ l+1 by omega)).trans hd
    simpa [deg] using this
  have hi : bits (Fintype.card S) (Fintype.card T) d B (l+1) ≤ f.magnitude :=
    (bits_mono _ _ _ _ hl).trans (Nat.le_add_left _ _)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := build_intermediates a b ha hb aa bb ra rb la lb u us r i is nd
  exact ⟨hd',hd,h₁.mono hd hi,h₂.mono hd hi,h₃.mono hd hi,
    h₄.mono hd hi,h₅.mono hd hi,h₆.mono hd hi⟩

theorem fits_of_abs {x : ℤ} {b w : ℕ} (h : |x| ≤ (2 : ℤ)^b) (hb : b < w) :
    BitWork.Fits w x := by
  have h' : x.natAbs ≤ 2^b := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  exact lt_of_le_of_lt h' (Nat.pow_lt_pow_right (by decide) hb)

theorem slot_fits (f : Frame) {A : List ℤ} (hA : Fits A f.degree f.magnitude) (k : ℕ) :
    BitWork.Fits f.width (Dense.get A k) :=
  fits_of_abs (hA.2 k) (by unfold Frame.width; omega)

theorem partial_fits (f : Frame) {A C : List ℤ} (hA : Fits A f.degree f.magnitude)
    (hC : Fits C f.degree f.magnitude) {k : ℕ} (hk : k ≤ f.degree)
    (I : Finset ℕ) (hI : I ⊆ Finset.range (k+1)) :
    BitWork.Fits f.width (∑ i ∈ I, Dense.get A i * Dense.get C (k-i)) :=
  fits_of_abs (hA.conv_partial hC hk I hI) (by unfold Frame.width; omega)

/-- BitWork's scalar routines realize convolution by taking one term
at a time in the defining range sum. -/
def accum (w : ℕ) (A C : List ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 =>
    let term := BitWork.mul w (Dense.get A i) (Dense.get C (k-i))
    BitWork.add w (accum w A C k i) term

theorem accum_eq (f : Frame) {A C : List ℤ} (hA : Fits A f.degree f.magnitude)
    (hC : Fits C f.degree f.magnitude) {k : ℕ} (hk : k ≤ f.degree)
    (n : ℕ) (hn : n ≤ k+1) :
    accum f.width A C k n = ∑ i ∈ Finset.range n, Dense.get A i * Dense.get C (k-i) := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    have hp := partial_fits f hA hC hk {n} (by simp; omega)
    rw [Finset.sum_singleton] at hp
    have hs := partial_fits f hA hC hk (Finset.range n) (Finset.range_mono (by omega))
    rw [accum,ih (by omega),BitWork.mul_spec (slot_fits f hA n) (slot_fits f hC (k-n)),
      BitWork.add_spec hs hp,Finset.sum_range_succ]

def multiply (w d : ℕ) (A C : List ℤ) := Dense.store d (fun k => accum w A C k (k+1))
def add (w d : ℕ) (A C : List ℤ) :=
  Dense.store d (fun k => BitWork.add w (Dense.get A k) (Dense.get C k))

theorem multiply_eq (f : Frame) {A C : List ℤ} (hA : Fits A f.degree f.magnitude)
    (hC : Fits C f.degree f.magnitude) (hd : d ≤ f.degree) :
    multiply f.width d A C = Dense.mul d A C := by
  unfold multiply Dense.mul Dense.store
  apply List.map_congr_left
  intro k hk
  exact accum_eq f hA hC (by have := List.mem_range.mp hk; omega) _ le_rfl

theorem add_eq (f : Frame) {A C : List ℤ} (hA : Fits A f.degree f.magnitude)
    (hC : Fits C f.degree f.magnitude) : add f.width d A C = Dense.add d A C := by
  unfold add Dense.add
  congr 1
  funext k
  exact BitWork.add_spec (slot_fits f hA k) (slot_fits f hC k)

/-- Charged scalar operations in all iterations of accum, including two
zero-extended linear reads. -/
theorem multiply_ticks (f : Frame) (hd : d ≤ f.degree) :
    (∑ k ∈ Finset.range (d+1), (k+1) *
      (2 * BitWork.scan f.degree f.width + BitWork.Op.times.ticks f.width +
        BitWork.Op.plus.ticks f.width + 2 * BitWork.word f.width)) ≤
    f.dense * BitWork.word f.width := by
  apply le_trans _ (Nat.mul_le_mul_right _ (f.convolution_charge _ hd))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have h₁ := BitWork.Op.ticks_le .times f.width
  have h₂ := BitWork.Op.ticks_le .plus f.width
  unfold BitWork.scan
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2 * ((f.degree+1)*BitWork.word f.width) + BitWork.word f.width +
      BitWork.word f.width + 2 * BitWork.word f.width := by omega
    _ = _ := by ring

/-- A failed lookup traverses the whole list. A successful one may stop
earlier, but is charged the same per-key comparison. -/
def readCount {A : Type} [DecidableEq A] : Table A → A → List ℤ × ℕ
  | [], _ => ([0],0)
  | (k,v)::rest, r =>
    if r = k then (v,1) else
      let ans := readCount rest r
      (ans.1,ans.2+1)

theorem readCount_spec {A : Type} [DecidableEq A] (xs : Table A) (r : A) :
    (readCount xs r).1 = read xs r ∧ (readCount xs r).2 ≤ xs.length := by
  induction xs with
  | nil => simp [readCount,Coefficients.read]
  | cons kv xs ih =>
    rcases kv with ⟨k,v⟩
    by_cases h : r = k <;> simp [readCount,Coefficients.read,h,ih.1,ih.2]

theorem lookup_charge (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    {l : ℕ} (hl : l ≤ j) (us : List U) (r : Row S T l) :
    let f := frame U S T w d B j
    let ans := readCount (build d aa bb l us).1 r
    ans.2 * f.key + ans.1.length ≤ (f.entries+1) * (f.key+(f.degree+1)) := by
  let f := frame U S T w d B j
  obtain ⟨h,hc⟩ := readCount_spec (build d aa bb l us).1 r
  have hsize := (build_resources (d := d) aa bb l us f.rows
    (fun m hm => rows_le (hm.trans hl))).1
  have hn : (readCount (build d aa bb l us).1 r).2 ≤ f.entries := by
    rw [hsize] at hc
    exact (hc.trans (rows_le hl)).trans (Nat.le_add_left _ _)
  have hb : (readCount (build d aa bb l us).1 r).1.length ≤ f.degree+1 := by
    rw [h]
    exact (build_slots aa bb l us r).trans
      (Nat.succ_le_succ ((deg_mono d hl).trans (Nat.le_add_left _ _)))
  calc
    _ ≤ f.entries * f.key + (f.degree+1) := Nat.add_le_add (Nat.mul_le_mul_right _ hn) hb
    _ ≤ (f.entries+1) * (f.key+(f.degree+1)) := by
      rw [Nat.add_mul,Nat.mul_add,one_mul]; omega

/-- Charging each list quadratically also covers insertion or linear
deduplication performed as the list grows. -/
private theorem scans_sq (v : ℕ → ℕ) (l n : ℕ) (h : (∑ i ∈ Finset.range l, v i) ≤ n) :
    (∑ i ∈ Finset.range l, (v i)^2) ≤ n^2 :=
  (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)).trans (Nat.pow_le_pow_left h 2)

omit [Nonempty S] [Nonempty T] in
theorem preparation_charge (f : Frame) (l : ℕ) :
    ((Fintype.card S+1)^2 + (Fintype.card T+1)^2 +
      ((Scan.rowList S T l).length+1)^2 + ((inputs S T l).length+1)^2 +
      (∑ i ∈ Finset.range l, ((Scan.candidates S i+1)^2 + (Scan.candidates T i+1)^2))) *
        (f.key+(f.degree+1)) ≤ prepare f S T l := by
  let n := listTotal S T l
  have e : n = 1 + l + Fintype.card S + Fintype.card T + (Scan.rowList S T l).length +
      (inputs S T l).length + (∑ i ∈ Finset.range l, Scan.candidates S i) +
        (∑ i ∈ Finset.range l, Scan.candidates T i) := by
    simp only [n,listTotal,scans,Finset.sum_add_distrib,Nat.add_assoc]
  have h₁ := Nat.pow_le_pow_left (show Fintype.card S+1 ≤ n by omega) 2
  have h₂ := Nat.pow_le_pow_left (show Fintype.card T+1 ≤ n by omega) 2
  have h₃ := Nat.pow_le_pow_left (show (Scan.rowList S T l).length+1 ≤ n by omega) 2
  have h₄ := Nat.pow_le_pow_left (show (inputs S T l).length+1 ≤ n by omega) 2
  have h₅ := scans_sq (fun i => Scan.candidates S i + 1) l n (by
    rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
    omega)
  have h₆ := scans_sq (fun i => Scan.candidates T i + 1) l n (by
    rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
    omega)
  unfold prepare
  rw [Finset.sum_add_distrib]
  apply Nat.mul_le_mul_right
  change _ ≤ 16*n^2
  omega

end OCT.CoeffCost
