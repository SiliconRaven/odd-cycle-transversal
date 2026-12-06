import OCT.Scan
import OCT.Minors
import OCT.Dense
import Mathlib.Data.Nat.Choose.Bounds

/-! §6. Bounded integer-polynomial coefficient tables. -/
namespace OCT.Coefficients

open Shadow Minors

variable {U S T K R : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [CommSemiring R] [CommSemiring K]

abbrev Index (S T : Type) (j : ℕ) := S × T × Row S T j

def destination {j : ℕ} (i : Index S T j) : Row S T (j+1) :=
  (Sym.cons i.1 i.2.2.1, Sym.cons i.2.1 i.2.2.2)

def term {j : ℕ} (a : S → R) (b : T → R) (prev : Row S T j → R)
    (r : Row S T (j+1)) (i : Index S T j) : R :=
  if r = destination i then a i.1 * b i.2.1 * prev i.2.2 else 0

theorem step_eq {j : ℕ} (a : S → R) (b : T → R) (prev : Row S T j → R)
    (r : Row S T (j+1)) :
    step a b prev r = ∑ i, term a b prev r i := by
  simp only [step,Finset.sum_apply,Pi.single_apply,Fintype.sum_prod_type,term,destination]
  rfl

/-- The table can be interpreted under any specialization of the entries. -/
theorem map_coeff (φ : R →+* K) (a : U → S → R) (b : U → T → R)
    (j : ℕ) (us : List U) (r : Row S T j) :
    φ (coeff a b j us r) =
      coeff (fun u i => φ (a u i)) (fun u l => φ (b u l)) j us r := by
  induction j generalizing us with
  | zero => simp only [coeff,Pi.single_apply]; split <;> simp
  | succ j ih =>
    cases us with
    | nil => simp [coeff]
    | cons u us =>
      rw [coeff,coeff,step_eq,step_eq,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold term
      split <;> simp [map_mul,ih]

/-- Maximal degree and coefficient magnitude (in binary exponent units).
Both bounds are polynomial in the input bounds and depth, even when
the table has exponentially many rows. -/
def deg (d j : ℕ) := j * (d+d)
def bits (s t d b j : ℕ) := j * (b+b+(d+d)+deg d j+2*(s+t+j))

private theorem small_zero (d b : ℕ) : Small 0 d b := by
  simp [Minors.Small]

private theorem small_one : Small 1 0 0 := by
  refine ⟨by simp, fun k => ?_⟩
  simp only [Polynomial.coeff_one, pow_zero]
  split <;> simp

private theorem size_index (j : ℕ) :
    Fintype.card (Index S T j) ≤ 2^(2*(Fintype.card S + Fintype.card T + j)) := by
  let s := Fintype.card S
  let t := Fintype.card T
  have h (n : ℕ) : (n+j-1).choose j ≤ 2^(n+j) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Fintype.card_prod, Fintype.card_prod, row_count]
  calc
    _ ≤ 2^s * (2^t * (2^(s+j) * 2^(t+j))) :=
      Nat.mul_le_mul (Nat.lt_two_pow_self.le)
        (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.mul_le_mul (h s) (h t)))
    _ = _ := by simp only [← pow_add]; congr 1; omega

variable {d B j : ℕ}
local notation "P" => Polynomial ℤ
local notation "budget" => bits (Fintype.card S) (Fintype.card T)

private theorem bits_step (s t d b j : ℕ) :
    b+b+(d+d)+bits s t d b j+deg d (j+1)+2*(s+t+j) ≤ bits s t d b (j+1) := by
  have h : deg d j ≤ deg d (j+1) := Nat.mul_le_mul_right _ (by omega)
  have h' := Nat.mul_le_mul_left j (show b+b+(d+d)+deg d j+2*(s+t+j) ≤
    b+b+(d+d)+deg d (j+1)+2*(s+t+(j+1)) by omega)
  unfold bits
  rw [Nat.succ_mul j]
  omega

/-- Bounds apply also to intermediate partial sums along the list. -/
theorem partial_small (a : S → P) (b : T → P) (prev : Row S T j → P)
    (ha : ∀ i, Small (a i) d B) (hb : ∀ i, Small (b i) d B)
    (hc : ∀ r, Small (prev r) (deg d j) (budget d B j))
    (r : Row S T (j+1)) (is : Finset (Index S T j)) :
    Small (∑ i ∈ is, term a b prev r i) (deg d (j+1)) (budget d B (j+1)) := by
  have eq : d+d+deg d j = deg d (j+1) := by simp [deg,Nat.succ_mul,add_comm]
  have hs (i : Index S T j) : Small (term a b prev r i) (deg d (j+1))
      (B+B+(d+d)+budget d B j+deg d (j+1)) := by
    unfold term
    split
    · simpa only [eq] using ((ha _).mul (hb _)).mul (hc _)
    · exact small_zero _ _
  exact (Small.sum is _ ((Finset.card_le_univ is).trans (size_index j))
    (fun i _ => hs i)).mono le_rfl (bits_step _ _ _ _ _)

theorem coeff_small (a : U → S → P) (b : U → T → P)
    (ha : ∀ u i, Small (a u i) d B) (hb : ∀ u i, Small (b u i) d B)
    (j : ℕ) (us : List U) (r : Row S T j) :
    Small (coeff a b j us r) (deg d j) (budget d B j) := by
  induction j generalizing us with
  | zero =>
    simp only [coeff,Pi.single_apply,deg,bits,Nat.zero_mul]
    split
    · exact small_one
    · exact small_zero _ _
  | succ j ih =>
    cases us with
    | nil => exact small_zero _ _
    | cons u us =>
      rw [coeff,step_eq]
      exact partial_small _ _ _ (ha u) (hb u) (ih us) _ _

/-- Each visit to a triple costs one test, and if it contributes, two
dense multiplications and one addition. The second component counts these
operations, not the bit operations in an individual multiplication. -/
def cell (d : ℕ) (a : S → List ℤ) (b : T → List ℤ) (prev : Row S T j → List ℤ)
    (r : Row S T (j+1)) : List (Index S T j) → List ℤ × ℕ
  | [] => ([0],0)
  | i::is =>
    let rest := cell d a b prev r is
    if r = destination i then
      let ab := Dense.mul (d+d) (a i.1) (b i.2.1)
      let val := Dense.mul (deg d (j+1)) ab (prev i.2.2)
      (Dense.add (deg d (j+1)) val rest.1, rest.2 + 4)
    else (rest.1, rest.2 + 1)

omit [Fintype S] [Fintype T] in
theorem cell_resources (a : S → List ℤ) (b : T → List ℤ) (prev : Row S T j → List ℤ)
    (r : Row S T (j+1)) (is : List (Index S T j)) :
    (cell d a b prev r is).1.length ≤ deg d (j+1) + 1 ∧
      (cell d a b prev r is).2 ≤ 4 * is.length := by
  induction is with
  | nil => simp [cell]
  | cons i is ih =>
    rw [cell]
    split <;> simp only [Dense.add,Dense.length_store,List.length_cons] <;> omega

theorem cell_rep (a : S → P) (b : T → P) (prev : Row S T j → P)
    (ha : ∀ i, Small (a i) d B) (hb : ∀ i, Small (b i) d B)
    (hc : ∀ r, Small (prev r) (deg d j) (budget d B j))
    (aa : S → List ℤ) (bb : T → List ℤ) (cc : Row S T j → List ℤ)
    (ra : ∀ i, Dense.Rep (aa i) (a i)) (rb : ∀ i, Dense.Rep (bb i) (b i))
    (rc : ∀ i, Dense.Rep (cc i) (prev i))
    (r : Row S T (j+1)) (is : List (Index S T j)) (nd : is.Nodup) :
    Dense.Rep (cell d aa bb cc r is).1 (∑ i ∈ is.toFinset, term a b prev r i) := by
  induction is with
  | nil => simpa [cell] using Dense.Rep.C 0
  | cons i is ih =>
    have ht := ih nd.of_cons
    have hn : i ∉ is.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have hs := (partial_small a b prev ha hb hc r (insert i is.toFinset)).1
    rw [Finset.sum_insert hn] at hs
    rw [cell, List.toFinset_cons,Finset.sum_insert hn]
    by_cases hh : r = destination i
    · rw [ite_eq_left hh, term, ite_eq_left hh]
      rw [term,ite_eq_left hh] at hs
      have ab := (ha i.1).mul (hb i.2.1)
      have abc := (ab.mul (hc i.2.2)).1
      have eq : d+d+deg d j = deg d (j+1) := by simp [deg,Nat.succ_mul,add_comm]
      rw [eq] at abc
      exact (((ra _).mul (rb _) ab.1).mul (rc _) abc).add ht hs
    · rw [ite_eq_right hh,term,ite_eq_right hh,zero_add]
      exact ht

abbrev Table (α : Type) := List (α × List ℤ)

/-- Each recursive step reads the previous materialized table, so a
lookup never re-evaluates an earlier multiplication. -/
def read {α : Type} [DecidableEq α] : Table α → α → List ℤ
  | [], _ => [0]
  | (s,v)::xs, r => if r = s then v else read xs r

def tabulate {α : Type} (f : α → List ℤ × ℕ) : List α → Table α × ℕ
  | [] => ([],0)
  | r::rs =>
    let v := f r
    let t := tabulate f rs
    ((r,v.1)::t.1,v.2+t.2)

theorem read_tabulate {α : Type} [DecidableEq α] (f : α → List ℤ × ℕ)
    (rs : List α) {r} (hr : r ∈ rs) : read (tabulate f rs).1 r = (f r).1 := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    simp only [tabulate,read]
    split
    · subst s; rfl
    · exact ih ((List.mem_cons.mp hr).resolve_left ‹r ≠ s›)

theorem tabulate_resources {α : Type} (f : α → List ℤ × ℕ) (rs : List α)
    {n : ℕ} (hn : ∀ r, (f r).2 ≤ n) :
    (tabulate f rs).1.length = rs.length ∧ (tabulate f rs).2 ≤ rs.length * n := by
  induction rs with
  | nil => simp [tabulate]
  | cons r rs ih =>
    have := hn r
    simp only [tabulate,List.length_cons,Nat.succ_mul]
    omega

variable [LinearOrder S] [LinearOrder T]

def inputs (S T : Type) [Fintype S] [Fintype T] [LinearOrder S] [LinearOrder T]
    [DecidableEq S] [DecidableEq T] (j : ℕ) : List (Index S T j) :=
  (Finset.univ.sort (· ≤ ·)) ×ˢ ((Finset.univ.sort (· ≤ ·)) ×ˢ Scan.rowList S T j)

theorem inputs_nodup (j : ℕ) : (inputs S T j).Nodup :=
  (Finset.sort_nodup _ _).product ((Finset.sort_nodup _ _).product (Scan.nodup_rowList _ _ j))

theorem inputs_univ (j : ℕ) : (inputs S T j).toFinset = Finset.univ := by
  ext ⟨i,l,r⟩
  simp [inputs]

theorem inputs_length (j : ℕ) :
    (inputs S T j).length = Fintype.card S * (Fintype.card T * Fintype.card (Row S T j)) := by
  simp [inputs,List.length_product]

/-- Materialize each coefficient once at its level. Monomials are generated
by Scan, without enumerating ordered words. -/
def build (d : ℕ) (aa : U → S → List ℤ) (bb : U → T → List ℤ) :
    (j : ℕ) → List U → Table (Row S T j) × ℕ
  | 0, _ => tabulate (fun _ => ([1],0)) (Scan.rowList S T 0)
  | j+1, [] => tabulate (fun _ => ([0],0)) (Scan.rowList S T (j+1))
  | j+1, u::us =>
    let prev := build d aa bb j us
    let is := inputs S T j
    let next := tabulate (fun r => cell d (aa u) (bb u) (read prev.1) r is)
      (Scan.rowList S T (j+1))
    (next.1,prev.2+next.2)

theorem build_rep (a : U → S → P) (b : U → T → P)
    (ha : ∀ u i, Small (a u i) d B) (hb : ∀ u i, Small (b u i) d B)
    (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (ra : ∀ u i, Dense.Rep (aa u i) (a u i)) (rb : ∀ u i, Dense.Rep (bb u i) (b u i))
    (j : ℕ) (us : List U) (r : Row S T j) :
    Dense.Rep (read (build d aa bb j us).1 r) (coeff a b j us r) := by
  induction j generalizing us with
  | zero =>
    have eq : r = (Sym.nil,Sym.nil) := Prod.ext (Sym.eq_nil_of_card_zero _)
      (Sym.eq_nil_of_card_zero _)
    rw [build,read_tabulate _ _ (Scan.mem_rowList r),coeff,Pi.single_apply,ite_eq_left eq]
    simpa using Dense.Rep.C 1
  | succ j ih =>
    cases us with
    | nil =>
      rw [build,read_tabulate _ _ (Scan.mem_rowList r),coeff]
      simpa using Dense.Rep.C 0
    | cons u us =>
      simp only [build,read_tabulate _ _ (Scan.mem_rowList r),coeff,step_eq]
      rw [← inputs_univ j]
      exact cell_rep _ _ _ (ha u) (hb u) (coeff_small a b ha hb j us) _ _ _
        (ra u) (rb u) (ih us) _ _ (inputs_nodup j)

theorem build_slots (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (j : ℕ) (us : List U) (r : Row S T j) :
    (read (build d aa bb j us).1 r).length ≤ deg d j + 1 := by
  cases j with
  | zero => simp [build,read_tabulate _ _ (Scan.mem_rowList r)]
  | succ j =>
    cases us with
    | nil => simp [build,read_tabulate _ _ (Scan.mem_rowList r)]
    | cons u us =>
      simp only [build,read_tabulate _ _ (Scan.mem_rowList r)]
      exact (cell_resources _ _ _ _ _).1

/-- Actual table size and number of visits plus dense arithmetic calls.
D may be any common bound for all levels up to j. -/
theorem build_resources (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (j : ℕ) (us : List U) (D : ℕ) (hd : ∀ l ≤ j, Fintype.card (Row S T l) ≤ D) :
    (build d aa bb j us).1.length = Fintype.card (Row S T j) ∧
      (build d aa bb j us).2 ≤ j * (4 * Fintype.card S * Fintype.card T * D^2) := by
  have base (k : ℕ) (v : ℤ) :
      (tabulate (fun _ => ([v],0)) (Scan.rowList S T k)).1.length = Fintype.card (Row S T k) ∧
      (tabulate (fun _ => ([v],0)) (Scan.rowList S T k)).2 = 0 := by
    simpa using tabulate_resources (fun _ => ([v],0)) (Scan.rowList S T k) (n := 0)
      (fun _ => le_rfl)
  induction j generalizing us with
  | zero => simpa [build] using base 0 1
  | succ j ih =>
    cases us with
    | nil =>
      simp only [build,(base (j+1) 0).1,(base (j+1) 0).2,Nat.zero_le,and_self]
    | cons u us =>
      have hp := (ih us (fun i hi => hd i (by omega))).2
      let f := fun r => cell d (aa u) (bb u) (read (build d aa bb j us).1) r (inputs S T j)
      have hn := tabulate_resources f (Scan.rowList S T (j+1))
        (fun r => (cell_resources _ _ _ r _).2)
      rw [Scan.length_rowList,inputs_length] at hn
      refine ⟨hn.1,?_⟩
      have hv : (tabulate f (Scan.rowList S T (j+1))).2 ≤
          4 * Fintype.card S * Fintype.card T * D^2 := by
        refine hn.2.trans ?_
        calc
          _ ≤ D * (4 * (Fintype.card S * (Fintype.card T * D))) := by
            gcongr
            · exact hd _ le_rfl
            · exact hd _ (by omega)
          _ = _ := by rw [pow_two]; ac_rfl
      rw [Nat.succ_mul j]
      exact Nat.add_le_add hp hv

theorem build_count [Nonempty S] [Nonempty T] (aa : U → S → List ℤ)
    (bb : U → T → List ℤ) (j : ℕ) (us : List U) :
    (build d aa bb j us).2 ≤
      j * (4 * Fintype.card S * Fintype.card T * (Fintype.card (Row S T j))^2) := by
  refine (build_resources aa bb j us _ ?_).2
  intro l hl
  simp only [Fintype.card_prod]
  exact Nat.mul_le_mul (Scan.degree_mono S hl) (Scan.degree_mono T hl)


/-- A bound on the actual dense lists, including their zero padding. -/
def Fits (A : List ℤ) (d B : ℕ) : Prop :=
  A.length ≤ d+1 ∧ ∀ k, |Dense.get A k| ≤ (2:ℤ)^B

theorem Fits.of_rep {A : List ℤ} {p : P} (len : A.length ≤ d+1)
    (rep : Dense.Rep A p) (h : Small p d B) : Fits A d B :=
  ⟨len,fun k => (rep.coeff k) ▸ h.2 k⟩

theorem Fits.mono {A : List ℤ} {d' B' : ℕ}
    (h : Fits A d B) (hd : d ≤ d') (hb : B ≤ B') : Fits A d' B' :=
  ⟨h.1.trans (Nat.succ_le_succ hd),
    fun k => (h.2 k).trans (pow_le_pow_right₀ (by decide) hb)⟩

/-- This includes all partial accumulators of the convolution, irrespective
of the order of summation. The singleton subsets bound the products. -/
theorem Fits.conv_partial {A C : List ℤ} (hA : Fits A d B) (hC : Fits C d B)
    {k : ℕ} (hk : k ≤ d) (I : Finset ℕ) (hi : I ⊆ Finset.range (k+1)) :
    |∑ i ∈ I, Dense.get A i * Dense.get C (k-i)| ≤ (2:ℤ)^(B+B+d) := by
  apply Small.sum_abs
  · have h := Finset.card_le_card hi
    rw [Finset.card_range] at h
    exact h.trans ((Nat.succ_le_succ hk).trans Nat.lt_two_pow_self)
  · intro i _
    rw [abs_mul,pow_add]
    exact mul_le_mul (hA.2 i) (hC.2 (k-i)) (abs_nonneg _) (pow_nonneg (by decide) _)

/-- All operands of the two products and addition in a call to cell, using
the real table of depth j. Allowing every duplicate-free sublist bounds
the accumulator after any number of steps as well as the full result. -/
theorem build_intermediates (a : U → S → P) (b : U → T → P)
    (ha : ∀ u i, Small (a u i) d B) (hb : ∀ u i, Small (b u i) d B)
    (aa : U → S → List ℤ) (bb : U → T → List ℤ)
    (ra : ∀ u i, Dense.Rep (aa u i) (a u i)) (rb : ∀ u i, Dense.Rep (bb u i) (b u i))
    (la : ∀ u i, (aa u i).length ≤ d+1) (lb : ∀ u i, (bb u i).length ≤ d+1)
    (u : U) (us : List U) (r : Row S T (j+1)) (i : Index S T j)
    (is : List (Index S T j)) (nd : is.Nodup) :
    let cc := read (build d aa bb j us).1
    let ab := Dense.mul (d+d) (aa u i.1) (bb u i.2.1)
    let abc := Dense.mul (deg d (j+1)) ab (cc i.2.2)
    let good := fun A => Fits A (deg d (j+1)) (budget d B (j+1))
    good (aa u i.1) ∧ good (bb u i.2.1) ∧ good (cc i.2.2) ∧ good ab ∧ good abc ∧
      good (cell d (aa u) (bb u) cc r is).1 := by
  have hc := coeff_small a b ha hb j us
  have rc := build_rep a b ha hb aa bb ra rb j us
  have hab := (ha u i.1).mul (hb u i.2.1)
  have eq : d+d+deg d j = deg d (j+1) := by simp [deg,Nat.succ_mul,add_comm]
  have habc := hab.mul (hc i.2.2)
  rw [eq] at habc
  have rab := (ra u i.1).mul (rb u i.2.1) hab.1
  have rabc := rab.mul (rc i.2.2) habc.1
  have hbits := bits_step (Fintype.card S) (Fintype.card T) d B j
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (Fits.of_rep (la _ _) (ra _ _) (ha _ _)).mono (by omega) (by omega)
  · exact (Fits.of_rep (lb _ _) (rb _ _) (hb _ _)).mono (by omega) (by omega)
  · exact (Fits.of_rep (build_slots aa bb j us _) (rc _) (hc _)).mono (by omega) (by omega)
  · exact (Fits.of_rep (by simp [Dense.mul]) rab hab).mono (by omega) (by omega)
  · exact (Fits.of_rep (by simp [Dense.mul]) rabc habc).mono le_rfl (by omega)
  · exact Fits.of_rep (cell_resources _ _ _ _ _).1
      (cell_rep _ _ _ (ha u) (hb u) hc _ _ _ (ra u) (rb u) rc r is nd)
      (partial_small _ _ _ (ha u) (hb u) hc r _)

theorem deg_mono (d : ℕ) : Monotone (deg d) := fun _ _ h => Nat.mul_le_mul_right _ h

theorem bits_mono (s t d b : ℕ) : Monotone (bits s t d b) := by
  intro i j h
  exact Nat.mul_le_mul h (by have := deg_mono d h; omega)

/-- At depth j the table enumerates its rows. Every positive depth also
enumerates the preceding rows to generate input triples. -/
def scans (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (j : ℕ) :=
  ∑ l ∈ Finset.range j, (Scan.candidates S l + Scan.candidates T l)

def buildScans (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] :
    ℕ → List U → ℕ
  | 0, _ => scans S T 0
  | j+1, [] => scans S T (j+1)
  | j+1, _::us => buildScans S T j us + scans S T j + scans S T (j+1)

omit [LinearOrder S] [LinearOrder T] in
theorem buildScans_le [Nonempty S] [Nonempty T] (j : ℕ) (us : List U) :
    buildScans S T j us ≤
      (2*j+1) * (j * (Fintype.card (Row S T j) * (Fintype.card S + Fintype.card T))) := by
  have bound : ∀ l ≤ j, ∀ vs : List U, buildScans S T l vs ≤ (2*l+1) * scans S T j := by
    intro l
    induction l with
    | zero => simp [buildScans,scans]
    | succ l ih =>
      intro h vs
      have sub (m : ℕ) (hm : m ≤ j) : scans S T m ≤ scans S T j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hm)
      have h₁ := sub l (by omega)
      have h₂ := sub (l+1) h
      have eq : (2*(l+1)+1) * scans S T j =
          (2*l+1) * scans S T j + scans S T j + scans S T j := by ring
      cases vs with
      | nil => rw [buildScans,eq]; omega
      | cons v vs =>
        have hp := ih (by omega) vs
        rw [buildScans,eq]
        omega
  exact (bound j le_rfl us).trans (Nat.mul_le_mul_left _ (Scan.row_candidates_total S T j))

end OCT.Coefficients
