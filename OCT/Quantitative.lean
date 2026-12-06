import OCT.Budget
import OCT.IterativeCost

/-! Costs of the strategy that always uses the same dyadic index.
The parameter q in the charges is an analysis budget. The solver need
not compute q, exponent estimates, binomial coefficients or cost proofs. -/
namespace OCT.Fixed

open Resources
variable {q : ℕ}

private def Paid (q T a x : ℕ) := x ≤ q^a*T

private theorem paid {x a T : ℕ} (h : Within q a x) (hT : 1 ≤ T) : Paid q T a x :=
  h.trans (Nat.le_mul_of_pos_right _ hT)

private theorem scale {x y a b T : ℕ} (h : Within q a x) (g : Paid q T b y) :
    Paid q T (a+b) (x*y) := by
  unfold Paid
  rw [pow_add, mul_assoc]
  exact Nat.mul_le_mul h g

private theorem plus {x y a b T : ℕ} (hq : 2 ≤ q) (h : Paid q T a x) (g : Paid q T b y) :
    Paid q T (max a b + 1) (x+y) := by
  have h' : Within q a (q^a) := le_rfl
  have g' : Within q b (q^b) := le_rfl
  exact (Nat.add_le_add h g).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (h'.add g' hq))

variable (p : Preprocess.Procedure) (pt : Preprocess.Cost) (sat : SatSearch.SAT)
  (st : RegionSearch.Cost) (I c i : ℕ)

/-- Include enumeration checks, preprocessing, constructing the queries,
and search with a full graph/label scan per word operation. The extra
factor on SAT work is an overestimate. -/
def fee : IterativeCost.Fee :=
  fun W H _ _ _ _ G _ _ _ k =>
    let q := Envelope.q k I (Envelope.scale c) i
    let w := Envelope.scalar q
    if hg : Network.Enumerates G then
      let Z := Preprocess.wrap p W H G hg
      let rs := Solver.queries G hg Z k i
      let n := Rates.padded Solver.factor (k+1) i
      (Preprocess.work p pt G hg w + BuildCost.work w G hg Z k i) +
        w*((I+2)^4 + RegionSearch.work sat G hg k n rs st)
    else w*(I+2)^4

def degree (a e : ℕ) :=
  max (max (32*(a+12)) BuildCost.exponent + 1)
    (30 + (max 8 (18*26 + (max (16*(9*e)) 0 + 1)) + 1)) + 1

variable {p pt sat st I c i} {k a e : ℕ} {f : ℕ → ℝ}

private theorem estimate {I v r n q T pre build w s a e : ℕ}
    (h2 : 2 ≤ q) (hT : 1 ≤ T) (hI : v ≤ I) (hIq : I ≤ q)
    (hr : Within q 3 r) (hn : Within q 15 n) (hw : Within q 30 w)
    (hpre : Within q (32*(a+12)) pre) (hbuild : Within q BuildCost.exponent build)
    (hsat : s ≤ (v + r + n + 2)^26 * ((n+2)^(9*e)*T + 1)) :
    Paid q T (degree a e) ((pre + build) + w*((I+2)^4 + s)) := by
  let cap := (n+2)^(9*e)*T
  have hy : Within q 1 2 := Within.linear h2
  have hlen : Within q 1 (v) := Within.linear (hI.trans hIq)
  have hn' : Within q 16 (n+2) := hn.add hy h2
  have ha : Within q 18 (v + r + n + 2) :=
    ((((hlen.add hr h2).add hn h2).add hy h2)).raise (by omega) (by decide)
  have hcap : Paid q T (16*(9*e)) cap := Nat.mul_le_mul_right T (hn'.pow (9*e))
  have hplus := plus h2 hcap (paid (show Within q 0 1 from le_rfl) hT)
  have hsearch : Paid q T (18*26 + (max (16*(9*e)) 0 + 1))
      s := hsat.trans (scale (ha.pow 26) hplus)
  have hg' : Within q 8 ((I+2)^4) := ((Within.linear hIq).add hy h2).pow 4
  exact plus h2 (paid (hpre.add hbuild h2) hT) (scale hw (plus h2 (paid hg' hT) hsearch))

private theorem variables_ok : varDegree Solver.factor ≤ 15 := by decide

theorem fee_bound (hp : Preprocess.Spec p c) (ht : Preprocess.Polynomial pt a)
    (hs : Premises.Solver sat st f e) (hi : i ≤ Nat.log 2 (k+1)) :
    IterativeCost.Bounded (fee p pt sat st I c i) I k
      (Envelope.q k I (Envelope.scale c) i ^ degree a e *
        ⌈Real.exp (f (Rates.padded Solver.factor (k+1) i))⌉₊) := by
  intro W H _ _ _ _ G _ _ _ hg hm hI
  let Z := Preprocess.wrap p W H G hg
  let rs := Solver.queries G hg Z k i
  let n := Rates.padded Solver.factor (k+1) i
  let q := Envelope.q k I (Envelope.scale c) i
  let T := ⌈Real.exp (f n)⌉₊
  let cap := (n+2)^(9*e)*T
  have hT : 1 ≤ T := Nat.ceil_pos.mpr (Real.exp_pos _)
  have h4 : 4 ≤ q := Envelope.four ..
  have h2 : 2 ≤ q := by omega
  have hIq : I ≤ q := (base_bounds ..).2.1
  obtain ⟨_, hsiz, hcnt⟩ := Solver.queries_spec G hg hm i Z (Preprocess.covers hp W H G hg)
  have hr : Within q 3 rs.length := (catalogue ..).smaller hcnt
  have hn₀ : Within q (varDegree Solver.factor) n := padded Solver.factor hi
  have hn : Within q 15 n := hn₀.raise (by omega) variables_ok
  have hsat := RegionSearch.work_poly sat G hg k n rs st cap hsiz (hs.oracle n)
  have hw : Within q 30 (Envelope.scalar q) := Envelope.scalar_bound h2
  have hpre : Within q (32*(a+12)) (Preprocess.work p pt G hg (Envelope.scalar q)) :=
    Budget.pre_bound p ht G hg h4 (hI.trans hIq)
  have hbuild : Within q BuildCost.exponent (BuildCost.work (Envelope.scalar q) G hg Z k i) :=
    Budget.query_bound G hg Z hm hI (Envelope.grid hp G hg hm)
  simp only [fee, dite_eq_left hg]
  exact estimate h2 hT hI hIq hr hn hw hpre hbuild hsat


/-- With divisors 4 and 16 one successful iteration discards two or
four low bits, respectively. The return value counts successful shifts. -/
def groupLog (d : ℕ) (hd : 1 < d) (x : ℕ) : ℕ :=
  if d ≤ x then groupLog d hd (x / d) + 1 else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) hd

theorem groupLog_eq (d : ℕ) (hd : 1 < d) (x : ℕ) : groupLog d hd x = Nat.log d x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [groupLog]
    split
    · rename_i h
      rw [ih _ (Nat.div_lt_self (by omega) hd), Nat.log_of_one_lt_of_le hd h]
    · exact (Nat.log_of_lt (by omega)).symm

def choose (k : ℕ) := groupLog 16 (by decide) (groupLog 4 (by decide) (k+1))

theorem choose_eq (k : ℕ) : choose k = Rates.index (k+1) := by
  simp only [choose, groupLog_eq, Rates.index]

/-- Charge even the two failed final tests and initialization of m.
Eight word operations per iteration allow comparison, shift, increment,
storage and control. The width includes the constants and every counter. -/
def indexWork (k : ℕ) :=
  let w := Nat.log 2 (k+1) + 6
  8 * (3 + groupLog 4 (by decide) (k+1) + choose k) * BitWork.word w

theorem index_fits (k : ℕ) :
    max 16 (k+1) < 2 ^ (Nat.log 2 (k+1) + 6) ∧
      groupLog 4 (by decide) (k+1) ≤ k+1 ∧ choose k ≤ k+1 := by
  refine ⟨max_lt ?_ ?_, by rw [groupLog_eq]; exact Nat.log_le_self ..,
    by rw [choose_eq]; exact (Rates.index_le _).trans (Nat.log_le_self ..)⟩
  · exact (by decide : 16 < 2^6).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem index_bound (hq : 4 ≤ q) (hm : k + 2 ≤ q) : Within q 19 (indexWork k) := by
  have h₁ : Nat.log 2 (k+1) + 6 + 1 ≤ q^2 := by
    nlinarith [Nat.log_le_self 2 (k+1)]
  obtain ⟨_, hg, hc⟩ := index_fits k
  have h₂ : 3 + groupLog 4 (by decide) (k+1) + choose k ≤ q^2 := by nlinarith
  have h₃ : 8192 ≤ q^13 := Nat.pow_le_pow_left (by omega : 2 ≤ q) 13
  calc
    _ = 8192 * (3 + groupLog 4 (by decide) (k+1) + choose k) *
        (Nat.log 2 (k+1) + 6 + 1)^2 := by unfold indexWork BitWork.word; ring
    _ ≤ q^13 * q^2 * (q^2)^2 := by gcongr
    _ = q^19 := by ring

private theorem combine {I b t x y : ℕ} (hI : 1 ≤ I) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hx : Within q 19 x) (hy : y ≤ I*q^(b+21)*t) : x+y ≤ I*q^(b+22)*t := by
  have hl : x ≤ q^(b+21) := hx.raise (by omega) (by omega)
  have hl' : x ≤ I*q^(b+21)*t := (hl.trans (Nat.le_mul_of_pos_left _ hI)).trans
    (Nat.le_mul_of_pos_right _ ht)
  calc
    _ ≤ 2 * (I*q^(b+21)*t) := by omega
    _ ≤ q * (I*q^(b+21)*t) := Nat.mul_le_mul_right _ hq
    _ = _ := by rw [show q^(b+22) = q*q^(b+21) from pow_succ' ..]; ring

variable {V : Type} [Fintype V] [LinearOrder V]

def solve (p : Preprocess.Procedure) {c : ℕ} (hp : Preprocess.Spec p c)
    (sat : SatSearch.SAT) (hs : SatSearch.Spec sat)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :=
  Solver.solve (Preprocess.wrap p) (Preprocess.covers hp) sat hs G k (choose k)

def solveWork (p : Preprocess.Procedure) {c : ℕ} (hp : Preprocess.Spec p c)
    (pt : Preprocess.Cost) (sat : SatSearch.SAT) (hs : SatSearch.Spec sat)
    (st : RegionSearch.Cost) (G : SimpleGraph V) [DecidableRel G.Adj] (k I : ℕ) :=
  let i := choose k
  indexWork k + IterativeCost.solveWork (fee p pt sat st I c i)
    (Solver.compress (Preprocess.wrap p) sat i)
    (Solver.compress_correct (Preprocess.covers hp) hs i) G k I

theorem work_le (hp : Preprocess.Spec p c) (ht : Preprocess.Polynomial pt a)
    (hs : Premises.Solver sat st f e) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ I) (hI : 1 ≤ I) (hk : k < 2^I) :
    solveWork p hp pt sat hs.spec st G k I ≤
      Time.work k I (Envelope.M (Envelope.scale c) k) (degree a e + 22) Solver.factor f
        (Rates.index (k+1)) := by
  let i := choose k
  let L := Envelope.M (Envelope.scale c) k
  let q := Resources.base k I L i
  let T := ⌈Real.exp (f (Rates.padded Solver.factor (k+1) i))⌉₊
  have hi : i ≤ Nat.log 2 (k+1) := by unfold i; rw [choose_eq]; exact Rates.index_le _
  have h : IterativeCost.Bounded (fee p pt sat st I c i) (Fintype.card V) k
      (q^(degree a e)*T) := by
    intro W H _ _ _ _ G _ _ _ hg hm hb
    exact fee_bound hp ht hs hi W H G hg hm (hb.trans hn)
  have hy := (IterativeCost.time_bound (fee p pt sat st I c i)
    (Solver.compress (Preprocess.wrap p) sat i) (Solver.compress_correct (Preprocess.covers hp) hs.spec i)
    G k I (L := L) (C := Solver.factor) (i := i) (f := f) (c := degree a e) hn hI hk h).2
  have hq : 4 ≤ q := Envelope.four k I (Envelope.scale c) i
  have ht' : 1 ≤ T := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hx := index_bound hq (base_bounds k I L i).2.2.1
  rw [← choose_eq]
  exact combine (b := degree a e) hI (by omega : 2 ≤ q) ht' hx hy

open Filter
open scoped Asymptotics

/-- The quantitative algorithm uses a single explicit block size and
standard SAT decisions. I bounds the encoded input, including k in binary.
The work estimate includes index selection and iterative compression. -/
theorem oct (p : Preprocess.Procedure) {c : ℕ} (hp : Preprocess.Spec p c)
    (pt : Preprocess.Cost) {a : ℕ} (ht : Preprocess.Polynomial pt a)
    (sat : SatSearch.SAT) (st : RegionSearch.Cost) {f : ℕ → ℝ} {e : ℕ}
    (hs : Premises.Solver sat st f e) (hrate : f =O[atTop] Rates.satRate) :
    ∃ E : ℕ, ∃ g : ℕ → ℝ,
      (∀ k, 0 ≤ g k) ∧ Tendsto (fun k => g k / k) atTop (nhds 0) ∧
      g =O[atTop] Rates.octRate ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (k I : ℕ), Fintype.card V ≤ I → 1 ≤ I → k < 2^I →
        let r := solve p hp sat hs.spec G k
        (r.found.isSome = true ↔ ∃ D : Finset V, D.card ≤ k ∧
          (G.induce {u | u ∉ D}).IsBipartite) ∧
        (∀ s, r.found = some s → s.1.card ≤ k ∧ (G.induce {u | u ∉ s.1}).IsBipartite) ∧
        (solveWork p hp pt sat hs.spec st G k I : ℝ) ≤ (I + 2 : ℝ)^E * (2 : ℝ)^g k := by
  obtain ⟨A, hA, hM⟩ := Envelope.quasi (Envelope.scale c)
  obtain ⟨B, hB, hr⟩ := Premises.of_bigO hrate
  let d := degree a e + 22
  have hf : 0 < Solver.factor := by decide
  refine ⟨3*d+3, Premises.single A d Solver.factor f, Premises.binary_nonneg _,
    Premises.single_sublinear hA hB hf hr, Premises.single_rate hA hB hf hr, ?_⟩
  intro V _ _ G _ k I hn hI hk
  refine ⟨Solver.solve_iff _ _ _ _ _ _ _, ?_, ?_⟩
  · intro s he
    have hv := (Iterative.valid_iff_bipartite s.1).mp
      ⟨s.2, (solve p hp sat hs.spec G k).sound s he⟩
    have eq : {u | u ∈ (Finset.univ : Finset V) ∧ u ∉ s.1} = {u | u ∉ s.1} := by ext; simp
    rw [eq] at hv
    exact hv.2
  · exact (Nat.cast_le.mpr (work_le hp ht hs G hn hI hk)).trans
      (Premises.single_budget hA hs.nonneg (hM k))

end OCT.Fixed
