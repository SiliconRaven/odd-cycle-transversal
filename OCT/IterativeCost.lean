import OCT.Iterative
import OCT.Time
import OCT.BitWork

/-! Bit charges for the iterative compression schedule. Vertices are
numbered in increasing order, the graph is supplied by its adjacency
table, and oracle answers are Boolean tables. No fee is incurred at
prefixes after the first failure or on the no-compression branch. -/

namespace OCT.IterativeCost

open Iterative

/-- Local work includes storing a successful assignment as four bit tables.
The relation deciders and enumeration instances are those of the actual call. -/
abbrev Fee := (W H : Type) → [DecidableEq W] → [DecidableEq H] →
  [Fintype W] → [Fintype H] → (G : Instance W H) →
  [DecidableRel G.inside] → [DecidableRel G.cross] → [DecidableRel G.outside] → ℕ → ℕ

def Bounded (q : Fee) (n k B : ℕ) : Prop :=
  ∀ (W H : Type) [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross]
    [DecidableRel G.outside], Network.Enumerates G → Fintype.card W = k+1 →
      Fintype.card W + Fintype.card H ≤ n → q W H G k ≤ B

/-- Address tables of at most I² slots. Comparisons against the input
budget require its bit length, not k iterations. -/
def width (I : ℕ) := 2*I + 4

theorem indices_fit {k I : ℕ} (hk : k < 2^I) :
    k+1 < 2^width I ∧ I^2+1 < 2^width I := by
  have h : I+1 ≤ 2^I := Nat.lt_two_pow_self
  constructor
  · exact (show k+1 ≤ 2^I from hk).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
  · calc
      _ ≤ (I+1)^2 := by ring_nf; omega
      _ ≤ (2^I)^2 := Nat.pow_le_pow_left h 2
      _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

/-- One list insertion checks the old list for membership, copies it and
appends a vertex. Sorting by insertion into an ordered list uses the
same two scans. -/
def insertWork (I : ℕ) := 2 * BitWork.scan I (width I) + BitWork.word (width I)

/-- Count the initial enumeration, sorting, the trivial all-vertices
branch, and a final output scan even when the instance fails. -/
def setup (I : ℕ) :=
  I * insertWork I + 2 * BitWork.scan I (width I) + BitWork.word (width I)

/-- Rebuild the tail's finset by at most I insertions, then insert the new
vertex into S and A. Count a cardinality scan, guard and call-counter work. -/
def enlarge (I : ℕ) :=
  (I+2) * insertWork I + BitWork.scan I (width I) + 4 * BitWork.word (width I)

/-- Form T minus A by membership tests. Enumerate and sort both sides,
copy base colors, and charge for materializing all three induced edge
tables by scanning the original table at every pair. -/
def prepare (I : ℕ) :=
  I * (BitWork.scan I (width I) + BitWork.word (width I)) +
  2 * I * insertWork I + I * (BitWork.scan I (width I) + BitWork.word (width I)) +
  3 * I^2 * (BitWork.scan (I^2) (width I) + BitWork.word (width I))

/-- Two filters of T. At each vertex test both sides, look up the
returned bit, and write it. Allow rebuilding T minus A in both filters. -/
def collect (I : ℕ) :=
  2 * I * (I * (BitWork.scan I (width I) + BitWork.word (width I)) +
    3 * BitWork.scan I (width I) + BitWork.word (width I))

def stepWork (I : ℕ) := enlarge I + prepare I + collect I

theorem overhead_le (I : ℕ) : setup I + stepWork I ≤ (I+3)^20 := by
  unfold setup stepWork enlarge prepare collect insertWork BitWork.scan BitWork.word width
  ring_nf
  omega

variable {V : Type} [LinearOrder V] [Fintype V]
variable (q : Fee) (o : Oracle) (ok : Correct o) (G : SimpleGraph V)
  [dec : DecidableRel G.Adj] (k I : ℕ)

omit [Fintype V] dec in
private theorem color_ok (S : Finset V) (a : Solution V) (ha : Valid G S k a) (v : V) :
    ∀ u w, G.Adj u w → u ∈ insert v S \ insert v a.1 → w ∈ insert v S \ insert v a.1 →
      a.2 u ≠ a.2 w := by
  intro u w e hu hw
  exact (ha.enlarge v).2.2 u w e (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hw).1
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hw).2

/-- Account for the same split as Iterative.advance. Proof arguments
carrying the previous coloring invariant are erased. -/
def advanceWork (S : Finset V) (a : Solution V) (ha : Valid G S k a) (v : V) : ℕ :=
  let T := insert v S
  let A := insert v a.1
  if A.card ≤ k then enlarge I
  else
    let F := split G T A a.2 (color_ok G k S a ha v)
    letI : DecidableRel F.inside := fun u w => dec u w
    letI : DecidableRel F.cross := fun u w => dec u w
    letI : DecidableRel F.outside := fun u w => dec u w
    stepWork I + q _ _ F k

theorem advanceWork_le {B : ℕ} (h : Bounded q (Fintype.card V) k B)
    (S : Finset V) (a : Solution V) (ha : Valid G S k a) (v : V) :
    advanceWork q G k I S a ha v ≤ stepWork I + B := by
  unfold advanceWork
  dsimp only
  split
  · unfold stepWork; omega
  · rename_i hl
    apply Nat.add_le_add_left
    let F := split G (insert v S) (insert v a.1) a.2 (color_ok G k S a ha v)
    let : DecidableRel F.inside := fun u w => dec u w
    let : DecidableRel F.cross := fun u w => dec u w
    let : DecidableRel F.outside := fun u w => dec u w
    apply h _ _ F (enumerates_split ..)
    · rw [Fintype.card_coe]
      have he : (insert v a.1).card ≤ k+1 := (ha.enlarge v).2.1
      omega
    · have hh' : insert v a.1 ⊆ insert v S := (ha.enlarge v).1
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hh']
      have := Finset.card_le_univ (insert v S)
      have hh : (insert v a.1).card ≤ (insert v S).card := Finset.card_le_card (ha.enlarge v).1
      omega

omit [LinearOrder V] [Fintype V] dec in
private theorem cast_calls {S T : Finset V} {n m : ℕ}
    (h : Result G S k n = Result G T k m) (r : Result G S k n)
    (hst : S = T) (hnm : n = m) : (cast h r).calls = r.calls := by
  subst T
  subst m
  rfl

omit [Fintype V] in
theorem advance_calls (S : Finset V) (a : Solution V) (ha : Valid G S k a) (v : V) :
    (advance o ok G k S a ha v).calls = if (insert v a.1).card ≤ k then 0 else 1 := by
  unfold advance
  dsimp only
  split
  · simp [Result.yes, *]
  · split <;> simp [Result.yes, Result.no, *]

omit [Fintype V] in
theorem calls_step (vs : List V) (v : V) :
    (prefixes o ok G k (v :: vs)).calls = (prefixes o ok G k vs).calls +
      ((prefixes o ok G k vs).found.map (fun a => if (insert v a.1).card ≤ k then 0 else 1)).getD 0 := by
  rw [prefixes]
  dsimp only
  split <;> simp [Result.no, advance_calls, *] <;>
    rw [cast_calls G k _ _ (by simp) (by simp)]


def afterWork (vs : List V) (r : Result G vs.toFinset k vs.length) (v : V) : ℕ :=
  match eq : r.found with
  | none => BitWork.word (width I)
  | some a => advanceWork q G k I vs.toFinset a (r.sound a eq) v

/-- Mathematical charge on the execution of prefixes. The result at
each suffix is used to determine the next branch. The cost function
is not part of the runtime algorithm. -/
def prefixWork : List V → ℕ
  | [] => 0
  | v :: vs =>
    prefixWork vs + afterWork q G k I vs (prefixes o ok G k vs) v

theorem prefixWork_calls {B : ℕ} (h : Bounded q (Fintype.card V) k B) (vs : List V) :
    prefixWork q o ok G k I vs ≤ vs.length * stepWork I + (prefixes o ok G k vs).calls * B := by
  induction vs with
  | nil => simp [prefixWork]
  | cons v vs ih =>
    rw [prefixWork, calls_step, List.length_cons, Nat.succ_mul, Nat.add_mul]
    have hh : afterWork q G k I vs (prefixes o ok G k vs) v ≤ stepWork I +
        ((prefixes o ok G k vs).found.map (fun a => if (insert v a.1).card ≤ k then 0 else 1)).getD 0 * B := by
      unfold afterWork
      split
      · unfold stepWork enlarge
        omega
      · rename_i a eq
        simp only [eq, Option.map_some, Option.getD_some]
        by_cases ha : (insert v a.1).card ≤ k
        · simp [advanceWork, ha, stepWork]
          omega
        · rw [ite_eq_right ha, one_mul]
          exact advanceWork_le q G k I h _ _ _ _
    omega

theorem prefixWork_le {B : ℕ} (h : Bounded q (Fintype.card V) k B) (vs : List V) :
    prefixWork q o ok G k I vs ≤ vs.length * (stepWork I + B) := by
  rw [Nat.mul_add]
  exact (prefixWork_calls q o ok G k I h vs).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right B (prefixes o ok G k vs).bound) _)

def solveWork : ℕ :=
  setup I + if Fintype.card V ≤ k then 0
    else prefixWork q o ok G k I ((Finset.univ : Finset V).sort (· ≤ ·))

theorem solveWork_calls {B : ℕ} (h : Bounded q (Fintype.card V) k B) :
    solveWork q o ok G k I ≤
      setup I + Fintype.card V * stepWork I + (solve o ok G k).calls * B := by
  unfold solveWork solve
  by_cases hk : Fintype.card V ≤ k
  · simp [hk,Result.yes]
  · simp only [hk, dite_false, ite_false, eq_mp_eq_cast]
    rw [cast_calls G k _ _ (by simp) (by simp), Nat.add_assoc]
    apply Nat.add_le_add_left
    simpa using prefixWork_calls q o ok G k I h ((Finset.univ : Finset V).sort (· ≤ ·))

theorem solveWork_le {B : ℕ} (h : Bounded q (Fintype.card V) k B) :
    solveWork q o ok G k I ≤ setup I + Fintype.card V * (stepWork I + B) := by
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact (solveWork_calls q o ok G k I h).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right B (solve o ok G k).bound) _)

/-- Absorb the polynomial overhead into the same per-configuration resource
base. The exponent increment does not depend on the local solver. -/
theorem compose {R c T : ℕ} (hn : Fintype.card V ≤ I) (hI : 1 ≤ I)
    (hR : I+3 ≤ R) (hT : 1 ≤ T)
    (h : Bounded q (Fintype.card V) k (R^c*T)) :
    solveWork q o ok G k I ≤ I * R^(c+21) * T := by
  have hone : 1 ≤ R^c*T := Nat.mul_pos (Nat.pow_pos (by omega)) hT
  have hp : setup I + stepWork I ≤ R^20 :=
    (overhead_le I).trans (Nat.pow_le_pow_left hR _)
  have hadd : R^20+1 ≤ R^21 := by
    have h₂ : 2 ≤ R := by omega
    have h₁ : 1 ≤ R^20 := Nat.pow_pos (by omega)
    rw [pow_succ]
    exact (show R^20+1 ≤ R^20*2 by omega).trans (Nat.mul_le_mul_left _ h₂)
  calc
    _ ≤ setup I + Fintype.card V * (stepWork I + R^c*T) := solveWork_le q o ok G k I h
    _ ≤ I*setup I + I*(stepWork I+R^c*T) :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ hI) (Nat.mul_le_mul_right _ hn)
    _ = I*(setup I + stepWork I + R^c*T) := by ring
    _ ≤ I*(R^20*(R^c*T) + R^c*T) := by
      gcongr
      exact hp.trans (Nat.le_mul_of_pos_right _ hone)
    _ = I*((R^20+1)*(R^c*T)) := by ring
    _ ≤ I*(R^21*(R^c*T)) := by gcongr
    _ = _ := by rw [pow_add]; ring

theorem time_bound {L c C i : ℕ} {f : ℕ → ℝ}
    (hn : Fintype.card V ≤ I) (hI : 1 ≤ I) (hk : k < 2^I)
    (h : Bounded q (Fintype.card V) k
      ((I + k + 2 ^ Rates.block (k+1) i + Dimension.d (k+1) (Rates.block (k+1) i) + L + 2)^c *
        ⌈Real.exp (f (Rates.padded C (k+1) i))⌉₊)) :
    (k+1 < 2^width I ∧ I^2+1 < 2^width I) ∧
      solveWork q o ok G k I ≤ Time.work k I L (c+21) C f i := by
  refine ⟨indices_fit hk, compose q o ok G k I hn hI ?_ ?_ h⟩
  · have : 1 ≤ 2 ^ Rates.block (k+1) i := Nat.pow_pos (by decide)
    omega
  · exact Nat.ceil_pos.mpr (Real.exp_pos _)

end OCT.IterativeCost

