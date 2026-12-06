import OCT.SatSearch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! §§8–9. The first successful padded region and the cost of the search.

We count finite-list scans in a word model. One cell charge covers bounded
control, construction or inspection of a list cell, and scalar operations
(including an input adjacency, base-color or equality query). SAT costs are
supplied separately, per query. Early exits from inner scans are charged as
full scans. The returned four functions are charged for tabulation on all
vertices once. This counts algorithmic work, not Lean evaluation time or
the bit cost of implementing the scalar operations. -/

namespace OCT.RegionSearch

open SatSearch (SAT Spec Formula Covers)
open Counter (Width3)

private def scan {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem scan_le {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, f x ≤ b) : scan xs f ≤ xs.length * b := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have h' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [scan, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

variable {W H : Type}

section Components
variable (G : Instance W H) [DecidableEq H] [DecidableRel G.outside]

/-- Charge the exact sequence of neighborhoods in CNF.ball. The square
allows list-based deduplication of H, scanning the current ball for each
vertex in H (both arc directions), and union by membership scans. -/
def expansionWork (v : H) : Nat → Nat
  | 0 => 1
  | i + 1 => expansionWork v i + 8 * (G.h.length + (CNF.ball G v i).card + 1)^2

def componentWork (v : H) :=
  8 * (G.h.length+1)^2 + expansionWork G v G.h.toFinset.card

theorem componentWork_le (allH : ∀ v, v ∈ G.h) (m : Nat) (hh : G.h.length < m) (v : H) :
    componentWork G v ≤ 64*m^3 := by
  have hm : 1 ≤ m := by omega
  have len := List.toFinset_card_le G.h
  have each (i : Nat) : (CNF.ball G v i).card ≤ G.h.toFinset.card :=
    Finset.card_le_card (fun x _ => List.mem_toFinset.mpr (allH x))
  have recBound (i : Nat) : expansionWork G v i ≤ 1 + i*(32*m^2) := by
    induction i with
    | zero => simp [expansionWork]
    | succ i ih =>
      have e := each i
      have le : G.h.length + (CNF.ball G v i).card + 1 ≤ 2*m := by omega
      calc
        expansionWork G v (i+1) ≤ (1 + i*(32*m^2)) + 8*(2*m)^2 := by
          simp only [expansionWork]; gcongr
        _ = _ := by ring
  have h := recBound G.h.toFinset.card
  have bound : componentWork G v ≤ 8*m^2 + (1 + m*(32*m^2)) := by
    unfold componentWork
    refine (Nat.add_le_add_left h _).trans ?_
    gcongr <;> omega
  have a : 1 ≤ m^3 := Nat.one_le_pow _ _ hm
  have b : m^2 ≤ m^3 := Nat.pow_le_pow_right hm (by decide)
  have e : m*(32*m^2) = 32*m^3 := by ring
  omega

/-- Scanning all incidences for one color pair, or recovering all outside
colors. Per seed, expand the component once. Charge the full W × H scan
(even for the pair test, which scans H alone), with component membership,
label indexing and reading an assignment by following up to n fixed bits. -/
def incidenceWork (n : Nat) :=
  8 + scan G.h (fun v => componentWork G v +
    32*(G.w.length+1)*(G.h.length+1)*(n+G.h.length+1))

theorem incidenceWork_le (allH : ∀ v, v ∈ G.h) (n m : Nat)
    (hw : G.w.length < m) (hh : G.h.length < m) (hn : n < m) :
    incidenceWork G n ≤ 136*m^4 := by
  have each (v : H) : componentWork G v +
      32*(G.w.length+1)*(G.h.length+1)*(n+G.h.length+1) ≤ 128*m^3 := by
    calc
      _ ≤ 64*m^3 + 32*m*m*(2*m) := by
        refine Nat.add_le_add (componentWork_le G allH m hh v) ?_
        gcongr <;> omega
      _ = _ := by ring
  have h := scan_le G.h _ _ (fun v _ => each v)
  calc
    incidenceWork G n ≤ 8 + G.h.length * (128*m^3) := Nat.add_le_add_left h _
    _ ≤ 8*m^4 + m*(128*m^3) := by
      have a : 1 ≤ m^4 := Nat.one_le_pow _ _ (by omega)
      apply Nat.add_le_add
      · omega
      · gcongr
    _ = _ := by ring

end Components

section Search

variable [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (dec : SAT) (G : Instance W H) (hg : Network.Enumerates G)
  [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside] (k n : Nat)

def padding (J : Finset H) := n - (CNF.labels (CNF.region G J)).length
def arity (J : Finset H) := (CNF.labels (CNF.region G J)).length + padding G n J

def attempt (J : Finset H) := SatSearch.solveRegion dec G hg J k (padding G n J)

/-- Stop at the first successful region. Record exactly the attempted prefix. -/
def visit : List (Finset H) → Option (CNF.Solution W H) × List (Finset H)
  | [] => (none, [])
  | J :: rest => match attempt dec G hg k n J with
    | some s => (some s, [J])
    | none =>
      let t := visit rest
      (t.1, J :: t.2)

def run (rs : List (Finset H)) := (visit dec G hg k n rs).1

theorem visited_prefix (rs : List (Finset H)) : (visit dec G hg k n rs).2 <+: rs := by
  induction rs with
  | nil => simp [visit]
  | cons J rs ih =>
    cases h : attempt dec G hg k n J <;> simp [visit, h, ih]

theorem run_spec (rs : List (Finset H)) (ok : Spec dec) :
    (run dec G hg k n rs).isSome = true ↔ ∃ J ∈ rs, CNF.Restricted G J k := by
  induction rs with
  | nil => simp [run, visit]
  | cons J rs ih =>
    have ha : (attempt dec G hg k n J).isSome = true ↔ CNF.Restricted G J k :=
      SatSearch.solveRegion_spec _ _ _ _ _ _ ok
    cases h : attempt dec G hg k n J <;> simp [run, visit, h] at ih ha ⊢
    · simpa [ha] using ih
    · exact Or.inl ha

theorem run_valid (rs : List (Finset H)) (ok : Spec dec) (s : CNF.Solution W H)
    (hs : run dec G hg k n rs = some s) : CNF.Valid G k s := by
  induction rs with
  | nil => simp [run, visit] at hs
  | cons J rs ih =>
    cases h : attempt dec G hg k n J with
    | none => exact ih (by simpa [run, visit, h] using hs)
    | some a =>
      have eq : a = s := by simpa [run, visit, h] using hs
      subst a
      exact SatSearch.solveRegion_valid _ _ _ _ _ _ ok s h

/-- Accounting uses the trace of the very same search as in attempt. -/
def calls (J : Finset H) : List (Formula (arity G n J)) :=
  (SatSearch.search dec (SatSearch.regionFormula G hg J k (padding G n J))).2

def clauseCap (n : Nat) := 106*n + (2*n)^2

theorem calls_bound (J : Finset H) (hsize : 23*(Fintype.card W + J.card) ≤ n) :
    arity G n J = n ∧ (calls dec G hg k n J).length ≤ n+1 ∧
      ∀ Q ∈ calls dec G hg k n J,
        Width3 Q ∧ Covers Q ∧ Q.length ≤ clauseCap n ∧ Q.flatten.length ≤ 3*clauseCap n := by
  have e := SatSearch.labels_length G hg J
  have m : 23*(Fintype.card W + J.card) + padding G n J = n := by unfold padding; omega
  have eq : arity G n J = n := by unfold arity; omega
  obtain ⟨h,c⟩ := SatSearch.solveRegion_bounds dec G hg J k (padding G n J)
  rw [m] at h c
  refine ⟨eq,h,?_⟩
  intro Q hQ
  obtain ⟨hw,hc,hl,hs⟩ := c Q hQ
  have small : 104*(Fintype.card W + J.card) + (2*(Fintype.card W + J.card))^2 + 2*n
      ≤ clauseCap n := by
    have sq : (2*(Fintype.card W + J.card))^2 ≤ (2*n)^2 := by gcongr; omega
    unfold clauseCap
    omega
  exact ⟨hw,hc,hl.trans small,hs.trans (Nat.mul_le_mul_left _ small)⟩

/-- The structural scan charge, exclusive of SAT itself.

* Both subtype selections, membership in J, construction of indicator and
  carry labels, copying labels, and final table reads for each input vertex.
* Expansion and color checks for every ordered pair, plus one full pass to
  recover the outside colors. The linear summand covers generating the
  exactly-one clauses. The pair test also pays for pair creation, filtering
  and emitting at most one binary clause.
* Carry-save compilation, including recursive wire renaming.
* Both renamings and padding. Width three permits at most three index
  searches per clause, then one scan through the formula per missing test.
* In SatSearch.walk each query copies the current clause list twice for
  the two unit appends. Charge both copies, one decision branch and trace
  entry, and materialization of the bit test. The initial decision receives
  the same allowance. -/
def localWork (J : Finset H) :=
  let R := CNF.region G J
  let a := arity G n J
  32*(G.w.length+G.h.length+1)*(J.card+1)*(a+1) +
    ((CNF.pairs R).length+1)*incidenceWork R a + 16*(R.w.length+1) +
    Counter.work R.w k +
    16*(a+1)*((CNF.compression G J k).length+1) +
    scan (calls dec G hg k n J) (fun Q => 8*(Q.length+1))

def scanBound (m : Nat) := 131072*m^6

private theorem cap_le (m : Nat) (hn : n < m) : clauseCap n + 1 ≤ 111*m^2 := by
  have sq : (2*n)^2 ≤ 4*m^2 := by
    calc
      _ ≤ (2*m)^2 := by gcongr
      _ = _ := by ring
  have h : m ≤ m^2 := by
    simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ m) (by decide : 1 ≤ 2))
  unfold clauseCap
  omega

theorem localWork_le (J : Finset H) (hsize : 23*(Fintype.card W + J.card) ≤ n) :
    localWork dec G hg k n J ≤ scanBound (Fintype.card W + Fintype.card H + n + 2) := by
  let m := Fintype.card W + Fintype.card H + n + 2
  let R := CNF.region G J
  have hm : 1 ≤ m := by omega
  have hn : n < m := by omega
  have w : G.w.length = Fintype.card W := by
    rw [← List.toFinset_card_of_nodup hg.wnodup, hg.wtotal, Finset.card_univ]
  have h : G.h.length = Fintype.card H := by
    rw [← List.toFinset_card_of_nodup hg.hnodup, hg.htotal, Finset.card_univ]
  have allW (u : W) : u ∈ G.w := List.mem_toFinset.mp (by simp [hg.wtotal])
  have allH (v : H) : v ∈ G.h := List.mem_toFinset.mp (by simp [hg.htotal])
  have rwlen : R.w.length ≤ n := by
    rw [show R = CNF.region G J from rfl, CNF.region_length G J allH hg.hnodup, w]
    omega
  have rhlen : R.h.length < m := (CNF.region_h_length G J).trans_lt (by omega)
  have rwsmall : R.w.length < m := rwlen.trans_lt hn
  obtain ⟨a,t,qs⟩ := calls_bound dec G hg k n J hsize
  have cb := cap_le n m hn
  have initial : 32*(G.w.length+G.h.length+1)*(J.card+1)*(n+1) ≤ 32*m^3 := by
    calc
      _ ≤ 32*m*m*m := by gcongr <;> omega
      _ = _ := by ring
  have pairs : (CNF.pairs R).length + 1 ≤ 5*m^2 := by
    have dim : (CNF.pairs R).length = 4 * R.w.length^2 := by
      simp only [CNF.pairs, List.length_product, List.length_cons, List.length_nil]
      ring
    have sq : R.w.length^2 ≤ m^2 := by gcongr
    have lo : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
    omega
  have tests : ((CNF.pairs R).length+1)*incidenceWork R n ≤ 680*m^6 := by
    calc
      _ ≤ (5*m^2)*(136*m^4) := Nat.mul_le_mul pairs
        (incidenceWork_le R (CNF.region_all G J allW allH).2 n m rwsmall rhlen hn)
      _ = _ := by ring
  have budget : Counter.work R.w k ≤ 100000*m^2 :=
    (Counter.work_le R.w k).trans (by gcongr; omega)
  have clauses : (CNF.compression G J k).length + 1 ≤ 111*m^2 := by
    have b : (CNF.compression G J k).length ≤ 104 * R.w.length + (2 * R.w.length)^2 :=
      CNF.budgeted_length R k
    have sq : (2*R.w.length)^2 ≤ (2*n)^2 := by gcongr
    unfold clauseCap at cb
    omega
  have number : 16*(n+1)*((CNF.compression G J k).length+1) ≤ 1776*m^3 := by
    calc
      _ ≤ 16*m*(111*m^2) := by gcongr; omega
      _ = _ := by ring
  have walk : scan (calls dec G hg k n J) (fun Q => 8*(Q.length+1)) ≤ 888*m^3 := by
    calc
      _ ≤ (calls dec G hg k n J).length * (888*m^2) := scan_le _ _ _ (by
        intro Q hQ
        have := (qs Q hQ).2.2.1
        omega)
      _ ≤ m * (888*m^2) := by gcongr; omega
      _ = _ := by ring
  have e : m ≤ m^6 := by simpa using (Nat.pow_le_pow_right hm (by decide : 1 ≤ 6))
  have f : m^2 ≤ m^6 := Nat.pow_le_pow_right hm (by decide)
  have g : m^3 ≤ m^6 := Nat.pow_le_pow_right hm (by decide)
  change localWork dec G hg k n J ≤ 131072*m^6
  unfold localWork
  dsimp only
  simp only [a]
  dsimp only [R] at tests rwsmall budget
  omega

abbrev Cost := (n : Nat) → Formula n → Nat

def oracleBound (ticks : Cost) (n cap : Nat) : Prop :=
  ∀ Q : Formula n, Width3 Q → Covers Q → Q.length ≤ clauseCap n → ticks n Q ≤ cap

def callCount (rs : List (Finset H)) :=
  scan (visit dec G hg k n rs).2 (fun J => (calls dec G hg k n J).length)

/-- Scan accounting for the visited prefix, plus the supplied cost of each
actual decision. The extra cell permits the empty-list test. -/
def work (rs : List (Finset H)) (ticks : Cost) :=
  1 + scan (visit dec G hg k n rs).2 (fun J =>
    localWork dec G hg k n J + scan (calls dec G hg k n J) (ticks _))

theorem callCount_le (rs : List (Finset H))
    (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) :
    callCount dec G hg k n rs ≤ rs.length*(n+1) := by
  have hp := visited_prefix dec G hg k n rs
  refine (scan_le _ _ (n+1) ?_).trans (Nat.mul_le_mul_right _ hp.length_le)
  intro J hJ
  exact (calls_bound _ _ _ _ _ _ (hsize J (hp.subset hJ))).2.1

theorem work_le (rs : List (Finset H)) (ticks : Cost) (cap : Nat)
    (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) (hc : oracleBound ticks n cap) :
    work dec G hg k n rs ticks ≤
      1 + rs.length * (scanBound (Fintype.card W + Fintype.card H + n + 2) + (n+1)*cap) := by
  have hp := visited_prefix dec G hg k n rs
  unfold work
  apply Nat.add_le_add_left
  refine (scan_le _ _ _ ?_).trans (Nat.mul_le_mul_right _ hp.length_le)
  intro J hJ
  have size := hsize J (hp.subset hJ)
  obtain ⟨e, count, each⟩ := calls_bound dec G hg k n J size
  refine Nat.add_le_add (localWork_le _ _ _ _ _ _ size) ?_
  refine (scan_le _ _ cap ?_).trans (Nat.mul_le_mul_right _ count)
  have hcap : oracleBound ticks (arity G n J) cap := by rwa [e]
  intro Q hQ
  obtain ⟨w,c,l,_⟩ := each Q hQ
  exact hcap Q w c (by simpa only [e] using l)

/-- Absorb all fixed constants into a single polynomial in graph order,
region count and padded SAT arity. No monotonicity of the SAT cost is used. -/
theorem work_poly (rs : List (Finset H)) (ticks : Cost) (cap : Nat)
    (hsize : ∀ J ∈ rs, 23*(Fintype.card W + J.card) ≤ n) (hc : oracleBound ticks n cap) :
    work dec G hg k n rs ticks ≤
      (Fintype.card W + Fintype.card H + rs.length + n + 2)^26 * (cap+1) := by
  let t := Fintype.card W + Fintype.card H + rs.length + n + 2
  have ht : 2 ≤ t := by omega
  have hm : 1 ≤ t := by omega
  have large : 131072 ≤ t^17 := by
    exact (by decide : 131072 ≤ 2^17).trans (Nat.pow_le_pow_left ht _)
  have small : n + 1 ≤ t^23 := by
    have : t ≤ t^23 := by simpa using (Nat.pow_le_pow_right hm (by decide : 1 ≤ 23))
    omega
  have bound : scanBound (Fintype.card W + Fintype.card H + n + 2) ≤ t^23 := by
    unfold scanBound
    calc
      _ ≤ t^17*t^6 := by gcongr; omega
      _ = _ := (pow_add t 17 6).symm
  have endstep : 1 ≤ t^24*(cap+1) := Nat.mul_pos (Nat.one_le_pow _ _ hm) (by omega)
  have sq : 2 ≤ t^2 := ht.trans (by
    simpa using (Nat.pow_le_pow_right hm (by decide : 1 ≤ 2)))
  calc
    work dec G hg k n rs ticks ≤
        1 + rs.length*(scanBound (Fintype.card W + Fintype.card H + n + 2) + (n+1)*cap) :=
      work_le _ _ _ _ _ _ _ _ hsize hc
    _ ≤ 1 + t*(t^23 + t^23*cap) := by gcongr; omega
    _ = 1 + t^24*(cap+1) := by rw [pow_succ' t 23, mul_assoc, mul_add (t^23), mul_one, add_comm (t^23 * cap)]
    _ ≤ 2*(t^24*(cap+1)) := by omega
    _ ≤ t^2*(t^24*(cap+1)) := Nat.mul_le_mul_right _ sq
    _ = t^26*(cap+1) := by rw [← mul_assoc, ← pow_add]

end Search
end OCT.RegionSearch
