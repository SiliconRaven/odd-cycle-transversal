import OCT.Reduction
import OCT.Scan

/-! Section 7, full-scan accounting for construction of the frequency cover.
The layers are given tables. A word operation is a list-cell operation, a
vertex comparison, or arithmetic on the counters and the threshold B.
Short-circuiting a subset or membership test can only save scans. -/

namespace OCT.RegionCost

open Finset Regions

/-- At each new element copy the previous subsets with and without
the new element. Charge for copying their contents too. -/
def subsetWork : Nat → Nat
  | 0 => 1
  | i+1 => subsetWork i + 8*(i+1)*2^i

theorem subsetWork_le (i : Nat) : subsetWork i ≤ 8*(i+1)*2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    calc
      subsetWork (i+1) ≤ 8*(i+1)*2^i + 8*(i+1)*2^i := Nat.add_le_add_right ih _
      _ = 8*(i+1)*2^(i+1) := by ring
      _ ≤ _ := by gcongr; omega

/-- Scan.columnList uses merge sort both for the family and for the
keys in each comparison. Each split and merge visits at most the full
length, with at most that many comparisons. -/
def mergeWork (n : Nat) : Nat :=
  if n < 2 then n+1
  else mergeWork (n/2) + mergeWork (n-n/2) + 8*n
termination_by n
decreasing_by all_goals omega

theorem mergeWork_le (n : Nat) : mergeWork n ≤ 16*(n+1)^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [mergeWork]
    split
    · interval_cases n <;> decide
    · have a := ih (n/2) (by omega)
      have b := ih (n-n/2) (by omega)
      have e : n/2 + (n-n/2) = n := by omega
      have lo : 1 ≤ n/2 := by omega
      have hi : 1 ≤ n-n/2 := by omega
      generalize n/2 = x at *
      generalize n-x = y at *
      subst n
      nlinarith only [a,b,lo,hi,Nat.mul_le_mul_left x hi,Nat.mul_le_mul_left y lo]

private theorem sum_bound {α : Type} (s : Finset α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ s, f a ≤ c) : ∑ a ∈ s, f a ≤ s.card*c := by
  simpa using sum_le_sum h

section Layers
variable {U : Type} [Fintype U] [DecidableEq U]

/-- Count the actual proposed labels, including repetitions before biUnion. -/
def raw (b : Nat) (L : Nat → Family U) :=
  (∑ j ∈ range b, (L j).card) + ∑ Y ∈ L b, Y.powerset.card

omit [Fintype U] [DecidableEq U] in
theorem raw_le (b D : Nat) (L : Nat → Family U)
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card ≤ b) (cnt : ∀ j ≤ b, (L j).card ≤ D) :
    raw b L ≤ b*D + D*2^b := by
  unfold raw
  apply Nat.add_le_add
  · simpa using sum_bound (range b) _ D (fun j hj => cnt j (mem_range.mp hj).le)
  · refine (sum_bound _ _ (2^b) ?_).trans (Nat.mul_le_mul_right _ (cnt b le_rfl))
    intro Y hY
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (size b le_rfl Y hY)

theorem build_card (m b : Nat) (L : Nat → Family U) :
    (build m b L).card ≤ raw b L :=
  (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le (card_image_le.trans card_biUnion_le))

/-- Visit every member for a filtered cardinality. The full Cartesian
scan covers subset testing by repeated linear membership tests. -/
def weightWork (F : Family U) (J : Finset U) :=
  1 + ∑ Y ∈ F, 4*(J.card+1)*(Y.card+1)

/-- Each vertex and probe recomputes both weights, including the common
denominator. Also pay for insertion, multiplication, comparison and output. -/
def frequencyWork (F : Family U) :=
  ∑ J ∈ probes F, (1 + ∑ u : U,
    (weightWork F J + weightWork F (insert u J) + 8*(J.card+1)))

theorem frequencyWork_le (F : Family U) (t : Nat) (ht : 1 ≤ t)
    (hu : Fintype.card U < t) (hf : F.card ≤ t) (hp : (probes F).card ≤ 2*t^2) :
    frequencyWork F ≤ 38*t^6 := by
  have cs (Y : Finset U) : Y.card+1 ≤ t := by have := card_le_univ Y; omega
  have wc (J : Finset U) : weightWork F J ≤ 5*t^3 := by
    have each (Y : Finset U) : 4*(J.card+1)*(Y.card+1) ≤ 4*t*t := by
      gcongr <;> apply cs
    have e := sum_bound F _ _ (fun Y _ => each Y)
    calc
      weightWork F J ≤ 1 + F.card*(4*t*t) := Nat.add_le_add_left e _
      _ ≤ t^3 + t*(4*t*t) := Nat.add_le_add (Nat.one_le_pow _ _ ht) (Nat.mul_le_mul_right _ hf)
      _ = _ := by ring
  have each (J : Finset U) (u : U) :
      weightWork F J + weightWork F (insert u J) + 8*(J.card+1) ≤ 18*t^3 := by
    have a := wc J
    have b := wc (insert u J)
    have c := cs J
    have e : t ≤ t^3 := by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)
    omega
  unfold frequencyWork
  calc
    _ ≤ (probes F).card*(19*t^4) := sum_bound _ _ _ (by
      intro J _
      have a := sum_bound univ _ _ (fun u _ => each J u)
      rw [card_univ] at a
      calc
        _ ≤ 1 + Fintype.card U*(18*t^3) := Nat.add_le_add_left a _
        _ ≤ t^4 + t*(18*t^3) := Nat.add_le_add (Nat.one_le_pow _ _ ht) (Nat.mul_le_mul_right _ hu.le)
        _ = _ := by ring)
    _ ≤ (2*t^2)*(19*t^4) := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

end Layers

section Output
variable {H : Type} [Fintype H] [LinearOrder H] [DecidableEq H]

/-- Charge both key sorts afresh for every outer comparison. The sum
allows either key to be any member. A vertex comparison may use two
linear searches in the input enumeration (Scan.orderOfList). -/
def sortWork (C : Family H) :=
  mergeWork (Scan.columnList C).length *
    (1 + (Fintype.card H+1)*(∑ J ∈ C, (4*mergeWork J.card + 8*(J.card+1))))

omit [DecidableEq H] in
theorem sortWork_le (C : Family H) (t : Nat) (ht : 1 ≤ t) (hn : Fintype.card H < t)
    (hc : C.card ≤ 2*t^2) : sortWork C ≤ 20880*t^9 := by
  have low : 1 ≤ t^2 := Nat.one_le_pow _ _ ht
  have small : t ≤ t^2 := by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 2)
  have outer : mergeWork (Scan.columnList C).length ≤ 144*t^4 := by
    have len : (Scan.columnList C).length = C.card := length_sort _
    rw [len]
    calc
      _ ≤ 16*(C.card+1)^2 := mergeWork_le _
      _ ≤ 16*(3*t^2)^2 := by gcongr; omega
      _ = _ := by ring
  have inner (J : Finset H) : 4*mergeWork J.card + 8*(J.card+1) ≤ 72*t^2 := by
    have j := card_le_univ J
    have e : mergeWork J.card ≤ 16*t^2 := (mergeWork_le _).trans (by gcongr; omega)
    omega
  have total : (∑ J ∈ C, (4*mergeWork J.card + 8*(J.card+1))) ≤ 144*t^4 := by
    calc
      _ ≤ C.card*(72*t^2) := sum_bound _ _ _ (fun J _ => inner J)
      _ ≤ (2*t^2)*(72*t^2) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have w : 1 ≤ t^5 := Nat.one_le_pow _ _ ht
  unfold sortWork
  calc
    _ ≤ (144*t^4)*(t^5 + t*(144*t^4)) := by gcongr; omega
    _ = _ := by ring

/-- Compute B, enumerate short layers and subsets, deduplicate and
test frequencies, lift via Torso.liftSet, then sort the lifted family.
Each biUnion, image and union is charged a full quadratic duplicate scan
of all proposed labels. Comparing two sets by mutual inclusion takes
quadratic work in the vertex count. There are at most b + |L b| + 4
such passes, even if a union folds one family at a time. -/
def work (Z : Finset H) (m b : Nat) (L : Nat → Family ↥Z) (wordCost : Nat) :=
  let R := raw b L
  (wordCost+1) * (16 + (∑ Y ∈ L b, subsetWork Y.card) +
    16*(b+(L b).card+4)*(R+1)^2*(Fintype.card H+1)^2 +
    frequencyWork (L b) + (∑ J ∈ build m b L, 4*(J.card+1)) +
    sortWork (Reduction.lift Z m b L))

private theorem bound (Z : Finset H) (m b : Nat) (L : Nat → Family ↥Z) (wordCost D t : Nat)
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card ≤ b) (cnt : ∀ j ≤ b, (L j).card ≤ D)
    (big : 4 + 2^b + D + m + Fintype.card H + wordCost ≤ t) :
    work Z m b L wordCost ≤ t^20 := by
  have hb : b < 2^b := Nat.lt_two_pow_self
  have ht : 1 ≤ t := by omega
  have hn : Fintype.card H < t := by omega
  have hu : Fintype.card ↥Z < t := by rw [Fintype.card_coe]; exact (card_le_univ Z).trans_lt hn
  have hf := cnt b le_rfl
  have hr : raw b L ≤ 2*t^2 := by
    calc
      _ ≤ b*D + D*2^b := raw_le b D L size cnt
      _ ≤ t*t + t*t := by gcongr <;> omega
      _ = _ := by ring
  have hc := (build_card m b L).trans hr
  have probe : (probes (L b)).card ≤ 2*t^2 :=
    card_biUnion_le.trans ((Nat.le_add_left _ _).trans hr)
  have freq := frequencyWork_le (L b) t ht hu (by omega) probe
  have sort := sortWork_le (Reduction.lift Z m b L) t ht hn (card_image_le.trans hc)
  have generate : (∑ Y ∈ L b, subsetWork Y.card) ≤ 8*t^3 := by
    calc
      _ ≤ (L b).card*(8*t*t) := sum_bound _ _ _ (by
        intro Y hY
        have hy := size b le_rfl Y hY
        have sub : 2^Y.card ≤ 2^b := Nat.pow_le_pow_right (by decide) hy
        exact (subsetWork_le _).trans (by gcongr <;> omega))
      _ ≤ t*(8*t*t) := by gcongr; omega
      _ = _ := by ring
  have dedup : 16*(b+(L b).card+4)*(raw b L+1)^2*(Fintype.card H+1)^2 ≤ 144*t^7 := by
    have low : 1 ≤ t^2 := Nat.one_le_pow _ _ ht
    calc
      _ ≤ 16*t*(3*t^2)^2*t^2 := by gcongr <;> omega
      _ = _ := by ring
  have lift : (∑ J ∈ build m b L, 4*(J.card+1)) ≤ 8*t^3 := by
    calc
      _ ≤ (build m b L).card*(4*t) := sum_bound _ _ _ (by
        intro J _
        have := card_le_univ J
        omega)
      _ ≤ (2*t^2)*(4*t) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have c : 21100 ≤ t^10 :=
    (by decide : 21100 ≤ 4^10).trans (Nat.pow_le_pow_left (by omega) _)
  have d : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have e : t^3 ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have f : t^6 ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have g : t^7 ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  calc
    work Z m b L wordCost ≤ t*(21100*t^9) := by
      unfold work
      apply Nat.mul_le_mul <;> omega
    _ ≤ t*(t^10*t^9) := by gcongr
    _ = _ := by ring

theorem work_le (Z : Finset H) (m b : Nat) (L : Nat → Family ↥Z) (wordCost D : Nat)
    (size : ∀ j ≤ b, ∀ Y ∈ L j, Y.card ≤ b) (cnt : ∀ j ≤ b, (L j).card ≤ D) :
    work Z m b L wordCost ≤ (4 + 2^b + D + m + Fintype.card H + wordCost)^20 :=
  bound Z m b L wordCost D _ size cnt le_rfl

end Output

/-- Scalar arithmetic in the frequency test never multiplies B by a
number larger than the layer size. -/
theorem product_le {U : Type} [DecidableEq U] (F : Family U) (J : Finset U) (m b D : Nat)
    (h : F.card ≤ D) : Dimension.B m b * weight F J ≤ (100*m^2+1)*D := by
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
  · exact (card_filter_le _ _).trans h

end OCT.RegionCost
