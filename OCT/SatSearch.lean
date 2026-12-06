import OCT.CNF
import OCT.Network

/-! Sections 8–9. Index variables, pad with unit clauses, and recover a
witness by SAT decisions. Each query is recorded alongside the answer. -/

namespace OCT.SatSearch

open Counter (Sat Width3 rename)
abbrev Formula (n : Nat) := Counter.CNF (Fin n)

variable {n : Nat}

def Occurs (F : Formula n) (x : Fin n) : Prop :=
  ∃ c ∈ F, ∃ l ∈ c, l.1 = x

def Covers (F : Formula n) : Prop := ∀ x, Occurs F x

abbrev SAT := (n : Nat) → Formula n → Bool

/-- No behavior is required on malformed inputs or on unused variable names. -/
def Spec (dec : SAT) : Prop :=
  ∀ n (F : Formula n), Width3 F → Covers F → (dec n F = true ↔ ∃ a, Sat F a)

private def missing (F : Formula n) : List (Fin n) :=
  (List.finRange n).filter (fun x => !F.any (fun c => c.any (fun l => decide (l.1 = x))))

@[simp] private theorem mem_missing (F : Formula n) (x : Fin n) :
    x ∈ missing F ↔ ¬ Occurs F x := by
  simp [missing, Occurs]

/-- Fix every unused index, including the requested padding, by a unit clause. -/
def pad (F : Formula n) : Formula n :=
  F ++ (missing F).map (fun x => [(x,false)])

theorem pad_bounds (F : Formula n) (hw : Width3 F) :
    Width3 (pad F) ∧ Covers (pad F) ∧ (pad F).length ≤ F.length + n := by
  refine ⟨Counter.width_append _ _ |>.mpr ⟨hw, by simp [Width3]⟩, ?_, ?_⟩
  · intro x
    by_cases h : Occurs F x
    · obtain ⟨c,hc,l,hl,e⟩ := h
      exact ⟨c,List.mem_append_left _ hc,l,hl,e⟩
    · exact ⟨[(x,false)], List.mem_append_right _
        (List.mem_map.mpr ⟨x,(mem_missing F x).mpr h,rfl⟩), (x,false), by simp, rfl⟩
  · simp only [pad, List.length_append, List.length_map]
    apply Nat.add_le_add_left
    unfold missing
    exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem pad_iff (F : Formula n) : (∃ a, Sat (pad F) a) ↔ ∃ a, Sat F a := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,((Counter.sat_append _ _ _).mp h).1⟩
  · rintro ⟨a,h⟩
    let b (x : Fin n) := if x ∈ missing F then false else a x
    refine ⟨b,(Counter.sat_append _ _ _).mpr ⟨?_,?_⟩⟩
    · intro c hc
      obtain ⟨l,hl,e⟩ := h c hc
      have present : Occurs F l.1 := ⟨c,hc,l,hl,rfl⟩
      exact ⟨l,hl,by simpa [b, present] using e⟩
    · intro c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      exact ⟨(x,false),by simp,ite_eq_left hx⟩

section Numbering
variable {α : Type} [DecidableEq α] (xs : List α) (all : ∀ x, x ∈ xs) (extra : Nat)

/-- Take the first occurrence. The list need not be duplicate-free. -/
def index (x : α) : Fin (xs.length + extra) :=
  Fin.castAdd extra ⟨xs.idxOf x, List.idxOf_lt_length_of_mem (all x)⟩

def number (F : Counter.CNF α) : Formula (xs.length + extra) :=
  pad (rename (index xs all extra) F)

theorem number_bounds (F : Counter.CNF α) (hw : Width3 F) :
    Width3 (number xs all extra F) ∧ Covers (number xs all extra F) ∧
      (number xs all extra F).length ≤ F.length + (xs.length + extra) := by
  simpa only [number, Counter.length_rename] using
    pad_bounds _ ((Counter.width_rename (index xs all extra) F).mpr hw)

theorem unnumber (F : Counter.CNF α) (a : Fin (xs.length + extra) → Bool)
    (ha : Sat (number xs all extra F) a) : Sat F (a ∘ index xs all extra) :=
  (Counter.sat_rename _ _ _).mp ((Counter.sat_append _ _ _).mp ha).1

theorem number_iff (F : Counter.CNF α) :
    (∃ a, Sat (number xs all extra F) a) ↔ ∃ a, Sat F a := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,unnumber xs all extra F a h⟩
  · rintro ⟨a,h⟩
    apply (pad_iff _).mpr
    let b : Fin (xs.length + extra) → Bool :=
      Fin.addCases (fun i => a xs[i.val]) (fun _ => false)
    refine ⟨b,(Counter.sat_rename _ _ _).mpr ?_⟩
    have eq : b ∘ index xs all extra = a := by
      funext x
      simp only [Function.comp_apply, index, b, Fin.addCases_left, List.getElem_idxOf]
    rwa [eq]

end Numbering

private def fixBit (F : Formula n) (x : Fin n) (b : Bool) : Formula n :=
  F ++ [[(x,b)]]

@[simp] private theorem sat_fixBit (F : Formula n) (x : Fin n) (b : Bool) (a : Fin n → Bool) :
    Sat (fixBit F x b) a ↔ Sat F a ∧ a x = b := by simp [fixBit]

private theorem width_fixBit {F : Formula n} (hw : Width3 F) (x : Fin n) (b : Bool) :
    Width3 (fixBit F x b) := (Counter.width_append _ _).mpr ⟨hw, by simp [Width3]⟩

private theorem covers_fixBit {F : Formula n} (hc : Covers F) (x : Fin n) (b : Bool) :
    Covers (fixBit F x b) := by
  intro i
  obtain ⟨c,hc,l,hl,e⟩ := hc i
  exact ⟨c,List.mem_append_left _ hc,l,hl,e⟩

section Search
variable (dec : SAT)

private def walk : List (Fin n) → Formula n → (Fin n → Bool) × List (Formula n)
  | [], _ => (fun _ => false, [])
  | x :: xs, F =>
    let Q := fixBit F x true
    let b := dec n Q
    let r := walk xs (fixBit F x b)
    (fun y => if y = x then b else r.1 y, Q :: r.2)

private theorem walk_spec (ok : Spec dec) (xs : List (Fin n)) (F : Formula n)
    (hw : Width3 F) (hc : Covers F) (yes : ∃ a, Sat F a) :
    ∃ a, Sat F a ∧ ∀ y ∈ xs, (walk dec xs F).1 y = a y := by
  induction xs generalizing F with
  | nil => simpa using yes
  | cons x xs ih =>
    let b := dec n (fixBit F x true)
    have good := ok n _ (width_fixBit hw x true) (covers_fixBit hc x true)
    have next : ∃ a, Sat (fixBit F x b) a := by
      cases e : b
      · obtain ⟨a,ha⟩ := yes
        refine ⟨a,(sat_fixBit _ _ _ _).mpr ⟨ha, ?_⟩⟩
        cases h : a x
        · rfl
        · have pos : b = true := good.mpr ⟨a,(sat_fixBit _ _ _ _).mpr ⟨ha,h⟩⟩
          rw [e] at pos
          contradiction
      · exact good.mp e
    obtain ⟨a,ha,agree⟩ := ih _ (width_fixBit hw _ _) (covers_fixBit hc _ _) next
    obtain ⟨ha,hx⟩ := (sat_fixBit _ _ _ _).mp ha
    refine ⟨a,ha,?_⟩
    intro y hy
    change (if y = x then b else (walk dec xs (fixBit F x b)).1 y) = a y
    by_cases e : y = x
    · simp [e, hx]
    · rw [ite_eq_right e]
      exact agree y ((List.mem_cons.mp hy).resolve_left e)

private theorem walk_bounds (xs : List (Fin n)) (F : Formula n)
    (hw : Width3 F) (hc : Covers F) :
    (walk dec xs F).2.length = xs.length ∧
      ∀ Q ∈ (walk dec xs F).2, Width3 Q ∧ Covers Q ∧ Q.length ≤ F.length + xs.length := by
  induction xs generalizing F with
  | nil => simp [walk]
  | cons x xs ih =>
    let b := dec n (fixBit F x true)
    obtain ⟨hn,hq⟩ := ih _ (width_fixBit hw x b) (covers_fixBit hc x b)
    constructor
    · exact congrArg Nat.succ hn
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | h
      · exact ⟨width_fixBit hw _ _, covers_fixBit hc _ _, by simp [fixBit]⟩
      · obtain ⟨w,c,l⟩ := hq _ h
        refine ⟨w,c,?_⟩
        simp only [fixBit, List.length_append, List.length_cons, List.length_nil] at l ⊢
        omega

/-- A negative first decision stops the search. Otherwise fix one bit per query. -/
def search (F : Formula n) : Option (Fin n → Bool) × List (Formula n) :=
  if dec n F then
    let r := walk dec (List.finRange n) F
    (some r.1, F :: r.2)
  else (none, [F])

theorem search_spec (ok : Spec dec) (F : Formula n) (hw : Width3 F) (hc : Covers F) :
    ((search dec F).1.isSome = true ↔ ∃ a, Sat F a) ∧
      (∀ a, (search dec F).1 = some a → Sat F a) := by
  have iff := ok n F hw hc
  by_cases h : dec n F = true
  · obtain ⟨a,ha,he⟩ := walk_spec dec ok (List.finRange n) F hw hc (iff.mp h)
    have eq : (walk dec (List.finRange n) F).1 = a := funext fun i => he i (List.mem_finRange i)
    simpa [search, h, eq] using And.intro (iff.mp h) ha
  · have hn : ¬ ∃ a, Sat F a := mt iff.mpr h
    simp [search, h, hn]

theorem search_bounds (F : Formula n) (hw : Width3 F) (hc : Covers F) :
    (search dec F).2.length ≤ n + 1 ∧
      ∀ Q ∈ (search dec F).2, Width3 Q ∧ Covers Q ∧ Q.length ≤ F.length + n := by
  by_cases h : dec n F = true
  · obtain ⟨hn,hq⟩ := walk_bounds dec (List.finRange n) F hw hc
    rw [List.length_finRange] at hn hq
    simp only [search, h, ↓reduceIte, List.length_cons, hn, le_refl, true_and,
      List.forall_mem_cons]
    exact ⟨⟨hw,hc,by omega⟩,hq⟩
  · simp [search, h, hw, hc]

private theorem walk_congr (dec' : SAT) (xs : List (Fin n)) (F : Formula n)
    (agree : ∀ Q ∈ (walk dec xs F).2, dec n Q = dec' n Q) :
    walk dec xs F = walk dec' xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    simp only [walk, List.forall_mem_cons] at agree
    simp only [walk, ← agree.1, ih _ agree.2]

/-- A decision backend influences the result only at the queries on its
actual branch. The second backend need not agree on any other input. -/
theorem search_congr (dec' : SAT) (F : Formula n)
    (agree : ∀ Q ∈ (search dec F).2, dec n Q = dec' n Q) :
    search dec F = search dec' F := by
  by_cases h : dec n F = true
  · simp only [search, h, ↓reduceIte, List.forall_mem_cons] at agree
    have h' : dec' n F = true := agree.1.symm
    simp only [search, h, h', ↓reduceIte, walk_congr dec dec' _ _ agree.2]
  · have h' : dec' n F ≠ true := by
      rw [← agree F (by simp [search, h])]
      exact h
    simp [search, h, h']

end Search

theorem literal_bound (F : Formula n) (hw : Width3 F) : F.flatten.length ≤ 3 * F.length := by
  induction F with
  | nil => exact le_refl _
  | cons l F ih =>
    have h := hw l (List.mem_cons_self ..)
    have t := ih (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

section Region

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (dec : SAT) (G : Instance W H) (hg : Network.Enumerates G) (J : Finset H)

include hg in
private theorem allW (u : W) : u ∈ G.w := List.mem_toFinset.mp (by simp [hg.wtotal])

include hg in
private theorem allH (v : H) : v ∈ G.h := List.mem_toFinset.mp (by simp [hg.htotal])

include hg in
private theorem length_W : G.w.length = Fintype.card W := by
  rw [← List.toFinset_card_of_nodup hg.wnodup, hg.wtotal, Finset.card_univ]

include hg in
theorem labels_length :
    (CNF.labels (CNF.region G J)).length = 23 * (Fintype.card W + J.card) := by
  rw [CNF.labels_length, CNF.region_length G J (allH G hg) hg.hnodup, length_W G hg]

include hg in
private theorem allLabels : ∀ x, x ∈ CNF.labels (CNF.region G J) :=
  CNF.labels_all _ (CNF.region_all G J (allW G hg) (allH G hg)).1

variable [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
  (k extra : Nat)

def regionFormula : Formula ((CNF.labels (CNF.region G J)).length + extra) :=
  number _ (allLabels G hg J) extra (CNF.compression G J k)

theorem regionFormula_iff : (∃ a, Sat (regionFormula G hg J k extra) a) ↔ CNF.Restricted G J k :=
  (number_iff _ _ _ _).trans (CNF.restricted_iff G J k (allW G hg) (allH G hg)).symm

theorem regionFormula_bounds :
    let N := Fintype.card W + J.card
    let F := regionFormula G hg J k extra
    Width3 F ∧ Covers F ∧ F.length ≤ 104*N + (2*N)^2 + (23*N + extra) := by
  obtain ⟨hw,hl,_,_⟩ := CNF.compression_bounds G J k (allW G hg) (allH G hg) hg.hnodup
  obtain ⟨w,c,h⟩ := number_bounds _ (allLabels G hg J) extra _ hw
  rw [length_W G hg] at hl
  refine ⟨w,c,h.trans ?_⟩
  rw [labels_length G hg J]
  exact Nat.add_le_add_right hl _

def solveRegion : Option (CNF.Solution W H) :=
  (search dec (regionFormula G hg J k extra)).1.map fun a =>
    CNF.recover G J (a ∘ index _ (allLabels G hg J) extra)

theorem solveRegion_spec (ok : Spec dec) :
    (solveRegion dec G hg J k extra).isSome = true ↔ CNF.Restricted G J k := by
  obtain ⟨hw,hc,_⟩ := regionFormula_bounds G hg J k extra
  simp only [solveRegion, Option.isSome_map]
  exact (search_spec dec ok _ hw hc).1.trans (regionFormula_iff G hg J k extra)

theorem solveRegion_valid (ok : Spec dec) (s : CNF.Solution W H)
    (hs : solveRegion dec G hg J k extra = some s) : CNF.Valid G k s := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hw,hc,_⟩ := regionFormula_bounds G hg J k extra
  exact CNF.recover_valid G J k (allW G hg) (allH G hg) _
    (unnumber _ _ _ _ _ ((search_spec dec ok _ hw hc).2 a ha))

/-- Each call uses exactly 23N + extra variable names. The first 3N
are state indicators. No outside vertex or component gets a variable. -/
theorem solveRegion_bounds :
    let N := Fintype.card W + J.card
    let n := 23*N + extra
    let L := 104*N + (2*N)^2 + 2*n
    let calls := (search dec (regionFormula G hg J k extra)).2
    calls.length ≤ n + 1 ∧ ∀ F ∈ calls,
      Width3 F ∧ Covers F ∧ F.length ≤ L ∧ F.flatten.length ≤ 3*L := by
  obtain ⟨hw,hc,hl⟩ := regionFormula_bounds G hg J k extra
  obtain ⟨hn,hq⟩ := search_bounds dec _ hw hc
  have ne := labels_length G hg J
  dsimp only
  constructor
  · omega
  · intro Q hQ
    obtain ⟨w,c,h⟩ := hq Q hQ
    have h' := literal_bound Q w
    exact ⟨w,c,by omega,by omega⟩

end Region
end OCT.SatSearch
