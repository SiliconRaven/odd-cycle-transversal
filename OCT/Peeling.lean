import OCT.Regions
import OCT.Scan

/-! §7, alternative cover by one-element extensions. Only the listed sets
are scanned. Their cardinalities identify the levels even after deletions. -/
namespace OCT.Peeling

open Finset Regions

/-- Exact ceiling for positive b. -/
def threshold (m b : ℕ) := (100*m^2 + b - 1) / b

theorem threshold_bounds {m b : ℕ} (hb : 0 < b) :
    100*m^2 ≤ threshold m b * b ∧ threshold m b * b < 100*m^2+b := by
  unfold threshold
  have h := Nat.div_mul_le_self (100*m^2+b-1) b
  have g := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((100*m^2+b-1)/b))
  rw [Nat.succ_mul ((100*m^2+b-1)/b)] at g
  omega

theorem saturation {m b : ℕ} (hb : 0 < b) (hm : b ≤ m) :
    b.factorial * Dimension.d m b < (threshold m b)^b := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hq : (0 : ℝ) < m := by exact_mod_cast hb.trans_le hm
  have h : (100 : ℝ)*m^2 ≤ threshold m b * (b : ℝ) := by
    exact_mod_cast (threshold_bounds (m := m) hb).1
  have h' : (b : ℝ) * (9*m/b)^2 < threshold m b := by
    rw [show (b : ℝ) * (9*m/b)^2 = 81*m^2/b by field_simp; ring, div_lt_iff₀ hp]
    nlinarith
  have hf : (b.factorial : ℝ) ≤ (b : ℝ)^b := by exact_mod_cast Nat.factorial_le_pow b
  have hh : (b.factorial : ℝ) * Dimension.d m b < (threshold m b : ℝ)^b := calc
    _ ≤ (b : ℝ)^b * (9*m/b)^(2*b) :=
      mul_le_mul hf (Dimension.bound hb hm) (by positivity) (by positivity)
    _ = ((b : ℝ) * (9*m/b)^2)^b := by rw [pow_mul,mul_pow]
    _ < _ := pow_lt_pow_left₀ h' (by positivity) hb.ne'
  exact_mod_cast hh

variable {U : Type} [DecidableEq U] [Fintype U]

def level (F : Family U) (j : ℕ) := F.filter (fun J => J.card = j)
def lower (F : Family U) (b : ℕ) := F.filter (fun J => J.card < b)
def extensions (F : Family U) (J : Finset U) :=
  univ.filter (fun v => v ∉ J ∧ insert v J ∈ F)

def choices (F : Family U) (b D : ℕ) :=
  (lower F b).filter (fun J => (extensions F J).card ≤ D)

/-- Count edges from level j to j+1. The larger set and its new vertex
recover the smaller set uniquely, giving indegree at most j+1. -/
theorem edges (F : Family U) (j : ℕ) :
    ∑ J ∈ level F j, (extensions F J).card ≤ (j+1) * (level F (j+1)).card := by
  let A := (level F j).sigma (extensions F)
  let B := (level F (j+1)).sigma (fun J => J)
  let f : (Σ _ : Finset U, U) → (Σ _ : Finset U, U) := fun p => ⟨insert p.2 p.1,p.2⟩
  let g : (Σ _ : Finset U, U) → (Σ _ : Finset U, U) := fun p => ⟨p.1.erase p.2,p.2⟩
  have incl : Set.MapsTo f ↑A ↑B := by
    rintro ⟨J,u⟩ h
    obtain ⟨hJ,hv⟩ := mem_sigma.mp h
    obtain ⟨hn,hi⟩ := (mem_filter.mp hv).2
    have hj := (mem_filter.mp hJ).2
    change (⟨insert u J,u⟩ : Σ _ : Finset U, U) ∈ B
    simpa [B,level,card_insert_of_notMem hn,hj] using hi
  have inv : ∀ p ∈ A, g (f p) = p := by
    rintro ⟨J,u⟩ h
    have hn := (mem_filter.mp (mem_sigma.mp h).2).2.1
    simp [g,f,erase_insert hn]
  have h := card_le_card_of_injOn f incl (fun p hp q hq eq =>
    (inv p hp).symm.trans ((congrArg g eq).trans (inv q hq)))
  have he (J) (hJ : J ∈ level F (j+1)) : J.card = j+1 := (mem_filter.mp hJ).2
  simp only [A,B,card_sigma,sum_congr rfl he,sum_const,smul_eq_mul] at h
  exact h.trans_eq (Nat.mul_comm _ _)

/-- Iterating the edge count gives the chain bound, without constructing
the chains or enumerating any permutations. -/
theorem growth (F : Family U) (b D : ℕ) (start : ∅ ∈ F)
    (large : ∀ J ∈ lower F b, D ≤ (extensions F J).card) :
    D^b ≤ b.factorial * (level F b).card := by
  have h : ∀ j ≤ b, D^j ≤ j.factorial * (level F j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      have hp : 0 < (level F 0).card := card_pos.mpr ⟨∅,by simp [level,start]⟩
      simpa using hp
    | succ j ih =>
      intro hl
      have hi := ih (by omega)
      have step : (level F j).card * D ≤ (j+1) * (level F (j+1)).card := calc
        _ = ∑ _ ∈ level F j, D := by simp
        _ ≤ ∑ J ∈ level F j, (extensions F J).card := by
          apply sum_le_sum
          intro J hJ
          obtain ⟨hJ,e⟩ := mem_filter.mp hJ
          exact large J (mem_filter.mpr ⟨hJ,by omega⟩)
        _ ≤ _ := edges F j
      calc
        _ = D^j * D := pow_succ _ _
        _ ≤ j.factorial * (level F j).card * D := Nat.mul_le_mul_right _ hi
        _ ≤ (j+1).factorial * (level F (j+1)).card := by
          rw [Nat.factorial_succ,mul_comm (j+1) j.factorial,mul_assoc,mul_assoc]
          exact Nat.mul_le_mul_left _ step
  exact h b le_rfl

theorem choices_nonempty (F : Family U) (b D : ℕ) (start : ∅ ∈ F)
    (small : b.factorial * (level F b).card < D^b) : (choices F b D).Nonempty := by
  by_contra bad
  have h := growth F b D start (fun J hJ => by
    by_contra! hn
    exact bad ⟨J, mem_filter.mpr ⟨hJ,hn.le⟩⟩)
  omega

def discard (F : Family U) (J : Finset U) := F.filter (fun Y => ¬ J ⊆ Y)

omit [Fintype U] in
theorem discard_lt (F : Family U) {J : Finset U} {b : ℕ} (hj : J ∈ lower F b) :
    (lower (discard F J) b).card < (lower F b).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro Y h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  · intro eq
    rw [← eq] at hj
    exact (mem_filter.mp (mem_filter.mp hj).1).2 Subset.rfl

variable [LinearOrder U]

def pick (F : Family U) (b D : ℕ) :=
  if ∅ ∈ F then (Scan.columnList (choices F b D)).head? else none

theorem picked {F : Family U} {b D : ℕ} {J : Finset U} (h : pick F b D = some J) :
    J ∈ lower F b ∧ (extensions F J).card ≤ D := by
  unfold pick at h
  split at h
  · exact mem_filter.mp ((Scan.mem_columnList _ _).mp (List.mem_of_head? h))
  · contradiction

/-- A bounded loop. Each step saves the chosen set and the output region.
The initial fuel is precisely the number of sets at levels below b. -/
def run (b D : ℕ) : ℕ → Family U → List (Finset U × Finset U)
  | 0, _ => []
  | n+1, F =>
    match pick F b D with
    | none => []
    | some J => (J, J ∪ extensions F J) :: run b D n (discard F J)

theorem run_bounds (b D n : ℕ) (F : Family U) :
    (run b D n F).length ≤ n ∧ ∀ p ∈ run b D n F, p.2.card < b+D := by
  induction n generalizing F with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    cases e : pick F b D with
    | none => simp
    | some J =>
      obtain ⟨hJ,he⟩ := picked e
      have hj := (mem_filter.mp hJ).2
      have hcard := card_union_le J (extensions F J)
      have hh := ih (discard F J)
      refine ⟨Nat.succ_le_succ hh.1, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · change (J ∪ extensions F J).card < b+D
        omega
      · exact hh.2 p hp

/-- Before the first selected subset of X, the algorithm cannot discard
any listed subset of X. This argument includes X empty or smaller than b. -/
theorem first_subset (b D n : ℕ) (F : Family U) (X : Finset U)
    (fuel : (lower F b).card ≤ n) (small : b.factorial * (level F b).card < D^b)
    (listed : ∀ Y ⊆ X, Y.card ≤ b → Y ∈ F) :
    ∃ before after J R, run b D n F = before ++ (J,R)::after ∧
      (∀ p ∈ before, ¬ p.1 ⊆ X) ∧ J ⊆ X ∧ X ⊆ R ∧ (J = ∅ → after = []) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨J,hj⟩ := choices_nonempty F b D (listed ∅ (empty_subset _) (by simp)) small
    have h := card_pos.mpr ⟨J,(mem_filter.mp hj).1⟩
    omega
  | succ n ih =>
    have start := listed ∅ (empty_subset _) (by simp)
    have hp : ∃ J, pick F b D = some J := by
      obtain ⟨J,hj⟩ := choices_nonempty F b D start small
      have hm := (Scan.mem_columnList (choices F b D) J).mpr hj
      unfold pick
      rw [ite_eq_left start]
      cases he : Scan.columnList (choices F b D) with
      | nil => simp [he] at hm
      | cons y ys => exact ⟨y,rfl⟩
    obtain ⟨J,hp⟩ := hp
    have hj := (picked hp).1
    let R := J ∪ extensions F J
    have eq : run b D (n+1) F = (J,R)::run b D n (discard F J) := by rw [run,hp]
    by_cases hit : J ⊆ X
    · refine ⟨[], _, J, R, eq, by simp, hit, ?_, ?_⟩
      · intro v hv
        by_cases mem : v ∈ J
        · exact mem_union_left _ mem
        apply mem_union_right
        have size := (mem_filter.mp hj).2
        have count := card_insert_le v J
        exact mem_filter.mpr ⟨mem_univ _,mem,listed _ (insert_subset hv hit) (by omega)⟩
      · intro e
        subst J
        cases n <;> simp [run,pick,discard]
    · have remain : ∀ Y ⊆ X, Y.card ≤ b → Y ∈ discard F J := by
        intro Y hy cnt
        exact mem_filter.mpr ⟨listed Y hy cnt,fun h => hit (h.trans hy)⟩
      have cnt : (level (discard F J) b).card ≤ (level F b).card := by
        apply card_le_card
        intro Y h
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      have sz := discard_lt F hj
      obtain ⟨before,after,V,C,e,miss,hV,hC,last⟩ :=
        ih (discard F J) (by omega) ((Nat.mul_le_mul_left _ cnt).trans_lt small) remain
      refine ⟨(J,R)::before,after,V,C,by rw [eq,e,List.cons_append],?_,hV,hC,last⟩
      intro p hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hit
      · exact miss p hm

/-- If the loop starts it ends by selecting the empty set, hence discards
all remaining sets. In particular the fuel bound never truncates the run. -/
theorem ends_empty (b D n : ℕ) (F : Family U) (fuel : (lower F b).card ≤ n)
    (small : b.factorial * (level F b).card < D^b) (start : ∅ ∈ F) :
    ∃ before R, run b D n F = before ++ [(∅,R)] := by
  obtain ⟨before,after,J,R,e,_,sub,_,last⟩ :=
    first_subset b D n F ∅ fuel small (fun Y h _ => (subset_empty.mp h).symm ▸ start)
  have eq := subset_empty.mp sub
  rw [last eq,eq] at e
  exact ⟨before,R,e⟩

/-- Consolidate the layers. The cardinality filter makes the guarantee
independent of whether a layer also contains spurious sizes. -/
def collect (b : ℕ) (L : ℕ → Family U) :=
  (range (b+1)).biUnion (fun j => level (L j) j)

omit [Fintype U] [LinearOrder U] in
@[simp] theorem mem_collect (b : ℕ) (L : ℕ → Family U) (Y : Finset U) :
    Y ∈ collect b L ↔ Y.card ≤ b ∧ Y ∈ L Y.card := by
  simp [collect,level]

omit [Fintype U] [LinearOrder U] in
theorem collect_small {b m : ℕ} (L : ℕ → Family U) (hb : 0 < b) (hm : b ≤ m)
    (cnt : (L b).card ≤ Dimension.d m b) :
    b.factorial * (level (collect b L) b).card < (threshold m b)^b := by
  have sub : level (collect b L) b ⊆ L b := by
    intro Y h
    obtain ⟨h,e⟩ := mem_filter.mp h
    simpa only [e] using ((mem_collect b L Y).mp h).2
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans cnt)).trans_lt (saturation hb hm)

def trace (m b : ℕ) (L : ℕ → Family U) :=
  let F := collect b L
  run b (threshold m b) (lower F b).card F

def build (m b : ℕ) (L : ℕ → Family U) : Family U :=
  ((trace m b L).map Prod.snd).toFinset

theorem trace_count (m b : ℕ) (L : ℕ → Family U)
    (cnt : ∀ j < b, (L j).card ≤ Dimension.d m j) :
    (trace m b L).length ≤ ∑ j ∈ range b, Dimension.d m j := by
  have sub : lower (collect b L) b ⊆ (range b).biUnion L := by
    intro Y h
    obtain ⟨h,sz⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨Y.card,mem_range.mpr sz,((mem_collect b L Y).mp h).2⟩
  exact (run_bounds _ _ _ _).1.trans ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (fun j hj => cnt j (mem_range.mp hj)))))

/-- Simultaneous coverage for every X satisfying the listing property.
Only the level counts are needed to bound the algorithm. -/
theorem build_spec (m b : ℕ) (L : ℕ → Family U) (hb : 0 < b) (hm : b ≤ m)
    (cnt : ∀ j ≤ b, (L j).card ≤ Dimension.d m j) :
    let C := build m b L
    (∀ X, (∀ j ≤ b, ∀ Y ⊆ X, Y.card = j → Y ∈ L j) → ∃ J ∈ C, X ⊆ J) ∧
      (∀ J ∈ C, J.card * b ≤ 101*m^2) ∧
      C.card ≤ ∑ j ∈ range b, Dimension.d m j := by
  let F := collect b L
  have small := collect_small L hb hm (cnt b le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    have all : ∀ Y ⊆ X, Y.card ≤ b → Y ∈ F := fun Y hY hc =>
      (mem_collect b L Y).mpr ⟨hc,hX _ hc Y hY rfl⟩
    obtain ⟨before,after,J,R,eq,_,_,cover,_⟩ :=
      first_subset b (threshold m b) _ F X le_rfl small all
    have mem : (J,R) ∈ trace m b L := by change (J,R) ∈ run _ _ _ F; rw [eq]; simp
    exact ⟨R,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩),cover⟩
  · intro J hJ
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hJ)
    have h := (run_bounds b (threshold m b) _ F).2 p hp
    have mul := Nat.mul_le_mul_right b (show p.2.card + 1 ≤ b + threshold m b by omega)
    rw [add_mul,one_mul,add_mul,← pow_two] at mul
    have up := (threshold_bounds (m := m) hb).2
    have sq := Nat.pow_le_pow_left hm 2
    omega
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact trace_count m b L (fun j h => cnt j h.le)

end OCT.Peeling
