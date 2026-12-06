import OCT.TapeLists
import OCT.TapeSum
import OCT.Minors
import OCT.Dense

/-! Integer polynomials are stored as canonical lists of signed binary
coefficients in ascending order, retaining one slot even for zero. -/
namespace OCT.Stack

noncomputable section

def polyCode (p : Polynomial ℤ) : Bits :=
  words (List.ofFn fun i : Fin (p.natDegree+1) => enc (p.coeff i))

theorem polyCode_le {p : Polynomial ℤ} {d b : ℕ} (hp : Minors.Small p d b) :
    (polyCode p).length ≤ (d+1)*(2*b+5) := by
  unfold polyCode
  refine (words_length_le _ (b+2) ?_).trans (Nat.mul_le_mul ?_ (by omega))
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact enc_length (hp.2 i)
  · simpa using hp.1

private theorem mem_le_words {a : Bits} {l : List Bits} (h : a ∈ l) :
    a.length ≤ (words l).length := by
  have h' := words_sublist_le (List.singleton_sublist.mpr h)
  simp only [words, pack_length, List.length_nil] at h'
  omega

theorem polyCode_small (p : Polynomial ℤ) :
    Minors.Small p (polyCode p).length (polyCode p).length := by
  let l := List.ofFn fun i : Fin (p.natDegree+1) => enc (p.coeff i)
  have h := length_le_words l
  change l.length ≤ (polyCode p).length at h
  simp only [l, List.length_ofFn] at h
  refine ⟨by omega, fun k => ?_⟩
  by_cases hk : k < p.natDegree+1
  · have hm : enc (p.coeff k) ∈ l := List.mem_ofFn.mpr ⟨⟨k,hk⟩, rfl⟩
    exact (enc_bound _).trans (pow_le_pow_right₀ (by decide) (mem_le_words hm))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

variable {X : Type} {src : X → Bits} {n k : X → ℕ} {p q : X → Polynomial ℤ}

theorem Poly.natDegree (hp : Poly src (fun x => polyCode (p x))) :
    Poly src (fun x => unary (p x).natDegree) := by
  simpa using hp.lenWords.pred

theorem Poly.coeff (hp : Poly src (fun x => polyCode (p x)))
    (hk : Poly src (fun x => unary (k x))) : Poly src (fun x => enc ((p x).coeff (k x))) := by
  have h := (hk.le hp.natDegree).ite (hp.getWord hk) (Poly.constant src (enc 0))
  refine h.congr (fun _ => rfl) (fun x => ?_)
  by_cases e : k x ≤ (p x).natDegree
  · simp [e, List.getD_eq_getElem?_getD, -List.ofFn_succ]
  · simp [e, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge e)]

theorem Poly.polZero (hp : Poly src (fun x => polyCode (p x))) :
    Poly src (fun x => [decide (p x = 0)]) := by
  simpa [Polynomial.coeff_natDegree] using (hp.coeff hp.natDegree).intZero

/-- Last nonzero coefficient in the prefix, defaulting to zero. -/
private def latest (p : Polynomial ℤ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if p.coeff i = 0 then latest p i else i

private theorem latest_le (p : Polynomial ℤ) (i : ℕ) : latest p i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [latest]; split <;> omega

private theorem latest_degree (p : Polynomial ℤ) (i : ℕ) (h : p.natDegree < i) :
    latest p i = p.natDegree := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : p.natDegree = i
    · subst i
      by_cases g : p = 0
      · simp [latest, g]
      · simp [latest, g]
    · have hi : p.natDegree < i := by omega
      simp [latest, Polynomial.coeff_eq_zero_of_natDegree_lt hi, ih hi]

/-- Canonicalize coefficients available under a computable degree bound. -/
theorem Poly.polBuild (count : Poly src (fun x => unary (n x)))
    (cell : Poly (indexed src) (fun z : Index n => enc ((p z.1).coeff z.2)))
    (hn : ∀ x, (p x).natDegree < n x) : Poly src (fun x => polyCode (p x)) := by
  let F (x : X) (i : ℕ) := unary (latest (p x) i)
  let ix (z : LoopIndex n) : Index n := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input (z : LoopIndex n) := pack (indexed src (ix z)) (F z.val.1 z.val.2)
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    have test := (h.left.trans (cell.reindex ix)).intZero
    refine (test.ite h.right h.left.right).congr (fun _ => rfl) ?_
    intro z
    by_cases e : (p z.val.1).coeff z.val.2 = 0 <;> simp [ix, F, latest, e]
  obtain ⟨d,hd⟩ := count.size
  have size (x : X) (i : ℕ) (hi : i < n x) : (F x i).length ≤ ((src x).length+2)^d := by
    have g := latest_le (p x) i
    have := hd x
    simp only [F, unary, List.length_replicate] at this ⊢
    omega
  have count' : Poly src (fun x => unary ((p x).natDegree+1)) := by
    have h := count.ascend (F := F) (Poly.constant src []) step size
    simpa only [F, latest_degree _ _ (hn _)] using h.succ
  let smaller (z : Index (fun x => (p x).natDegree+1)) : Index n :=
    ⟨z.1, ⟨z.2, z.2.isLt.trans_le (hn z.1)⟩⟩
  exact count'.ofFnWords (f := fun x i => enc ((p x).coeff i)) (cell.reindex smaller)

theorem Poly.natTrailingDegree (hp : Poly src (fun x => polyCode (p x))) :
    Poly src (fun x => unary (p x).natTrailingDegree) := by
  let k := fun x => (p x).natDegree + 1
  let A := fun x => Dense.store (p x).natDegree (p x).coeff
  have rep (x) : Dense.Rep (A x) (p x) := Dense.Rep.store (fun _ _ => rfl) le_rfl
  let F (x : X) (i : ℕ) := unary (Dense.first (A x) i)
  let input (z : LoopIndex k) := pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2)
  have count : Poly src (fun x => unary (k x)) := hp.natDegree.succ
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    have i := h.left.right
    have pol := h.left.left.trans (hp.reindex (fun z : LoopIndex k => z.val.1))
    have test := (pol.coeff i).intZero
    refine ((h.right.succ.le i).ite h.right (test.ite i.succ i)).congr (fun _ => rfl) ?_
    intro z
    simp only [F, Dense.first, (rep _).coeff, Nat.succ_le_iff, decide_eq_true_eq]
    split <;> (try split) <;> simp_all
  obtain ⟨d,hd⟩ := count.size
  have size (x : X) (i : ℕ) (hi : i < k x) : (F x i).length ≤ ((src x).length+2)^d := by
    have g : Dense.first (A x) i ≤ i := by
      cases i with
      | zero => rfl
      | succ i => rw [Dense.first]; dsimp only; split <;> (try split) <;> omega
    have := hd x
    simp only [F, unary, List.length_replicate] at this ⊢
    omega
  have h := count.ascend (F := F) (Poly.constant src []) step size
  refine (hp.polZero.ite (Poly.constant src []) h).congr (fun _ => rfl) ?_
  intro x
  by_cases e : p x = 0
  · simp [e, unary]
  · simp [e, F, k, (rep x).first_eq le_rfl e]

theorem Poly.monomial {a : X → ℤ} (hk : Poly src (fun x => unary (k x)))
    (ha : Poly src (fun x => enc (a x))) :
    Poly src (fun x => polyCode (Polynomial.monomial (k x) (a x))) := by
  apply hk.succ.polBuild
  · have i := Poly.index (src := src) (n := fun x => k x+1)
    have h := (hk.underIndex.beq i).intIte ha.underIndex (Poly.constant _ (enc 0))
    simpa [Polynomial.coeff_monomial, Finsupp.single_apply] using h
  · exact fun x => Nat.lt_succ_of_le (Polynomial.natDegree_monomial_le _)

theorem Poly.polC {a : X → ℤ} (ha : Poly src (fun x => enc (a x))) :
    Poly src (fun x => polyCode (Polynomial.C (a x))) := by
  simpa using (Poly.constant src (unary 0)).monomial ha

theorem Poly.polNeg (hp : Poly src (fun x => polyCode (p x))) :
    Poly src (fun x => polyCode (-p x)) := by
  apply hp.natDegree.succ.polBuild
  · have i := Poly.index (src := src) (n := fun x => (p x).natDegree+1)
    simpa using (hp.underIndex.coeff i).intNeg
  · simp

theorem Poly.polAdd (hp : Poly src (fun x => polyCode (p x)))
    (hq : Poly src (fun x => polyCode (q x))) :
    Poly src (fun x => polyCode (p x + q x)) := by
  apply (hp.natDegree.add hq.natDegree).succ.polBuild
  · have i := Poly.index (src := src) (n := fun x => (p x).natDegree+(q x).natDegree+1)
    simpa using (hp.underIndex.coeff i).intAdd (hq.underIndex.coeff i)
  · intro x
    have := Polynomial.natDegree_add_le (p x) (q x)
    omega

theorem Poly.polSub (hp : Poly src (fun x => polyCode (p x)))
    (hq : Poly src (fun x => polyCode (q x))) :
    Poly src (fun x => polyCode (p x - q x)) := by
  simpa only [sub_eq_add_neg] using hp.polAdd hq.polNeg

theorem Poly.polMul (hp : Poly src (fun x => polyCode (p x)))
    (hq : Poly src (fun x => polyCode (q x))) :
    Poly src (fun x => polyCode (p x * q x)) := by
  let m := fun x => (p x).natDegree + (q x).natDegree+1
  apply (hp.natDegree.add hq.natDegree).succ.polBuild
  · have i := Poly.index (src := src) (n := m)
    have j := Poly.index (src := indexed src) (n := fun z : Index m => z.2.val+1)
    have term := (hp.underIndex.underIndex.coeff j).intMul
      (hq.underIndex.underIndex.coeff (i.underIndex.sub j))
    have h := i.succ.intSum (f := fun z t => (p z.1).coeff t * (q z.1).coeff (z.2.val-t)) term
    simpa only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using h
  · intro x
    exact Nat.lt_succ_of_le Polynomial.natDegree_mul_le

/-- The serialized summands themselves bound the output degree. -/
theorem Poly.polSum {f : (x : X) → Fin (n x) → Polynomial ℤ}
    (count : Poly src (fun x => unary (n x)))
    (term : Poly (indexed src) (fun z : Index n => polyCode (f z.1 z.2))) :
    Poly src (fun x => polyCode (∑ i, f x i)) := by
  let l := fun x => List.ofFn (fun i => polyCode (f x i))
  let m := fun x => (words (l x)).length + 1
  have lim : Poly src (fun x => unary (m x)) :=
    (count.ofFnWords (f := fun x i => polyCode (f x i)) term).length.succ
  apply lim.polBuild
  · let j := fun z : Index m => n z.1
    let swap (z : Index j) : Index n := ⟨z.1.1,z.2⟩
    have h := Poly.refl (indexed (indexed src) : Index j → Bits)
    have pol := (h.left.left.pair h.right).trans (term.reindex swap)
    have coeff := pol.coeff h.left.right
    have s := count.underIndex.intFinSum (f := fun z i => (f z.1 i).coeff z.2) coeff
    simpa using s
  · intro x
    apply Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_)
    intro i _
    exact (polyCode_small _).1.trans (mem_le_words (List.mem_ofFn.mpr ⟨i, rfl⟩))

end

end OCT.Stack
