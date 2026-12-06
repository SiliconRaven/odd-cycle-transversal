import OCT.TapeIsolation
import OCT.TapeSum

/-! Interpolation labels in signed, canonical binary. Only the indices
and the isolation weights use the unary representation. -/
namespace OCT.Stack

variable {X : Type} {src : X → Bits} {n L : X → ℕ}

private theorem prod_bound (f : ℕ → ℤ) (b k : ℕ) (hf : ∀ i < k, |f i| ≤ 2^b) :
    |∏ i ∈ Finset.range k, f i| ≤ 2^(b*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, abs_mul, Nat.mul_succ, pow_add]
    exact mul_le_mul (ih (fun i hi => hf i (by omega))) (hf k (by omega))
      (abs_nonneg _) (by positivity)

/-- Binary products have additive bit lengths. No bound on the
magnitudes of the factors is required beyond their uniform computability. -/
theorem Poly.intFinProd {f : (x : X) → Fin (n x) → ℤ}
    (count : Poly src (fun x => unary (n x)))
    (term : Poly (indexed src) (fun z : Index n => enc (f z.1 z.2))) :
    Poly src (fun x => enc (∏ i, f x i)) := by
  let g (x : X) (i : ℕ) := if h : i < n x then f x ⟨i,h⟩ else 1
  let F (x : X) (k : ℕ) := enc (∏ i ∈ Finset.range k, g x i)
  let ix (z : LoopIndex n) : Index n := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input (z : LoopIndex n) := pack (indexed src (ix z)) (F z.val.1 z.val.2)
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    apply (h.right.intMul (h.left.trans (term.reindex ix))).congr (fun _ => rfl)
    intro z
    simp only [F, Finset.prod_range_succ, ix, g, dite_eq_left z.property]
  obtain ⟨a, ha⟩ := count.size
  obtain ⟨b, hb⟩ := count.indexed_size term
  have bound (x : X) (k : ℕ) (hk : k < n x) :
      (F x k).length ≤ ((src x).length+2)^(b+a+2) := by
    let q := (src x).length+2
    have hq : 2 ≤ q := by unfold q; omega
    have h : Resources.Within q a k := by
      have hn := ha x
      simp only [unary, List.length_replicate] at hn
      unfold Resources.Within q
      omega
    have bnd : Resources.Within q b (q^b) := le_rfl
    have hs := prod_bound (g x) (q^b) k (by
      intro i hi
      simp only [g, dite_eq_left (hi.trans hk)]
      exact (enc_bound _).trans
        (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (hb ⟨x, ⟨i, hi.trans hk⟩⟩)))
    exact (enc_length hs).trans (((bnd.mul h).succ hq).succ hq)
  have h := count.ascend (F := F) (Poly.constant src (enc 1)) step bound
  simpa only [Finset.prod_fin_eq_prod_range] using h

private theorem lagrange_eq {n : ℕ} (z : ℤ) (j : Fin n) :
    Matching.lagrange z j = ∏ i : Fin n, if i.val == j.val then 1 else z - i.val := by
  rw [← Finset.prod_erase Finset.univ (a := j) (by simp)]
  apply Finset.prod_congr rfl
  intro i hi
  have ne := (Finset.mem_erase.mp hi).1
  simp [← Fin.ext_iff, ne]

theorem Poly.lagrange {z : X → ℤ} {j : (x : X) → Fin (n x)}
    (count : Poly src (fun x => unary (n x))) (hz : Poly src (fun x => enc (z x)))
    (hj : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => enc (Matching.lagrange (z x) (j x))) := by
  let f := fun x (i : Fin (n x)) => if i.val == (j x).val then 1 else z x - i.val
  have cell : Poly (indexed src) (fun u : Index n => enc (f u.1 u.2)) := by
    have idx := Poly.index (src := src) (n := n)
    exact (idx.beq hj.underIndex).intIte (Poly.constant _ (enc 1))
      (hz.underIndex.intSub idx.intNatCast)
  simpa only [lagrange_eq] using count.intFinProd (f := f) cell

/-- An individual entry depends on the allowed-entry predicate only
through the single bit for this row and column. -/
theorem Poly.label {r s : (x : X) → Fin (L x)} {adj : X → Prop} [DecidablePred adj]
    (hL : Poly src (fun x => unary (L x)))
    (hr : Poly src (fun x => unary (r x).val)) (hs : Poly src (fun x => unary (s x).val))
    (ha : Poly src (fun x => [decide (adj x)])) {d : ℕ}
    (lim : ∀ x, Isolation.bound (L x) ≤ ((src x).length+2)^d) :
    Poly src (fun x => enc (Matching.label (fun _ _ => adj x) (Isolation.weights (L x))
      (L x) (Isolation.bound (L x)) (r x) (s x))) := by
  let N := fun x => Isolation.count (L x)
  let z := fun x => Matching.point (L x) (N x) (Isolation.bound (L x))
  have hn : Poly src (fun x => unary (N x)) := hL.isolationCount lim
  have hw := hL.isolationBound lim
  have hz : Poly src (fun x => enc (z x)) :=
    (((hL.mul hL).add (((hn.mul hn).add hw).mul hL)).add hn).succ.intPowTwo
  let term := fun x (j : Fin (N x)) => Matching.lagrange (z x) j *
    (if adj x then 2 ^ Isolation.weights (L x) j (r x) (s x) else 0)
  have cell : Poly (indexed src) (fun u : Index N => enc (term u.1 u.2)) := by
    have idx := Poly.index (src := src) (n := N)
    have lim' (u : Index N) : Isolation.bound (L u.1) ≤ ((indexed src u).length+2)^d :=
      (lim u.1).trans (Nat.pow_le_pow_left (by simp only [indexed, pack_length]; omega) _)
    have weight := hL.underIndex.isolationWeight hr.underIndex hs.underIndex idx lim'
    have v := ha.underIndex.intIte weight.intPowTwo (Poly.constant _ (enc 0))
    have factor := hn.underIndex.lagrange hz.underIndex idx
    simpa only [term, decide_eq_true_eq] using factor.intMul v
  simpa only [Matching.label, Matching.weighted, Matching.interpolate, Int.cast_id] using
    hn.intFinSum (f := term) cell

end OCT.Stack
