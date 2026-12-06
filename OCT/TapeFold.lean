import OCT.TapeSum
import OCT.FoldMatrix

/-! Polynomial bit cost for the geometric sampling matrix. -/
namespace OCT.Stack

private theorem prod_bound (f : ℕ → ℤ) (b n : ℕ) (hf : ∀ i < n, |f i| ≤ 2^b) :
    |∏ i ∈ Finset.range n, f i| ≤ 2^(b*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, abs_mul, Nat.mul_succ, pow_add]
    exact mul_le_mul (ih (fun i hi => hf i (by omega))) (hf n (by omega))
      (abs_nonneg _) (by positivity)

variable {X : Type} {src : X → Bits} {n : X → ℕ}

/-- Partial products need at most the sum of the bit bounds of their factors. -/
theorem Poly.intProd {f : X → ℕ → ℤ} (count : Poly src (fun x => unary (n x)))
    (term : Poly (indexed src) (fun z : Index n => enc (f z.1 z.2))) :
    Poly src (fun x => enc (∏ i ∈ Finset.range (n x), f x i)) := by
  let F (x : X) (k : ℕ) := enc (∏ i ∈ Finset.range k, f x i)
  let ix (z : LoopIndex n) : Index n := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input (z : LoopIndex n) := pack (indexed src (ix z)) (F z.val.1 z.val.2)
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    simpa only [F, ix, Finset.prod_range_succ] using h.right.intMul (h.left.trans (term.reindex ix))
  obtain ⟨a, ha⟩ := count.size
  obtain ⟨b, hb⟩ := count.indexed_size term
  have bound (x : X) (k : ℕ) (hk : k < n x) :
      (F x k).length ≤ ((src x).length+2)^(b+a) := by
    let q := (src x).length+2
    have h : k+2 ≤ q^a := by
      have hn := ha x
      simp only [unary, List.length_replicate] at hn
      unfold q
      omega
    have hs := prod_bound (f x) (q^b) k fun i hi => (enc_bound _).trans
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (hb ⟨x, ⟨i, hi.trans hk⟩⟩))
    refine (enc_length hs).trans ?_
    change q^b*k+2 ≤ q^(b+a)
    rw [pow_add]
    have hm := Nat.mul_le_mul_left (q^b) h
    rw [Nat.mul_add] at hm
    have : 0 < q^b := Nat.pow_pos (by unfold q; omega)
    omega
  exact count.ascend (F := F) (Poly.constant src (enc 1)) step bound

theorem Poly.foldHeight {t : X → ℕ}
    (hn : Poly src (fun x => unary (n x))) (ht : Poly src (fun x => unary (t x))) :
    Poly src (fun x => unary (Fold.height (n x) (t x))) :=
  ht.add ((Poly.constant src (unary 2)).mul hn)

theorem Poly.foldEntry {t u h v a : X → ℕ}
    (hn : Poly src (fun x => unary (n x))) (ht : Poly src (fun x => unary (t x)))
    (hu : Poly src (fun x => unary (u x))) (hh : Poly src (fun x => unary (h x)))
    (hv : Poly src (fun x => unary (v x))) (ha : Poly src (fun x => unary (a x))) :
    Poly src (fun x => enc (Fold.entry (n x) (t x) (u x) (h x) (v x) (a x))) := by
  let w := fun x => Fold.width (n x) (t x)
  have hw : Poly src (fun x => unary (w x)) := (hn.mul (ht.add hn)).succ
  have j := ((hn.mul hw).add (hu.mul (hn.foldHeight ht))).add hh
  have i := Poly.index (n := w) (src := src)
  have factor := j.intPowTwo.underIndex.intSub (((hv.mul hw).underIndex.add i).intPowTwo)
  exact (j.mul ha).intPowTwo.intMul (hw.intProd factor)

end OCT.Stack
