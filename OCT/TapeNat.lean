import OCT.TapeLoop
import OCT.TapeWords
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log

/-! Unary computations by bounded iteration. For the two quantities
that can be exponentially large, only their truncated values are stored. -/
namespace OCT.Stack

variable {X : Type} {src : X → Bits} {a b c : X → ℕ}

theorem Poly.umin (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x))) :
    Poly src (fun x => unary (min (a x) (b x))) := by
  apply (ha.sub (ha.sub hb)).congr (fun _ => rfl)
  intro x
  congr 1
  omega

/-- A computable unary upper bound on the accumulator supplies the size
bound for a counted loop. The step gets the original input and the index. -/
theorem Poly.ascend_unary {F : X → ℕ → ℕ}
    (hn : Poly src (fun x => unary (a x)))
    (init : Poly src (fun x => unary (F x 0)))
    (step : ∀ {Y : Type} {u : Y → Bits} (f : Y → X) (j : Y → ℕ),
      Poly u (fun y => src (f y)) → Poly u (fun y => unary (j y)) →
      Poly u (fun y => unary (F (f y) (j y))) → Poly u (fun y => unary (F (f y) (j y+1))))
    (cap : Poly src (fun x => unary (c x))) (size : ∀ x j, j < a x → F x j ≤ c x) :
    Poly src (fun x => unary (F x (a x))) := by
  obtain ⟨d, hd⟩ := cap.size
  refine Poly.ascend (F := fun x j => unary (F x j)) hn init ?_ (d := d) ?_
  · let f := fun z : LoopIndex a => z.val.1
    let j := fun z : LoopIndex a => z.val.2
    have h := Poly.refl (fun z => pack (pack (src (f z)) (unary (j z))) (unary (F (f z) (j z))))
    exact step f j h.left.left h.left.right h.right
  · intro x j hj
    have h := hd x
    have := size x j hj
    simp only [unary, List.length_replicate] at h ⊢
    omega

/-- Count the indices strictly below a bounded value using its comparison test. -/
theorem Poly.of_lt_test (cap : Poly src (fun x => unary (c x))) (hcap : ∀ x, a x ≤ c x)
    (test : ∀ {Y : Type} {u : Y → Bits} (f : Y → X) (j : Y → ℕ),
      Poly u (fun y => src (f y)) → Poly u (fun y => unary (j y)) →
      Poly u (fun y => [decide (j y < a (f y))])) :
    Poly src (fun x => unary (a x)) := by
  have run : Poly src (fun x => unary (min (c x) (a x))) := by
    refine cap.ascend_unary (F := fun x j => min j (a x)) ?_ ?_ cap
      (fun _ _ hj => (min_le_left _ _).trans hj.le)
    · simpa using Poly.constant src (unary 0)
    · intro Y u f j hx hj hv
      apply ((test f j hx hj).ite hj.succ hv).congr (fun _ => rfl)
      intro y
      by_cases h : j y < a (f y)
      · simp [h]
      · simp [h, min_eq_right (by omega : a (f y) ≤ j y),
          min_eq_right (by omega : a (f y) ≤ j y+1)]
  exact run.congr (fun _ => rfl) (fun x => congrArg unary (min_eq_right (hcap x)))

private theorem div_test (a b j : ℕ) :
    (decide (1 ≤ b) && decide ((j+1)*b ≤ a)) = decide (j < a/b) := by
  by_cases h : b = 0
  · simp [h]
  · have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr h
    simp only [hb, decide_true, Bool.true_and, ← Nat.le_div_iff_mul_le hb, Nat.succ_le_iff]

theorem Poly.div (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x))) :
    Poly src (fun x => unary (a x / b x)) := by
  refine ha.of_lt_test (fun _ => Nat.div_le_self _ _) ?_
  intro Y u f j hx hj
  have hA := hx.trans (ha.reindex f)
  have hB := hx.trans (hb.reindex f)
  have test := ((Poly.constant u (unary 1)).le hB).and ((hj.succ.mul hB).le hA)
  simpa only [div_test] using test

private theorem pow_step (c j : ℕ) :
    min c (min c (2^j) + min c (2^j)) = min c (2^(j+1)) := by
  rw [pow_succ]
  omega

theorem Poly.powCap2 (cap : Poly src (fun x => unary (c x)))
    (exp : Poly src (fun x => unary (a x))) :
    Poly src (fun x => unary (min (c x) (2^(a x)))) := by
  refine exp.ascend_unary (F := fun x j => min (c x) (2^j)) ?_ ?_ cap (fun _ _ _ => min_le_left _ _)
  · exact cap.umin (Poly.constant src (unary 1))
  · intro Y u f j hx _ hv
    simpa only [pow_step] using (hx.trans (cap.reindex f)).umin (hv.add hv)

theorem Poly.clog2 (ha : Poly src (fun x => unary (a x))) :
    Poly src (fun x => unary (Nat.clog 2 (a x))) := by
  refine ha.of_lt_test (fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) ?_
  intro Y u f j hx hj
  have hA := hx.trans (ha.reindex f)
  apply (hA.le (hA.powCap2 hj)).not.congr (fun _ => rfl)
  intro y
  simp [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2), ← decide_not]

theorem Poly.log2 (ha : Poly src (fun x => unary (a x))) :
    Poly src (fun x => unary (Nat.log 2 (a x))) := by
  refine ha.of_lt_test (fun _ => Nat.log_le_self _ _) ?_
  intro Y u f j hx hj
  have hA := hx.trans (ha.reindex f)
  apply ((hA.succ.powCap2 hj.succ).le hA).congr (fun _ => rfl)
  intro y
  by_cases h : a (f y) = 0
  · simp [h]
  · have hit : j y < Nat.log 2 (a (f y)) ↔ 2^(j y+1) ≤ a (f y) :=
      Nat.le_log_iff_pow_le (by decide : 1 < 2) h
    simp [hit]

private theorem choose_step (c d j : ℕ) :
    min c ((d+j+1) * min c ((d+j).choose j) / (j+1)) =
      min c ((d+(j+1)).choose (j+1)) := by
  rw [← Nat.add_assoc]
  by_cases h : (d+j).choose j ≤ c
  · rw [min_eq_right h, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]
  · rw [min_eq_left (by omega : c ≤ (d+j).choose j)]
    have h₁ : c ≤ (d+j+1)*c / (j+1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_comm c]
      exact Nat.mul_le_mul_right c (by omega)
    have h₂ : c ≤ (d+j+1).choose (j+1) := by
      rw [Nat.choose_succ_succ']
      omega
    rw [min_eq_left h₁, min_eq_left h₂]

/-- Along the diagonal (d+j, j) the binomial coefficient never decreases.
Even if the previous value reached the cap, the next multiply/divide
update stays at or above the cap. -/
theorem Poly.chooseCap (cap : Poly src (fun x => unary (c x)))
    (offset : Poly src (fun x => unary (a x))) (count : Poly src (fun x => unary (b x))) :
    Poly src (fun x => unary (min (c x) ((a x+b x).choose (b x)))) := by
  refine count.ascend_unary (F := fun x j => min (c x) ((a x+j).choose j))
    ?_ ?_ cap (fun _ _ _ => min_le_left _ _)
  · simpa using cap.umin (Poly.constant src (unary 1))
  · intro Y u f j hx hj hv
    have hA := hx.trans (offset.reindex f)
    have hC := hx.trans (cap.reindex f)
    simpa only [choose_step] using hC.umin (((hA.add hj).succ.mul hv).div hj.succ)

end OCT.Stack
