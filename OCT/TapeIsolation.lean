import OCT.TapeNat
import OCT.TapeLists
import OCT.Isolation

/-! Deterministic generation of the isolation grid on bit stacks.
The bound on its size is supplied by the fuel guard. -/
namespace OCT.Stack

variable {X : Type} {src : X → Bits} {a b c L : X → ℕ}

theorem Poly.umod (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x))) :
    Poly src (fun x => unary (a x % b x)) := by
  simpa only [Nat.mod_eq_sub_mul_div] using ha.sub (hb.mul (ha.div hb))

theorem Poly.modPow (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x)))
    (hc : Poly src (fun x => unary (c x))) (pos : ∀ x, 0 < c x) :
    Poly src (fun x => unary (a x ^ b x % c x)) := by
  refine hb.ascend_unary (F := fun x j => a x ^ j % c x)
    ((Poly.constant src (unary 1)).umod hc) ?_ hc (fun x _ _ => (Nat.mod_lt _ (pos x)).le)
  intro Y u f j hx _ hv
  simpa [pow_succ] using (hv.mul (hx.trans (ha.reindex f))).umod (hx.trans (hc.reindex f))

theorem Poly.upow (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x)))
    {d : ℕ} (lim : ∀ x, a x ^ b x ≤ ((src x).length+2)^d) :
    Poly src (fun x => unary (a x ^ b x)) := by
  let F := fun x j => unary (a x ^ j)
  refine Poly.ascend (F := F) hb (Poly.constant src (unary 1)) ?_ (d := d) ?_
  · have h := Poly.refl (fun z : LoopIndex b =>
      pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2))
    simpa only [F, pow_succ] using h.right.mul (h.left.left.trans (ha.reindex (fun z : LoopIndex b => z.val.1)))
  · intro x j hj
    simp only [F, unary, List.length_replicate]
    by_cases h : 0 < a x
    · exact (Nat.pow_le_pow_right h hj.le).trans (lim x)
    · exact (Nat.pow_le_pow_left (by omega : a x ≤ 1) j).trans (by rw [one_pow]; exact Nat.pow_pos (by omega))

theorem Poly.natPrime (ha : Poly src (fun x => unary (a x))) :
    Poly src (fun x => [decide (a x).Prime]) := by
  let test := fun x j => decide (j ≤ 1) || !decide (a x % j ≤ 0)
  let inp := fun z : LoopIndex a => pack (src z.val.1) (unary z.val.2)
  have h := Poly.refl inp
  have arg := h.left.trans (ha.reindex (fun z : LoopIndex a => z.val.1))
  have chk := (h.right.le (Poly.constant inp (unary 1))).or
    ((arg.umod h.right).le (Poly.constant inp (unary 0))).not
  have all := ha.allIndex (test := test) chk
  apply (((Poly.constant src (unary 2)).le ha).and all).congr (fun _ => rfl)
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, test,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.le_zero,
    ← Nat.dvd_iff_mod_eq_zero, Nat.prime_def_lt']
  constructor
  · exact fun h => ⟨h.1, fun j hlo hhi => (h.2 j hhi).resolve_left (by omega)⟩
  · rintro ⟨h, good⟩
    refine ⟨h, fun j hj => ?_⟩
    by_cases hlo : j ≤ 1
    · exact .inl hlo
    · exact .inr (good j (by omega) hj)

theorem Poly.threshold (hL : Poly src (fun x => unary (L x))) :
    Poly src (fun x => unary (Isolation.threshold (L x))) := by
  have twice := (Poly.constant src (unary 2)).mul hL
  have fourth := ((twice.mul twice).mul twice).mul twice
  simpa only [Isolation.threshold, pow_succ, pow_zero, one_mul] using
    ((fourth.mul (hL.mul hL)).add hL).succ

theorem Poly.isolationPrime (hL : Poly src (fun x => unary (L x))) :
    Poly src (fun x => unary (Isolation.prime (L x))) := by
  have lo := hL.threshold
  have hi := (Poly.constant src (unary 2)).mul lo
  refine hi.of_lt_test (fun x => (Isolation.prime_spec (L x)).2.2) ?_
  intro Y u f j hx hj
  let test := fun y m => !(decide m.Prime &&
    (decide (Isolation.threshold (L (f y))+1 ≤ m) && decide (m ≤ 2*Isolation.threshold (L (f y)))))
  let inp := fun z : LoopIndex (fun y => j y+1) => pack (u z.val.1) (unary z.val.2)
  have h := Poly.refl inp
  have arg := h.left.trans (hx.reindex (fun z : LoopIndex (fun y => j y+1) => z.val.1))
  have l := arg.trans (lo.reindex (fun z : LoopIndex (fun y => j y+1) => f z.val.1))
  have r := arg.trans (hi.reindex (fun z : LoopIndex (fun y => j y+1) => f z.val.1))
  have all := hj.succ.allIndex (test := test) (h.right.natPrime.and ((l.succ.le h.right).and (h.right.le r))).not
  apply all.congr (fun _ => rfl)
  intro y
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Nat.lt_add_one_iff, test, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Nat.succ_le_iff, Isolation.prime, Nat.lt_find_iff]

theorem Poly.isolationBound (hL : Poly src (fun x => unary (L x))) {d : ℕ}
    (lim : ∀ x, Isolation.bound (L x) ≤ ((src x).length+2)^d) :
    Poly src (fun x => unary (Isolation.bound (L x))) :=
  (hL.succ.mul ((Poly.constant src (unary 2)).mul hL.threshold)).upow hL.clog2.succ lim

theorem Poly.isolationCount (hL : Poly src (fun x => unary (L x))) {d : ℕ}
    (lim : ∀ x, Isolation.bound (L x) ≤ ((src x).length+2)^d) :
    Poly src (fun x => unary (Isolation.count (L x))) :=
  hL.isolationPrime.upow hL.clog2.succ (fun x => (Isolation.count_le _).trans (lim x))

-- High digits of the index are consumed first so that the weight
-- accumulator can be updated by multiplying by the radix.
private def partialWeight (L p n j : ℕ) (r s : Fin L) (i : ℕ) :=
  Isolation.packed L p i (j / p^(n-i)) s r

private theorem partial_step (L p n j : ℕ) (r s : Fin L) {i : ℕ} (hi : i < n) :
    partialWeight L p n j r s (i+1) =
      (L+1)*p * partialWeight L p n j r s i +
      (j / p^(n-(i+1)) % p)^(r.val + L*s.val) % p := by
  have he : n-i = (n-(i+1))+1 := by omega
  simp only [partialWeight, Isolation.packed, Isolation.update, Isolation.radix,
    Isolation.digit, ← Nat.cast_pow, ZMod.val_natCast, he, pow_succ, Nat.div_div_eq_div_mul]
  rfl

theorem Poly.isolationWeight {r s : (x : X) → Fin (L x)}
    {j : (x : X) → Fin (Isolation.count (L x))}
    (hL : Poly src (fun x => unary (L x)))
    (hr : Poly src (fun x => unary (r x).val)) (hs : Poly src (fun x => unary (s x).val))
    (hj : Poly src (fun x => unary (j x).val)) {d : ℕ}
    (lim : ∀ x, Isolation.bound (L x) ≤ ((src x).length+2)^d) :
    Poly src (fun x => unary (Isolation.weights (L x) (j x) (r x) (s x))) := by
  let p := fun x => Isolation.prime (L x)
  let n := fun x => Isolation.rounds (L x)
  have hp : Poly src (fun x => unary (p x)) := hL.isolationPrime
  have hn : Poly src (fun x => unary (n x)) := hL.clog2.succ
  let F := fun x i => unary (partialWeight (L x) (p x) (n x) (j x) (r x) (s x) i)
  let f := fun z : LoopIndex n => z.val.1
  let i := fun z : LoopIndex n => z.val.2
  let inp := fun z => pack (pack (src (f z)) (unary (i z))) (F (f z) (i z))
  have step : Poly inp (fun z => F (f z) (i z+1)) := by
    have h := Poly.refl inp
    have lift {v : X → Bits} (hv : Poly src v) : Poly inp (fun z => v (f z)) :=
      h.left.left.trans (hv.reindex f)
    have pos (z) : 0 < p (f z) := (Isolation.prime_spec _).1.pos
    have plim (z) : p (f z) ^ (n (f z) - (i z+1)) ≤ ((inp z).length+2)^d := calc
      _ ≤ Isolation.count (L (f z)) := Nat.pow_le_pow_right (pos z) (Nat.sub_le ..)
      _ ≤ ((src (f z)).length+2)^d := (Isolation.count_le _).trans (lim _)
      _ ≤ _ := Nat.pow_le_pow_left (by simp only [inp, pack_length]; omega) _
    have divisor := (lift hp).upow ((lift hn).sub h.left.right.succ) plim
    have digit := ((lift hj).div divisor).umod (lift hp)
    have term := digit.modPow (lift (hr.add (hL.mul hs))) (lift hp) pos
    have run := ((lift (hL.succ.mul hp)).mul h.right).add term
    exact run.congr (fun _ => rfl) (fun z => congrArg unary (partial_step _ _ _ _ _ _ z.property).symm)
  have bound (x) (i : ℕ) (hi : i < n x) : (F x i).length ≤ ((src x).length+2)^d := by
    have : Fact (p x).Prime := ⟨(Isolation.prime_spec _).1⟩
    have pos : 0 < Isolation.radix (L x) (p x) :=
      Nat.mul_pos (Nat.succ_pos _) (Isolation.prime_spec _).1.pos
    simp only [F, unary, List.length_replicate, partialWeight]
    calc
      _ ≤ Isolation.radix (L x) (p x) ^ i := (Isolation.packed_bound ..).le
      _ ≤ Isolation.radix (L x) (p x) ^ n x := Nat.pow_le_pow_right pos hi.le
      _ ≤ Isolation.bound (L x) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Isolation.prime_spec _).2.2) _
      _ ≤ _ := lim x
  have run := Poly.ascend (F := F) hn (Poly.constant src (unary 0)) step bound
  simpa only [F, partialWeight, Nat.sub_self, pow_zero, Nat.div_one, Isolation.weights] using run

end OCT.Stack
