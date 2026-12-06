import OCT.TapeMatrix
import OCT.TapeSigned

/-! Uniform summation of polynomially many signed binary integers. -/
namespace OCT.Stack

theorem enc_bound (z : ℤ) : |z| ≤ 2 ^ (enc z).length := by
  have h := value_lt z.natAbs.bits
  rw [value_bits] at h
  have hz : z.natAbs ≤ 2 ^ (enc z).length :=
    h.le.trans (Nat.pow_le_pow_right (by decide) (by simp [enc]))
  rw [← Int.natCast_natAbs]
  exact_mod_cast hz

private theorem sum_bound (f : ℕ → ℤ) (b n : ℕ) (hf : ∀ i < n, |f i| ≤ 2^b) :
    |∑ i ∈ Finset.range n, f i| ≤ 2^(b+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg := ih (fun i hi => hf i (by omega))
    have h := (hf n (by omega)).trans (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
      (show b ≤ b+n by omega))
    rw [Finset.sum_range_succ, ← Nat.add_assoc, pow_succ]
    exact (abs_add_le _ _).trans (by omega)

variable {X : Type} {src : X → Bits} {n : X → ℕ}

/-- A uniform bound on the size of every word computable from a
polynomially bounded index and the original input. -/
theorem Poly.indexed_size {v : Index n → Bits}
    (count : Poly src (fun x => unary (n x))) (term : Poly (indexed src) v) :
    ∃ b, ∀ z : Index n, (v z).length ≤ ((src z.1).length+2)^b := by
  obtain ⟨p, hp⟩ := ((Poly.refl src).pair count).size
  obtain ⟨d, hd⟩ := term.size
  refine ⟨p*d, fun z => ?_⟩
  have h := hp z.1
  have hz : (indexed src z).length+2 ≤ ((src z.1).length+2)^p := by
    have := z.2.isLt
    simp only [indexed, pack_length, unary, List.length_replicate] at h ⊢
    omega
  rw [pow_mul]
  exact (Nat.le_add_right _ 2).trans ((hd z).trans (Nat.pow_le_pow_left hz d))

theorem Poly.intSum {f : X → ℕ → ℤ} (count : Poly src (fun x => unary (n x)))
    (term : Poly (indexed src) (fun z : Index n => enc (f z.1 z.2))) :
    Poly src (fun x => enc (∑ i ∈ Finset.range (n x), f x i)) := by
  let F (x : X) (k : ℕ) := enc (∑ i ∈ Finset.range k, f x i)
  let ix (z : LoopIndex n) : Index n := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input (z : LoopIndex n) := pack (indexed src (ix z)) (F z.val.1 z.val.2)
  have step : Poly input (fun z => F z.val.1 (z.val.2+1)) := by
    have h := Poly.refl input
    simpa only [F, ix, Finset.sum_range_succ] using h.right.intAdd (h.left.trans (term.reindex ix))
  obtain ⟨a, ha⟩ := count.size
  obtain ⟨b, hb⟩ := count.indexed_size term
  have bound (x : X) (k : ℕ) (hk : k < n x) :
      (F x k).length ≤ ((src x).length+2)^(max b a + 1) := by
    let q := (src x).length+2
    have h : Resources.Within q a (k+2) := by
      have hn := ha x
      simp only [unary, List.length_replicate] at hn
      unfold Resources.Within q
      omega
    have g : Resources.Within q b (q^b) := le_rfl
    have hs := sum_bound (f x) (q^b) k fun i hi => (enc_bound _).trans
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (hb ⟨x, ⟨i, hi.trans hk⟩⟩))
    exact (enc_length hs).trans (by simpa only [Nat.add_assoc, Resources.Within] using
      (g.add h (by unfold q; omega)))
  exact count.ascend (F := F) (Poly.constant src (enc 0)) step bound

theorem Poly.intFinSum {f : (x : X) → Fin (n x) → ℤ}
    (count : Poly src (fun x => unary (n x)))
    (term : Poly (indexed src) (fun z : Index n => enc (f z.1 z.2))) :
    Poly src (fun x => enc (∑ i, f x i)) := by
  let g (x : X) (i : ℕ) := if h : i < n x then f x ⟨i,h⟩ else 0
  have cell : Poly (indexed src) (fun z : Index n => enc (g z.1 z.2)) := by
    simpa [g] using term
  simpa only [Finset.sum_fin_eq_sum_range] using count.intSum (f := g) cell

end OCT.Stack
