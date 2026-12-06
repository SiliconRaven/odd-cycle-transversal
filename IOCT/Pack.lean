import IOCT.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On selectors with no conflicts, simultaneously covering **every** optimum outside
the ordinary transversal requires exponentially many polynomial-size regions. This
leaves open algorithms that only preserve one solution. -/
namespace IOCT.Pack

open Selector

def family (r h : ℕ) : SimpleGraph (Vtx r h) := graph (fun _ _ _ _ => False)

def Covers {r h : ℕ} (R : Finset (Finset (Vtx r h))) : Prop :=
  ∀ D, Good (family r h) D →
    (∀ E, Good (family r h) E → D.card ≤ E.card) →
    ∃ J ∈ R, D \ remove r h ⊆ J

theorem optimum (r h k : ℕ) : Feasible (family r h) k ↔ budget r h ≤ k := by
  constructor
  · rintro ⟨D, hcard, hD⟩
    exact (lower hD).trans hcard
  · intro hk
    let f : Fin r → Tree.Label h := fun _ => ⟨0, Nat.pow_pos (by decide)⟩
    obtain ⟨D, hD, he, _⟩ := realize (C := fun _ _ _ _ => False) (f := f) (by simp [Consistent])
    exact ⟨D, he.le.trans hk, hD⟩

/-- A tuple can be recovered from its markers in a covering region. -/
theorem count {V : Type*} {r m s : ℕ} (mark : Fin r → Fin m → V)
    (hinj : ∀ i, Function.Injective (mark i)) (R : Finset (Finset V))
    (hs : ∀ J ∈ R, J.card ≤ s)
    (hcover : ∀ f : Fin r → Fin m, ∃ J ∈ R, ∀ i, mark i (f i) ∈ J) :
    m ^ r ≤ R.card * s ^ r := by
  classical
  choose region hmem hmark using hcover
  let code (f : Fin r → Fin m) : Σ J : ↥R, (Fin r → ↥J.val) :=
    ⟨⟨region f, hmem f⟩, fun i => ⟨mark i (f i), hmark f i⟩⟩
  have hi : Function.Injective code := by
    intro f g he
    funext i
    exact hinj i (congrArg (fun a : Σ J : ↥R, (Fin r → ↥J.val) => (a.2 i).val) he)
  calc
    m ^ r ≤ ∑ J : ↥R, J.val.card ^ r := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe]
        using Fintype.card_le_of_injective code hi
    _ ≤ ∑ _J : ↥R, s ^ r := Finset.sum_le_sum fun J _ => Nat.pow_le_pow_left (hs _ J.2) _
    _ = _ := by simp

/-- Each leaf assignment has a minimum independent transversal whose flags
lie outside the two-vertex ordinary transversal. -/
theorem count_minima {r h s : ℕ} (R : Finset (Finset (Vtx r h)))
    (hs : ∀ J ∈ R, J.card ≤ s) (hcover : Covers R) :
    (2 ^ h) ^ r ≤ R.card * s ^ r := by
  refine count (fun i y => Vtx.flag i y false) ?_ R hs ?_
  · intro i x y he
    exact (Vtx.flag.inj he).2.1
  · intro f
    obtain ⟨D, hD, he, hmark⟩ :=
      realize (C := fun _ _ _ _ => False) (f := f) (by simp [Consistent])
    obtain ⟨J, hm, hsub⟩ := hcover D hD (fun E hE => he.le.trans (lower hE))
    exact ⟨J, hm, fun i => hsub (Finset.mem_sdiff.mpr ⟨hmark i, by simp [remove]⟩)⟩

/-- A coarse elementary bound suffices for the exponent loss. -/
private theorem budget_le (h : ℕ) : 1 + h * (h + 2) ≤ 2 ^ (4 * h.sqrt) := by
  calc
    _ = (h + 1) ^ 2 := by ring
    _ ≤ ((h.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' h) _
    _ ≤ ((2 ^ h.sqrt) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self _) _
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm h.sqrt]

private theorem loss_le {h c p t : ℕ} (ht : 0 < t)
    (hh : ((3 + 7 * p + 4 * c) * t) ^ 2 ≤ h) :
    2 * h + 1 + 7 * h * p + 4 * h.sqrt * c * h ≤ (1 + h * (h + 2)) / t := by
  have hu : (3 + 7 * p + 4 * c) * t ≤ h.sqrt := Nat.le_sqrt'.2 hh
  have hupos : 0 < h.sqrt := lt_of_lt_of_le (Nat.mul_pos (by omega) ht) hu
  have hpos : 0 < h := lt_of_lt_of_le hupos (Nat.sqrt_le_self _)
  have hlin := Nat.le_mul_of_pos_right ((3 + 7 * p) * h) hupos
  apply (Nat.le_div_iff_mul_le ht).2
  calc
    _ ≤ ((3 + 7 * p + 4 * c) * h.sqrt * h) * t := by
      apply Nat.mul_le_mul_right
      nlinarith only [hlin, hpos]
    _ = ((3 + 7 * p + 4 * c) * t) * h.sqrt * h := by ring
    _ ≤ (h.sqrt * h.sqrt) * h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
    _ ≤ h * h := Nat.mul_le_mul_right _ (Nat.sqrt_le _)
    _ ≤ _ := by nlinarith

theorem vertices_le (h : ℕ) (hh : 0 < h) :
    Fintype.card (Vtx h h) + 2 ≤ 2 ^ (7 * h) := by
  rw [card_vtx, budget]
  have hs : h + 1 ≤ 2 ^ h := Nat.lt_two_pow_self
  have hsq := Nat.pow_le_pow_left hs 2
  have hmid : (2 * 2^h - 1) + (2^h - 1) + 2^h ≤ 4 * 2^h := by omega
  have htree := Nat.mul_le_mul (show 2 * h ≤ 2 * 2^h by omega) hmid
  calc
    _ ≤ 32 * (2 ^ h) ^ 2 := by nlinarith only [hsq, hs, htree]
    _ = 2 ^ (5 + h * 2) := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem rate {h c p t N k q : ℕ} (ht : 0 < t)
    (hh : ((3 + 7 * p + 4 * c) * t) ^ 2 ≤ h)
    (hk : k = 1 + h * (h + 2)) (hN : N ≤ 2 ^ (7 * h))
    (hq : (2 ^ h) ^ h ≤ q * (k ^ c) ^ h) :
    N ^ p * 2 ^ k ≤ q * 2 ^ (k / t) := by
  have hk' : k = h * h + (2 * h + 1) := by rw [hk]; ring
  have hkb : k ≤ 2 ^ (4 * h.sqrt) := hk ▸ budget_le h
  have hl : 2 * h + 1 + 7 * h * p + 4 * h.sqrt * c * h ≤ k / t := hk ▸ loss_le ht hh
  calc
    _ ≤ (2 ^ (7 * h)) ^ p * ((2 ^ h) ^ h * 2 ^ (2 * h + 1)) := by
      rw [hk', Nat.pow_add, Nat.pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
    _ ≤ (2 ^ (7 * h)) ^ p * (q * ((2 ^ (4 * h.sqrt)) ^ c) ^ h * 2 ^ (2 * h + 1)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      exact hq.trans (Nat.mul_le_mul_left q (Nat.pow_le_pow_left (Nat.pow_le_pow_left hkb c) h))
    _ = q * 2 ^ (2 * h + 1 + 7 * h * p + 4 * h.sqrt * c * h) := by
      rw [Nat.pow_add 2 (2 * h + 1 + 7 * h * p), Nat.pow_add 2 (2 * h + 1)]
      simp only [← Nat.pow_mul]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)

/-- For any fixed polynomial degrees and reciprocal loss 1/t, every
simultaneous cover eventually needs at least (n+2)^p times 2^(K−⌊K/t⌋)
regions. Here the minimum K is (h+1)^2. -/
theorem lower_bound {c p t h : ℕ} (ht : 0 < t)
    (hh : ((3 + 7 * p + 4 * c) * t) ^ 2 ≤ h)
    (R : Finset (Finset (Vtx h h))) (hs : ∀ J ∈ R, J.card ≤ (budget h h) ^ c)
    (hcover : Covers R) :
    (Fintype.card (Vtx h h) + 2) ^ p * 2 ^ (budget h h) ≤ R.card * 2 ^ (budget h h / t) := by
  have hhpos : 0 < h := lt_of_lt_of_le (Nat.pow_pos (Nat.mul_pos (by omega) ht)) hh
  exact rate ht hh rfl (vertices_le h hhpos) (count_minima R hs hcover)

end IOCT.Pack
