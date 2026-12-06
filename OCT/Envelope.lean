import OCT.Preprocess
import OCT.Resources
import OCT.Quasi
import OCT.BitWork

/-! A common budget for every compression step. Its quasipolynomial
part depends only on k and the absolute cut-cover constant. -/
namespace OCT.Envelope

def M (c k : ℕ) := 2 + c*(k+1)^3 + 2^(13 * Isolation.width c k * (Isolation.width c k + 1))

def scale (c : ℕ) := 128*c + 2

theorem quasi (c : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
    (M c k : ℝ) ≤ Real.exp (A * Real.log ((k : ℝ)+3)^2) := by
  obtain ⟨A, hA, h⟩ := Quasi.label_bound c
  exact ⟨A, hA, fun k => h k _ _ le_rfl le_rfl⟩

theorem boundM {c k L : ℕ} (h : L ≤ c*(k+1)^3) :
    L ≤ M c k ∧ Isolation.bound L ≤ M c k := by
  have hb := Isolation.bound_le (Isolation.width_spec h)
  unfold M
  omega

abbrev q (k I c i : ℕ) := Resources.base k I (M c k) i

theorem four (k I c i : ℕ) : 4 ≤ q k I c i := by
  have h : 2 ≤ M c k :=
    (Nat.le_add_right 2 _).trans (Nat.le_add_right _ _)
  exact Nat.add_le_add_right (h.trans (Nat.le_add_left _ _)) 2

/-- Reserve one full scan for an elementary graph/label operation, including
finding its original index. Arithmetic on large polynomial coefficients
has separate charges in the corresponding algorithms. -/
def scalar (q : ℕ) := BitWork.scan (q^4) (q^4)

theorem scalar_bound {q : ℕ} (hq : 2 ≤ q) : scalar q ≤ q^30 := by
  have h : q^4+1 ≤ q^5 := (Resources.Within.succ (show Resources.Within q 4 (q^4) from le_rfl) hq)
  have h' : 1024 ≤ q^10 := (show 1024 = 2^10 by decide).le.trans (Nat.pow_le_pow_left hq 10)
  calc
    scalar q = (q^4+1) * (1024*(q^4+1)^2) := rfl
    _ ≤ q^5 * (q^10 * (q^5)^2) := by gcongr
    _ = q^25 := by ring
    _ ≤ q^30 := Nat.pow_le_pow_right (by omega) (by decide)

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]

theorem grid {p : Preprocess.Procedure} {c : ℕ} (hp : Preprocess.Spec p c)
    (G : Instance W H) [DecidableRel G.cross] [DecidableRel G.outside] (hg : Network.Enumerates G)
    {k : ℕ} (hm : Fintype.card W = k+1) :
    2*(Preprocess.wrap p W H G hg).card + 2*Fintype.card W ≤ scale c * (k+1)^3 := by
  have h := Preprocess.card_le hp G hg
  rw [hm] at h ⊢
  calc
    _ ≤ 2 * (64*c*(k+1)^3) + 2*(k+1)^3 := by
      gcongr
      exact Nat.le_pow (by decide)
    _ = _ := by unfold scale; ring

end OCT.Envelope
