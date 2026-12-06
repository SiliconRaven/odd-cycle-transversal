import OCT.Time

namespace OCT.Resources

open Function Finset

/-! Composition rules for local resource certificates. The exponent is a
parameter: it must be fixed independently of the instance. -/

def Within (q c n : ℕ) : Prop := n ≤ q ^ c

namespace Within

variable {q n m c e : ℕ}

theorem smaller (h : Within q c n) (hm : m ≤ n) : Within q c m := hm.trans h

theorem raise (h : Within q c n) (hq : 0 < q) (he : c ≤ e) : Within q e n :=
  h.trans (Nat.pow_le_pow_right hq he)

theorem larger (h : Within q c n) {r : ℕ} (hr : q ≤ r) : Within r c n :=
  h.trans (Nat.pow_le_pow_left hr c)

theorem linear (h : n ≤ q) : Within q 1 n := by simpa [Within] using h

theorem constant (hq : 2 ≤ q) (n : ℕ) : Within q (Nat.log 2 n + 1) n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans (Nat.pow_le_pow_left hq _)

theorem mul (h : Within q c n) (g : Within q e m) : Within q (c + e) (n * m) := by
  unfold Within
  rw [pow_add]
  exact Nat.mul_le_mul h g

theorem pow (h : Within q c n) (d : ℕ) : Within q (c * d) (n ^ d) := by
  unfold Within
  rw [pow_mul]
  exact Nat.pow_le_pow_left h d

theorem add (h : Within q c n) (g : Within q e m) (hq : 2 ≤ q) :
    Within q (max c e + 1) (n + m) := by
  unfold Within
  rw [pow_succ']
  calc
    _ ≤ q ^ max c e + q ^ max c e :=
      Nat.add_le_add (h.raise (by omega) (le_max_left _ _)) (g.raise (by omega) (le_max_right _ _))
    _ = 2 * q ^ max c e := by ring
    _ ≤ q * q ^ max c e := Nat.mul_le_mul_right _ hq

theorem succ (h : Within q c n) (hq : 2 ≤ q) : Within q (c + 1) (n + 1) := by
  simpa using h.add (show Within q 0 1 from le_rfl) hq

theorem sum {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : Within q c s.card) (hf : ∀ a ∈ s, Within q e (f a)) :
    Within q (c + e) (∑ a ∈ s, f a) := by
  apply (h.mul (show Within q e (q ^ e) from le_rfl)).smaller
  simpa using (sum_le_sum hf : (∑ a ∈ s, f a) ≤ ∑ _ ∈ s, q ^ e)

end Within

def base (k I L i : ℕ) : ℕ :=
  let b := Rates.block (k + 1) i
  I + k + 2 ^ b + Dimension.d (k + 1) b + L + 2

def varDegree (C : ℕ) := Nat.log 2 C + 3

section Bounds

variable {k I L i : ℕ}

theorem base_bounds (k I L i : ℕ) :
    let q := base k I L i
    let b := Rates.block (k + 1) i
    2 ≤ q ∧ I ≤ q ∧ k + 2 ≤ q ∧ L ≤ q ∧ b + 1 ≤ q ∧ 2 ^ b ≤ q ∧ Dimension.d (k + 1) b ≤ q := by
  have : Rates.block (k+1) i ≤ k+1 := (Rates.block_bounds (i := i) (Nat.succ_pos k)).2.1
  have h : 0 < 2 ^ Rates.block (k+1) i := Nat.pow_pos (by decide)
  dsimp [base]
  omega

theorem padded (C : ℕ) (hi : i ≤ Nat.log 2 (k + 1)) :
    Within (base k I L i) (varDegree C) (Rates.padded C (k + 1) i) := by
  obtain ⟨hq, _, hm, _⟩ := base_bounds k I L i
  have hm' : Within (base k I L i) 1 (k + 1) := Within.linear (by omega)
  have hd := hm'.smaller (Nat.pow_le_of_le_log (Nat.succ_ne_zero k) hi)
  exact ((Within.constant hq C).mul hm').mul hd

/-- This bounds the sum of all level sizes and the probe enumeration. -/
theorem catalogue (k I L i : ℕ) :
    let m := k + 1
    let b := Rates.block m i
    Within (base k I L i) 3
      ((∑ j ∈ range (b + 1), Dimension.d m j) + 2 ^ b * Dimension.d m b) := by
  let m := k + 1
  let b := Rates.block m i
  let q := base k I L i
  obtain ⟨hq, _, _, _, hb, hp, hd⟩ := base_bounds k I L i
  have hdim : Within q 1 (Dimension.d m b) := Within.linear hd
  have hcard : Within q 1 (range (b + 1)).card := Within.linear (by simpa using hb)
  have hsum : Within q 2 (∑ j ∈ range (b + 1), Dimension.d m j) :=
    hcard.sum fun j hj => hdim.smaller (Dimension.mono (Nat.succ_pos k)
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  exact hsum.add ((Within.linear hp).mul hdim) hq

theorem candidates {u e : ℕ} (hu : Within (base k I L i) e u) :
    Within (base k I L i) (e + 3)
      (u * ∑ j ∈ range (Rates.block (k + 1) i + 1), Dimension.d (k + 1) j) :=
  hu.mul ((catalogue k I L i).smaller (Nat.le_add_right _ _))

end Bounds

/-- At most three literal slots per clause, each with an index of at
most n bits. Allow two tag bits per slot and unary size headers. -/
def formulaBudget (n clauses : ℕ) := n + 2 + clauses * (3 * (n + 2) + 1)

def formulaDegree (C : ℕ) := 16 + 3 * varDegree C

theorem formula_bound {q n t r u : ℕ} (hq : 2 ≤ q) (hn : Within q u n)
    (ht : t ≤ n) (hr : r ≤ 104 * t + (2 * t) ^ 2 + 2 * n) :
    Within q (16 + 3 * u) (formulaBudget n r + 2) := by
  have hcl : r ≤ 128 * (n + 1)^2 := by nlinarith
  have he : formulaBudget n r + 2 ≤ 1024 * (n + 1) ^ 3 := calc
    _ ≤ n + 2 + (128 * (n+1)^2) * (3 * (n + 2) + 1) + 2 := by unfold formulaBudget; gcongr
    _ ≤ 1024 * (n + 1) ^ 3 := by nlinarith [Nat.zero_le (n ^ 3)]
  have hc : Within q 10 1024 := Nat.pow_le_pow_left hq 10
  exact ((hc.mul ((hn.succ hq).pow 3)).smaller he).raise (by omega) (by omega)

/-- The number of search queries when there are r regions. -/
theorem queries {k I L i C r : ℕ} (hi : i ≤ Nat.log 2 (k + 1))
    (hr : Within (base k I L i) 3 r) :
    Within (base k I L i) (3 + (varDegree C + 1))
      (r * (Rates.padded C (k + 1) i + 1)) :=
  hr.mul ((padded C hi).succ (base_bounds k I L i).1)

/-- Bit lengths can be bounded without charging a whole large integer as
one step. An unsigned magnitude smaller than 2^a fits in a bits. -/
theorem bits_mul {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x * y < 2 ^ (a + b) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ hx.le).trans_lt (Nat.mul_lt_mul_of_pos_left hy (by positivity))

theorem bits_add {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x + y < 2 ^ (max a b + 1) := by
  have h : 2 ^ a ≤ (2 : ℕ) ^ max a b := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have g : 2 ^ b ≤ (2 : ℕ) ^ max a b := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  rw [pow_succ]
  omega

theorem bits_sum {ι : Type*} {s : Finset ι} {x : ι → ℕ} {a b : ℕ}
    (hs : s.card < 2 ^ b) (hx : ∀ i ∈ s, x i ≤ 2 ^ a) :
    ∑ i ∈ s, x i < 2 ^ (b + a) := by
  have h := sum_le_sum hx
  rw [pow_add]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hs (by positivity))
  simpa using h

/-- All certificates refer to the *same* deterministic step. No pure
state-changing operations can be inserted for free between certificates. -/
def Reaches {σ : Type*} (next : σ → σ) (s t : σ) (budget : ℕ) : Prop :=
  ∃ n ≤ budget, next^[n] s = t

namespace Reaches

variable {σ : Type*} {next : σ → σ} {s t u : σ} {a b : ℕ}

theorem stay : Reaches next s s 0 := ⟨0, le_rfl, rfl⟩

theorem step : Reaches next s (next s) 1 := ⟨1, le_rfl, rfl⟩

theorem weaken (h : Reaches next s t a) (hle : a ≤ b) : Reaches next s t b := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans hle, he⟩

theorem chain (h : Reaches next s t a) (g : Reaches next t u b) : Reaches next s u (a+b) := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, ht⟩ := g
  exact ⟨m+n, by omega, by rw [iterate_add_apply, he, ht]⟩

theorem loop {x : ℕ → σ} {n : ℕ} (h : ∀ j < n, Reaches next (x j) (x (j+1)) a) :
    Reaches next (x 0) (x n) (n*a) := by
  induction n with
  | zero => simpa using (stay (next := next) (s := x 0))
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih fun j hj => h j (by omega)).chain (h n (by omega))

end Reaches

/-- One prefix consists of local preprocessing, boundedly many SAT queries
with local preparation/recovery, and local finalization. Each checkpoint
must be reachable in actual steps. `d` bounds non-oracle work, `e` bounds
the polynomial factor in SAT, `T` is the SAT exponential factor. -/
def Prefix {σ : Type*} (next : σ → σ) (s t : σ) (q n d e T : ℕ) : Prop :=
  ∃ regions queries : ℕ, ∃ x : ℕ → σ,
    Within q 3 regions ∧ queries ≤ regions * (n + 1) ∧
    Reaches next s (x 0) (q ^ d) ∧
    (∀ j < queries, ∃ start finish : σ, ∃ vars clauses : ℕ,
      vars ≤ n ∧ clauses ≤ 104 * vars + (2 * vars) ^ 2 + 2 * n ∧
      Reaches next (x j) start (q ^ d) ∧
      Reaches next start finish ((formulaBudget n clauses + 2) ^ e * T) ∧
      Reaches next finish (x (j+1)) (q ^ d)) ∧
    Reaches next (x queries) t (q ^ d)

/-- All exponents here depend only on uniform constants, including the
constant C in the reduction's variable bound. -/
def degree (C d e : ℕ) := 8 + varDegree C + max d (formulaDegree C * e)

private lemma sandwich {q T d p : ℕ} (hq : 2 ≤ q) (hT : 1 ≤ T) (h : d ≤ p) :
    q ^ d + q ^ p * T + q ^ d ≤ q ^ (p + 2) * T := by
  have hd : q ^ d ≤ q ^ p * T :=
    (Nat.pow_le_pow_right (by omega) h).trans (Nat.le_mul_of_pos_right _ hT)
  calc
    _ ≤ 3 * (q ^ p * T) := by omega
    _ ≤ q ^ 2 * (q ^ p * T) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [pow_add]; ring

theorem Prefix.reaches {σ : Type*} {next : σ → σ} {s t : σ} {k I L i C d e T : ℕ}
    (hi : i ≤ Nat.log 2 (k+1)) (hT : 1 ≤ T)
    (h : Prefix next s t (base k I L i) (Rates.padded C (k+1) i) d e T) :
    Reaches next s t (base k I L i ^ degree C d e * T) := by
  let q := base k I L i
  let p := max d (formulaDegree C * e)
  have hq : 2 ≤ q := (base_bounds k I L i).1
  obtain ⟨r, l, x, hr, hl, hpre, hquery, hpost⟩ := h
  have hstep : ∀ j < l, Reaches next (x j) (x (j+1)) (q ^ (p + 2) * T) := by
    intro j hj
    obtain ⟨a, b, v, c, hv, hc, h₁, h₂, h₃⟩ := hquery j hj
    have hf := formula_bound hq (padded C hi) hv hc
    have hp : Within q p ((formulaBudget (Rates.padded C (k+1) i) c + 2) ^ e) :=
      (hf.pow e).raise (by omega) (le_max_right _ _)
    exact ((h₁.chain (h₂.weaken (Nat.mul_le_mul_right T hp))).chain h₃).weaken
      (sandwich hq hT (le_max_left _ _))
  have hcount : l ≤ q ^ (3 + (varDegree C + 1)) := hl.trans (queries hi hr)
  let mid := 3 + (varDegree C + 1) + (p + 2)
  have hloop : Reaches next (x 0) (x l) (q ^ mid * T) := by
    apply (Reaches.loop hstep).weaken
    rw [show q ^ mid = q ^ (3 + (varDegree C + 1)) * q ^ (p + 2) from pow_add _ _ _,
      mul_assoc]
    exact Nat.mul_le_mul_right _ hcount
  rw [show degree C d e = mid + 2 by unfold degree mid p; omega]
  exact ((hpre.chain hloop).chain hpost).weaken (sandwich hq hT (by unfold mid p; omega))

/-- Configuration certificate assembled from per-prefix traces, including
initialization and output processing in the first and last prefixes. -/
def Trace {σ α : Type*} (next : σ → σ) (out : σ → Option α) (s : σ)
    (k I L C d e i : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ a ≤ I, ∃ x : ℕ → σ, x 0 = s ∧ (out (x a)).isSome ∧
    ∀ j < a, Prefix next (x j) (x (j+1)) (base k I L i) (Rates.padded C (k+1) i)
      d e ⌈Real.exp (f (Rates.padded C (k+1) i))⌉₊

section Complete

variable {σ α : Type*} {next : σ → σ} {out : σ → Option α} {s : σ}
  {k I L C d e i : ℕ} {f : ℕ → ℝ}

theorem Trace.halts (h : Trace next out s k I L C d e i f) (hi : i ≤ Nat.log 2 (k + 1)) :
    ∃ n ≤ Time.work k I L (degree C d e) C f i, (out (next^[n] s)).isSome := by
  obtain ⟨a, ha, x, hx, hy, hsteps⟩ := h
  have ht : 1 ≤ ⌈Real.exp (f (Rates.padded C (k+1) i))⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  obtain ⟨n, hn, he⟩ := Reaches.loop (fun j hj => Prefix.reaches hi ht (hsteps j hj))
  refine ⟨n, ?_, ?_⟩
  · unfold Time.work
    exact (hn.trans (Nat.mul_le_mul_right _ ha)).trans_eq (mul_assoc _ _ _).symm
  · rw [← hx, he]
    exact hy

theorem finishes {init : ℕ → σ}
    (h : ∀ i ≤ Nat.log 2 (k + 1), Trace next out (init i) k I L C d e i f) :
    Time.Finishes next out init k (Time.work k I L (degree C d e) C f) :=
  fun i hi => (h i hi).halts hi

end Complete
end OCT.Resources
