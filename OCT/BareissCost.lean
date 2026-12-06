import OCT.Bareiss
import Mathlib.Data.Nat.Log

/-! Integer arithmetic work in §6. A scalar addition, subtraction,
multiplication, zero test or exact division is charged the square of
the larger signed operand length. This is a schoolbook arithmetic cost
model. Indexing, memory operations and compilation are separate costs. -/

namespace OCT.Bareiss.Cost

open Minors Dense

def bits (x : ℤ) := Nat.log 2 x.natAbs + 2

def charge (x y : ℤ) := (max (bits x) (bits y))^2

def Fits (x : ℤ) (b : ℕ) := |x| ≤ (2 : ℤ)^b

def Sized (A : List ℤ) (b : ℕ) := ∀ k, Fits (get A k) b

variable {x y : ℤ} {b d : ℕ} {A B : List ℤ}

theorem Fits.bits_le (hx : Fits x b) : bits x ≤ b+2 := by
  have habs : x.natAbs ≤ 2^b := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow]
    exact hx
  exact Nat.add_le_add_right ((Nat.log_mono_right habs).trans_eq (Nat.log_pow (by decide) b)) 2

theorem Fits.charge_le (hx : Fits x b) (hy : Fits y b) : charge x y ≤ (b+2)^2 :=
  Nat.pow_le_pow_left (max_le hx.bits_le hy.bits_le) 2

theorem Fits.mono (hx : Fits x b) (hb : b ≤ d) : Fits x d :=
  hx.trans (pow_le_pow_right₀ (by decide) hb)

theorem Fits.sub (hx : Fits x b) (hy : Fits y b) : Fits (x-y) (b+1) := by
  unfold Fits
  rw [pow_succ, mul_two]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem Fits.mul (hx : Fits x b) (hy : Fits y d) : Fits (x*y) (b+d) := by
  unfold Fits
  rw [abs_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (pow_nonneg (by decide) _)

theorem sized_rep {p : Polynomial ℤ} (h : Rep A p) (hp : Small p d b) : Sized A b :=
  fun k => by rw [h.coeff k]; exact hp.2 k

theorem sized_store {f : ℕ → ℤ} (hf : ∀ k ≤ d, Fits (f k) b) : Sized (store d f) b := by
  intro k
  by_cases h : k < d+1
  · simpa [store, Dense.get, h] using hf k (by omega)
  simp [store, Dense.get, h, Fits]

/-- Includes arbitrary partial sums, independent of accumulation order. -/
theorem sized_dot (ha : Sized A b) (hb : Sized B b) (k : ℕ) (s : Finset ℕ) (h : s.card ≤ d+1) :
    Fits (∑ i ∈ s, get A i * get B (k-i)) (b+b+d) :=
  Small.sum_abs s _ (h.trans (Nat.lt_two_pow_self (n := d))) fun i _ => (ha i).mul (hb (k-i))

theorem sized_mul (ha : Sized A b) (hb : Sized B b) : Sized (mul d A B) (b+b+d) := by
  apply sized_store
  intro k hk
  exact sized_dot ha hb k _ (by simp [hk])

theorem sized_sub (ha : Sized A b) (hb : Sized B b) : Sized (sub d A B) (b+1) :=
  sized_store (fun k _ => (ha k).sub (hb k))

private theorem sum_bound (n : ℕ) (f : ℕ → ℕ) {c : ℕ} (hf : ∀ i < n, f i ≤ c) :
    ∑ i ∈ Finset.range n, f i ≤ n*c := by
  simpa using Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))

/-- The common width budget for both cross-products, their difference
and the dividend in each exact integer division. -/
def width (D B : ℕ) := B+B+(D+D)+2

def scalar (D B : ℕ) := (width D B+2)^2

def scan (d : ℕ) (A : List ℤ) := ∑ k ∈ Finset.range (d+1), charge (get A k) 0

def dot (A B : List ℤ) (k n : ℕ) :=
  ∑ i ∈ Finset.range n,
    (charge (get A i) (get B (k-i)) +
      charge (get A i * get B (k-i)) (∑ j ∈ Finset.range i, get A j * get B (k-j)))

def product (d : ℕ) (A B : List ℤ) := ∑ k ∈ Finset.range (d+1), dot A B k (k+1)

def difference (d : ℕ) (A B : List ℤ) :=
  ∑ k ∈ Finset.range (d+1), charge (get A k) (get B k)

def division (d : ℕ) (A B : List ℤ) :=
  let k := first B (d+1)
  scan d B + ∑ n ∈ Finset.range (d+1),
    let Q := divide A B k n
    let s := ∑ i ∈ Finset.range n, get Q i * get B (n+k-i)
    dot Q B (n+k) n + charge (get A (n+k)) s + charge (get A (n+k) - s) (get B k)

def productOps (d : ℕ) := (d+1)*((d+1)*2)

def divisionOps (d : ℕ) := (d+1)+(d+1)*(d*2+2)

theorem scan_le (ha : Sized A b) : scan d A ≤ (d+1)*scalar d b := by
  apply sum_bound
  intro k _
  exact ((ha k).mono (by unfold width; omega)).charge_le (by simp [Fits])

theorem dot_le (ha : Sized A b) (hb : Sized B b) (k n : ℕ) (hn : n ≤ d+d+1) :
    dot A B k n ≤ n*(2*scalar d b) := by
  apply sum_bound
  intro i hi
  have h₁ : Fits (get A i) (width d b) := (ha i).mono (by unfold width; omega)
  have h₂ : Fits (get B (k-i)) (width d b) := (hb _).mono (by unfold width; omega)
  have h₃ : Fits (get A i * get B (k-i)) (width d b) :=
    ((ha i).mul (hb _)).mono (by unfold width; omega)
  have h₄ := sized_dot (d := d+d) ha hb k (Finset.range i) (by simp; omega)
  rw [two_mul]
  exact Nat.add_le_add (h₁.charge_le h₂) (h₃.charge_le (h₄.mono (by unfold width; omega)))

theorem product_le (ha : Sized A b) (hb : Sized B b) :
    product (d+d) A B ≤ productOps (d+d)*scalar d b := by
  unfold productOps
  simp only [mul_assoc]
  apply sum_bound
  intro k hk
  exact (dot_le ha hb k (k+1) (by omega)).trans (Nat.mul_le_mul_right _ (by omega))

theorem difference_le (ha : Sized A (b+b+(d+d))) (hb : Sized B (b+b+(d+d))) :
    difference (d+d) A B ≤ (d+d+1)*scalar d b := by
  apply sum_bound
  intro k _
  exact ((ha k).mono (by unfold width; omega)).charge_le ((hb k).mono (by unfold width; omega))

private theorem prefix_le (A B : List ℤ) (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    divide A B k m <+: divide A B k n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n hn ih =>
    rw [divide]
    exact ih.trans (List.prefix_append _ _)

theorem sized_prefix {m : ℕ} (hm : m ≤ d+1) (hq : Sized (exactDiv d A B) b) :
    Sized (divide A B (first B (d+1)) m) b := by
  let Q := divide A B (first B (d+1)) m
  obtain ⟨tail, ht⟩ := prefix_le A B (first B (d+1)) hm
  intro i
  change Fits (get Q i) b
  by_cases h : i < Q.length
  · have hb := hq i
    change Q ++ tail = exactDiv d A B at ht
    rw [← ht, Dense.get, List.getElem?_append_left h] at hb
    exact hb
  simp [Dense.get, h, Fits]

theorem division_le (hA : Sized A (b+b+(d+d)+1)) (hB : Sized B b)
    (hQ : Sized (exactDiv d A B) b) :
    division d A B ≤ divisionOps d * scalar d b := by
  unfold division divisionOps
  rw [add_mul, mul_assoc]
  apply Nat.add_le_add (scan_le hB)
  apply sum_bound
  intro n hn
  let k := first B (d+1)
  let Q := divide A B k n
  have hq : Sized Q b := sized_prefix hn.le hQ
  let s := ∑ i ∈ Finset.range n, get Q i * get B (n+k-i)
  have hs : Fits s (b+b+(d+d)+1) :=
    (sized_dot (d := d+d) hq hB (n+k) (Finset.range n) (by simp; omega)).mono (by omega)
  have hx := hA (n+k)
  have hd : dot Q B (n+k) n ≤ d*(2*scalar d b) :=
    (dot_le hq hB _ _ (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  have hc : charge (get A (n+k)) s ≤ scalar d b :=
    (hx.mono (by unfold width; omega)).charge_le (hs.mono (by unfold width; omega))
  have hy : charge (get A (n+k) - s) (get B k) ≤ scalar d b :=
    (hx.sub hs).charge_le ((hB k).mono (by omega))
  have hh := Nat.add_le_add (Nat.add_le_add hd hc) hy
  rw [add_mul, mul_assoc, two_mul (scalar d b)]
  exact hh.trans_eq (by ring)

variable {ι ρ : Type*}

def update (D : ℕ) (den : List ℤ) (T : ι × ρ → List ℤ) (p e : ι × ρ) : ℕ :=
  let left := mul (D+D) (T p) (T e)
  let right := mul (D+D) (T (e.1, p.2)) (T (p.1, e.2))
  product (D+D) (T p) (T e) + product (D+D) (T (e.1, p.2)) (T (p.1, e.2)) +
    difference (D+D) left right + division D (sub (D+D) left right) den

def updateOps (d : ℕ) :=
  productOps (d+d) + productOps (d+d) + (d+d+1) + divisionOps d

theorem update_le {T : ι × ρ → List ℤ} {den : List ℤ} {p e : ι × ρ}
    (h₁ : Sized (T p) b) (h₂ : Sized (T e) b)
    (h₃ : Sized (T (e.1, p.2)) b) (h₄ : Sized (T (p.1, e.2)) b)
    (hD : Sized den b) (hQ : Sized (Bareiss.update d den T p e) b) :
    update d den T p e ≤ updateOps d * scalar d b := by
  have hl := sized_mul (d := d+d) h₁ h₂
  have hr := sized_mul (d := d+d) h₃ h₄
  unfold updateOps
  rw [add_mul, add_mul, add_mul]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (product_le h₁ h₂) (product_le h₃ h₄)) (difference_le hl hr))
    (division_le (sized_sub hl hr) hD hQ)

private def peak {α : Type*} (f : α → ℕ) (l : List α) :=
  l.foldr (fun x n => max (f x) n) 0

private theorem peak_le {α : Type*} {f : α → ℕ} {l : List α} {a : ℕ}
    (h : ∀ x ∈ l, f x ≤ a) : peak f l ≤ a := by
  induction l with
  | nil => simp [peak]
  | cons x l ih =>
    exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem map_sum_le {α : Type*} {f : α → ℕ} {l : List α} {a : ℕ}
    (h : ∀ x ∈ l, f x ≤ a) : (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- The argmax fold makes at most two weight queries per entry. Charge
one more for the all-zero stopping test. One update per surviving entry. -/
def roundOps (m D : ℕ) := (2*m+1)*(D+1) + m*updateOps D

/-- Table traffic allowance for one round. At most `2*m+2` table
lookups for pivot, stopping test and next denominator, four per update,
plus filtering and insertion into a set of at most `n` labels. A lookup
scans at most `m` pairs. Each scalar operand lookup visits at most
`2*D+2` slots, also allowing for quotient prefix appends. -/
def visits (m n D : ℕ) :=
  (2*m+2+4*m)*(m+1) + 4*m+n+1 + 8*(D+1)*(roundOps m D+1)

/-- `w` bounds the label comparison/copy cost. Include counters and
signed coefficient width in the charge for visiting a cell. -/
def span (w m n D B : ℕ) := 4+w+m+n+D+width D B

def memory (w m n D B : ℕ) := visits m n D * (span w m n D B)^2

variable [DecidableEq ι] [DecidableEq ρ]

/-- Charge the same scans, updates and stop decisions as `Bareiss.pivots`.
The arithmetic charge uses the actual coefficients. Memory is counted
separately, allowing full table scans in each round. -/
def loop (D : ℕ) : ℕ → List (ι × ρ) → List ℤ → (ι × ρ → List ℤ) → ℕ
  | 0, _, _, _ => 0
  | n+1, l, den, T =>
    let search := (2*l.length+1)*peak (fun e => scan D (T e)) l
    match l.argmax (fun e => weight D (T e)) with
    | none => search
    | some p =>
      if first (T p) (D+1) = D+1 then search else
        let l' := Selection.remaining l p
        search + (l'.map (update D den T p)).sum +
          loop D n l' (T p) (read (table D den T p l))

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable {v : Valuation K Γ₀} {φ : Polynomial ℤ →+* K}
variable {a : ι → ρ → Polynomial ℤ} {l₀ xs l : List (ι × ρ)} {c : ι → ρ → K}
variable {den : List ℤ} {T : ι × ρ → List ℤ}

theorem loop_le [Fintype ρ] (inj : Function.Injective φ) (hv : AtZero v φ)
    (ha : ∀ e ∈ l₀, Small (a e.1 e.2) d b) (hr : Rectangle l₀)
    (n : ℕ) (st : Reached v l₀ (fun i h => φ (a i h)) xs l c)
    (h : Represents a xs l den T) {m : ℕ} (hm : l.length ≤ m) :
    let r := Fintype.card ρ
    let D := r*d
    let B := r*(b+D+r)
    loop D n l den T ≤ n * (roundOps m D * scalar D B) := by
  let r := Fintype.card ρ
  let D := r*d
  let B := r*(b+D+r)
  change loop D n l den T ≤ n * (roundOps m D * scalar D B)
  induction n generalizing xs l c den T with
  | zero => simp [loop]
  | succ n ih =>
    obtain ⟨ho, hz⟩ := h.scan_eq inj hv ha hr st
    obtain ⟨_, hd, hs⟩ := st.bounded φ a ha hr
    have hden : Sized den B := sized_rep h.1 hd
    have hT (e) (he : e ∈ l) : Sized (T e) B := sized_rep (h.2 _ he) (hs _ he).1
    have hsearch : (2*l.length+1)*peak (fun e => scan D (T e)) l ≤
        (2*m+1)*(D+1)*scalar D B := by
      rw [mul_assoc]
      exact Nat.mul_le_mul (by omega) (peak_le (fun e he => scan_le (hT e he)))
    have hstop : (2*l.length+1)*peak (fun e => scan D (T e)) l ≤
        (n+1)*(roundOps m D * scalar D B) :=
      (hsearch.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    change l.argmax (fun e => weight D (T e)) = _ at ho
    rw [loop, ho]
    cases hp : l.argmax (fun e => v (c e.1 e.2)) with
    | none => exact hstop
    | some p =>
      have hmem : p ∈ l := List.argmax_mem (by rw [hp]; simp)
      have hz' : first (T p) (D+1) = D+1 ↔ v (c p.1 p.2) = 0 := hz p hmem
      simp only [hz']
      split
      · exact hstop
      next hn =>
        let l' := Selection.remaining l p
        have hm' : l'.length ≤ m := (List.length_filter_le _ _).trans hm
        have st' := st.step hp hn
        have h' := h.step inj ha st hr hp hn
        have hb' := (st'.bounded φ a ha hr).2.2
        have hu (e) (he : e ∈ l') : update D den T p e ≤ updateOps D * scalar D B := by
          have he' := (List.mem_filter.mp he).1
          have rect := (st.invariant hr).1
          have hQ := sized_rep (h'.2 _ he) (hb' e he).1
          rw [read_table _ _ _ _ _ he] at hQ
          exact update_le (hT p hmem) (hT e he')
            (hT _ (rect e he' p hmem)) (hT _ (rect p hmem e he')) hden hQ
        have hh := (map_sum_le hu).trans (Nat.mul_le_mul_right _ hm')
        exact (Nat.add_le_add (Nat.add_le_add hsearch hh) (ih st' h' hm')).trans_eq (by
          unfold roundOps; ring)

/-- The explicit scan and coefficient tables are input. The extra
memory allowance pays for their initial tabulation. -/
def run (w n d b : ℕ) (l : List (ι × ρ)) (A : ι → ρ → List ℤ) : ℕ :=
  let data := l.map (fun e => (e, A e.1 e.2))
  loop (n*d) n l [1] (read data) + (n+1)*memory w l.length n (n*d) (n*(b+n*d+n))

/-- A single coarse power for composition with the list-size bounds. -/
private theorem budget (w m n d b q : ℕ)
    (hq : 4 ≤ q) (hw : w ≤ q) (hm : m ≤ q) (hn : n ≤ q) (hd : d ≤ q) (hb : b ≤ q) :
    let D := n*d
    let B := n*(b+D+n)
    n*(roundOps m D * scalar D B) + (n+1)*memory w m n D B ≤ q^42 := by
  have plus {x y i j : ℕ} (hx : x ≤ q^i) (hy : y ≤ q^j) :
      x+y ≤ q^(max i j + 1) := by
    have h₁ := hx.trans (Nat.pow_le_pow_right (by omega : 0 < q) (le_max_left i j))
    have h₂ := hy.trans (Nat.pow_le_pow_right (by omega : 0 < q) (le_max_right i j))
    rw [pow_succ]
    exact (Nat.add_le_add h₁ h₂).trans (by
      rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  have times {x y i j : ℕ} (hx : x ≤ q^i) (hy : y ≤ q^j) :
      x*y ≤ q^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul hx hy
  have square {x i : ℕ} (hx : x ≤ q^i) : x^2 ≤ q^(i*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hx 2
  have lift {x : ℕ} (h : x ≤ q) : x ≤ q^1 := by simpa using h
  have one := lift (show 1 ≤ q by omega)
  have two := lift (show 2 ≤ q by omega)
  have four := lift hq
  have eight : 8 ≤ q^2 := times two four
  have m' := lift hm
  have n' := lift hn
  let D := n*d
  let B := n*(b+D+n)
  have dd : D ≤ q^2 := times n' (lift hd)
  have bb : B ≤ q^5 := times n' (plus (plus (lift hb) dd) n')
  have ww : width D B ≤ q^8 := plus (plus (plus bb bb) (plus dd dd)) two
  have sc : scalar D B ≤ q^18 := square (plus ww two)
  have dm := plus (plus dd dd) one
  have pr : productOps (D+D) ≤ q^9 := times dm (times dm two)
  have dv : divisionOps D ≤ q^8 :=
    plus (plus dd one) (times (plus dd one) (plus (times dd two) two))
  have up : updateOps D ≤ q^12 := plus (plus (plus pr pr) dm) dv
  have ro : roundOps m D ≤ q^14 :=
    plus (times (plus (times two m') one) (plus dd one)) (times m' up)
  have sp : span w m n D B ≤ q^9 :=
    plus (plus (plus (plus (plus four (lift hw)) m') n') dd) ww
  have look := times (plus (plus (times two m') two) (times four m')) (plus m' one)
  have moves : visits m n D ≤ q^21 :=
    plus (plus (plus (plus look (times four m')) n') one)
      (times (times eight (plus dd one)) (plus ro one))
  have mem : memory w m n D B ≤ q^39 := times moves (square sp)
  exact plus (times n' (times ro sc)) (times (plus n' one) mem)

theorem run_bound [Fintype ρ] {n : ℕ} {A : ι → ρ → List ℤ}
    (w : ℕ) (inj : Function.Injective φ) (hv : AtZero v φ)
    (hn : n = Fintype.card ρ) (hr : Rectangle l) (ha : ∀ e ∈ l, Small (a e.1 e.2) d b)
    (hA : ∀ e ∈ l, Rep (A e.1 e.2) (a e.1 e.2)) {q : ℕ}
    (hq : 4 ≤ q) (hw : w ≤ q) (hm : l.length ≤ q) (hn' : n ≤ q) (hd : d ≤ q) (hb : b ≤ q) :
    run w n d b l A ≤ q^42 := by
  subst n
  have h := loop_le inj hv ha hr (Fintype.card ρ) Reached.init (Represents.init hA) le_rfl
  exact (Nat.add_le_add_right h _).trans (budget _ _ _ _ _ q hq hw hm hn' hd hb)

end OCT.Bareiss.Cost
