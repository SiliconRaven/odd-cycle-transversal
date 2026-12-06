import OCT.Layers
import OCT.BareissCost
import OCT.Resources
import OCT.CoeffCost

/-! Work to construct all lists used by the frequency cover. Input rows are
already tabulated. We charge full-list lookup, repeated coefficient table
construction, the raw candidates before deduplication, and comparison sorts.
The model counts digit operations, not Lean evaluator time. -/

namespace OCT.LayerCost

open Resources

/-- The scalar charge used by Bareiss covers the BitWork instruction
price up to this constant, including the sign and zero cases. -/
theorem scalar (o : BitWork.Op) (x y : ℤ) (h : o ≠ .shl ∧ o ≠ .shr) :
    let w := max (Bareiss.Cost.bits x) (Bareiss.Cost.bits y)
    o.eval w x y = o.value x y ∧ o.ticks w ≤ 4096 * Bareiss.Cost.charge x y := by
  let w := max (Bareiss.Cost.bits x) (Bareiss.Cost.bits y)
  have fit (a : ℤ) (ha : Bareiss.Cost.bits a ≤ w) : BitWork.Fits w a := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.natAbs).trans_le
    apply Nat.pow_le_pow_right (by decide)
    unfold Bareiss.Cost.bits at ha
    omega
  have ok : o.ok w x y :=
    ⟨fit x (le_max_left _ _), fit y (le_max_right _ _), by simp [h.1, h.2]⟩
  refine ⟨o.eval_spec ok, (o.ticks_le w).trans ?_⟩
  have hw : 1 ≤ w := by
    unfold w Bareiss.Cost.bits
    omega
  change 1024*(w+1)^2 ≤ 4096*w^2
  exact (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (show w+1 ≤ 2*w by omega) 2)).trans_eq
    (by ring)

/-- In each exact-division cell the computed dividend is a multiple of
the divisor, so signed truncation and Euclidean division agree. -/
theorem div_cell (p q : Polynomial ℤ) (n : ℕ) :
    let k := q.natTrailingDegree
    let x := (p*q).coeff (n+k) - ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n+k-i)
    let y := q.coeff k
    BitWork.Op.quot.eval (max (Bareiss.Cost.bits x) (Bareiss.Cost.bits y)) x y = x / y := by
  dsimp only
  rw [Dense.Rep.div_step]
  exact (scalar .quot _ _ (by decide)).1.trans (Int.tdiv_eq_ediv_of_dvd (dvd_mul_left _ _))

variable {U S T : Type} [Fintype U] [Fintype S] [Fintype T]
variable [LinearOrder U] [LinearOrder S] [LinearOrder T] [DecidableEq S] [DecidableEq T]

def base (w m b B : ℕ) (data : Layers.Input U S T) :=
  4 + Fintype.card U + 2*m + b + Dimension.d m b + data.degree + B + w

/-- Comparing a pair of labels can sort the column set and both row
multisets. A label contains at most |U|+2j primitive indices. -/
def key (w u j : ℕ) := (4+w+u+2*j)^4

/-- Slots considered before deduplication. Allow two constructions of
the rows, for the fuel and for the scan. Include the scan entries too. -/
def slots (u prev s rows raw entries : ℕ) := 4 + prev*u + s + 2*(raw+rows) + entries

def arrange (slots key : ℕ) := slots^2 * BitWork.word (slots+key)

def lookup (rows key d B : ℕ) :=
  BitWork.scan (rows+1) key + (d+1)*(B+2)

private theorem prices {q w u j s t d B n : ℕ} (hq : 4 ≤ q)
    (hkey : 4+w+u+j ≤ q) (hs : s ≤ q) (ht : t ≤ q) (hd : d ≤ q) (hb : B ≤ q) (hn : n ≤ q) :
    let K := key w u j
    let D := Coefficients.deg d j
    let C := Coefficients.bits s t d B j
    Within q 8 K ∧ Within q 3 D ∧ Within q 6 C ∧ Within q 129 (lookup n K D C) := by
  let K := key w u j
  let D := Coefficients.deg d j
  let C := Coefficients.bits s t d B j
  have h2 : 2 ≤ q := by omega
  have hpos : 0 < q := by omega
  have hj := Within.linear (show j ≤ q by omega)
  have hD := Within.linear hd
  have hB := Within.linear hb
  have hdeg : Within q 3 D := hj.mul (hD.add hD h2)
  have hsum := ((Within.linear hs).add (Within.linear ht) h2).add hj h2
  have hh := ((hB.add hB h2).add (hD.add hD h2) h2).add hdeg h2
  have hbits : Within q 6 C := hj.mul (hh.add ((Within.linear h2).mul hsum) h2)
  have hk : Within q 8 K := by
    unfold K key
    rw [show 4+w+u+2*j = (4+w+u+j)+j by omega]
    exact ((Within.linear hkey).add hj h2).pow 4
  have hscan : Within q 128 (BitWork.scan (n+1) K) := by
    have hc : Within q 8 (n+1) := ((Within.linear hn).succ h2).raise hpos (by decide)
    have hp := BitWork.scan_le ((Within.linear h2).raise hpos (by decide : 1 ≤ 8)) hc hk
    rw [← pow_mul] at hp
    exact hp
  exact ⟨hk, hdeg, hbits, hscan.add ((hdeg.succ h2).mul (hbits.add (Within.linear h2) h2)) h2⟩

private theorem arrange_le {q u prev s n raw E K : ℕ} (hq : 4 ≤ q)
    (hu : u ≤ q) (hp : prev ≤ q) (hs : Within q 2 s) (hn : n ≤ q)
    (hr : Within q 4 raw) (he : Within q 3 E) (hk : Within q 8 K) :
    Within q 142 (arrange (slots u prev s n raw E) K) := by
  have h2 : 2 ≤ q := by omega
  have pp := (((Within.linear hq).add ((Within.linear hp).mul (Within.linear hu)) h2).add hs h2)
  let N := slots u prev s n raw E
  have hN : Within q 8 N :=
    (pp.add ((Within.linear h2).mul (hr.add (Within.linear hn) h2)) h2).add he h2
  have hs' : Within q 9 (N+K) := hN.add hk h2
  have hw : Within q 126 (BitWork.word (N+K)) := by
    have hp' := BitWork.word_le ((Within.linear h2).raise (by omega) (by decide : 1 ≤ 9)) hs'
    rw [← pow_mul] at hp'
    exact hp'
  exact (hN.pow 2).mul hw

private theorem list_sum {α : Type} {q c e : ℕ} (f : α → ℕ) (l : List α)
    (hl : Within q c l.length) (hf : ∀ x ∈ l, Within q e (f x)) :
    Within q (c+e) (l.map f).sum := by
  have H : (l.map f).sum ≤ l.length * q^e := by
    clear hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simpa [Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add (hf x (by simp)) (ih (fun y hy => hf y (by simp [hy])))
  exact (hl.mul (show Within q e (q^e) from le_rfl)).smaller H

variable {data : Layers.Input U S T} {B : ℕ} {a : U → S → Polynomial ℤ} {t : U → T → Polynomial ℤ}
variable {m b j : ℕ}

omit [LinearOrder S] [LinearOrder T] in
theorem rows_le (hm : 0 < m) (hs : Fintype.card S = 2*m) (ht : Fintype.card T = 2*m)
    (hj : j ≤ b) : Fintype.card (Shadow.Row S T j) ≤ Dimension.d m b := by
  rw [Shadow.row_count, hs, ht, ← pow_two]
  exact Dimension.mono hm hj

theorem layer_card (h : Layers.Bounds data B a t) (hm : 0 < m)
    (hs : Fintype.card S = 2*m) (ht : Fintype.card T = 2*m) (hj : j ≤ b) :
    (Layers.layer data j).card ≤ Dimension.d m b := by
  rw [Layers.layer_eq h]
  exact (Shadow.layer_spec _ _ _ _ j).1.trans (rows_le hm hs ht hj)

/-- Every entry rebuilds the coefficient table for its column and
looks up one row. There is no assumption of a cross-entry cache. -/
def step (w B : ℕ) (data : Layers.Input U S T) (j : ℕ) : ℕ :=
  let prev := Layers.layer data j
  let s := Shadow.extend prev
  let i := j+1
  let K := key w (Fintype.card U) i
  let n := (Scan.rows S T i).card
  let D := Coefficients.deg data.degree i
  let C := Coefficients.bits (Fintype.card S) (Fintype.card T) data.degree B i
  let l := (Scan.scan U S T).entries i s
  let N := slots (Fintype.card U) prev.card s.card n (Coefficients.scans S T i) l.length
  let cells := l.map (fun e =>
    CoeffCost.work w data.degree B data.left data.right i (e.1.sort (· ≤ ·)) + lookup n K D C)
  arrange N K + cells.sum + 4096 * Bareiss.Cost.run K n D C l (Layers.cell data i)

set_option exponentiation.threshold 347 in
theorem step_bound (w : ℕ) (h : Layers.Bounds data B a t) (hm : 0 < m)
    (hs : Fintype.card S = 2*m) (ht : Fintype.card T = 2*m) (hj : j < b) :
    Within (base w m b B data) 343 (step w B data j) := by
  let q := base w m b B data
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  let u := Fintype.card U
  let prev := Layers.layer data j
  let s := Shadow.extend prev
  let i := j+1
  let K := key w u i
  let n := (Scan.rows S T i).card
  let D := Coefficients.deg data.degree i
  let C := Coefficients.bits (Fintype.card S) (Fintype.card T) data.degree B i
  let l := (Scan.scan U S T).entries i s
  let N := slots u prev.card s.card n (Coefficients.scans S T i) l.length
  have hbase : q = 4+u+2*m+b+Dimension.d m b+data.degree+B+w := rfl
  have h4 : 4 ≤ q := by omega
  have h2 : 2 ≤ q := by omega
  have hpos : 0 < q := by omega
  have hi : i ≤ b := hj
  have hn : n = Fintype.card (Shadow.Row S T i) := by simp [n, Scan.rows_eq_univ]
  have hrows : n ≤ Dimension.d m b := hn.le.trans (rows_le hm hs ht hi)
  have hn' : n ≤ q := by omega
  have hu : u ≤ q := by omega
  have hp : prev.card ≤ q := (layer_card h hm hs ht hj.le).trans (by omega)
  have hs' : Within q 2 s.card :=
    ((Within.linear hp).mul (Within.linear hu)).smaller (Shadow.extend_card prev)
  have hl : Within q 3 l.length := by
    rw [show l.length = s.card*n by rw [hn]; exact (Scan.scan U S T).length _ _]
    exact hs'.mul (Within.linear hn')
  have hraw : Within q 4 (Coefficients.scans S T i) := by
    have size := Scan.row_candidates_total S T i
    rw [← hn] at size
    have hl' := (Within.linear (show Fintype.card S ≤ q by omega)).add
      (Within.linear (show Fintype.card T ≤ q by omega)) h2
    exact ((Within.linear (show i ≤ q by omega)).mul ((Within.linear hn').mul hl')).smaller size
  have params : Within q 8 K ∧ Within q 3 D ∧ Within q 6 C ∧ Within q 129 (lookup n K D C) :=
    prices h4 (by omega) (by omega) (by omega) (by omega) (by omega) hn'
  obtain ⟨hk, hd, hc, hlook⟩ := params
  have harr : Within q 142 (arrange N K) := arrange_le h4 hu hp hs' hn' hraw hl hk
  have heval (ys : List U) : Within q 124 (CoeffCost.work w data.degree B data.left data.right i ys) := by
    have eqn := CoeffCost.work_le w data.degree B data.left data.right i ys
    have ht' : Within q 2
        (2 + Fintype.card U + Fintype.card S + Fintype.card T + i + data.degree + B +
          Fintype.card (Shadow.Row S T i) + w) :=
      ((Within.linear (show q ≤ q from le_rfl)).add (Within.linear le_rfl) h2).smaller (by
        change 2+u+_+_+_+_+_+_+_ ≤ q+q; omega)
    exact (ht'.pow 62).smaller eqn
  have cells : Within q 133 (l.map (fun e =>
      CoeffCost.work w data.degree B data.left data.right i (e.1.sort (· ≤ ·)) + lookup n K D C)).sum :=
    list_sum (e := 130) _ _ hl fun e _ => (heval _).add hlook h2
  have elim : Within q 336 (Bareiss.Cost.run K n D C l (Layers.cell data i)) := by
    have elim' := Bareiss.Cost.run_bound (q := q^8) K toRatFunc_injective atZero_compare_lt
      hn (Layers.rectangle i s)
      (fun e _ => Coefficients.coeff_small a t h.left h.right i (e.1.sort (· ≤ ·)) e.2)
      (fun e _ => Layers.cell_rep h i e.1 e.2)
      ((Within.linear h4).raise hpos (by decide)) hk (hl.raise hpos (by decide))
      ((Within.linear hn').raise hpos (by decide)) (hd.raise hpos (by decide)) (hc.raise hpos (by decide))
    rw [← pow_mul] at elim'
    exact elim'
  have factor : Within q 6 4096 := (Within.linear h4).pow 6
  exact (harr.add cells h2).add (factor.mul elim) h2

/-- Calling `Layers.layer j` builds each earlier level once. -/
def layer (w B : ℕ) (data : Layers.Input U S T) (j : ℕ) :=
  1 + ∑ i ∈ Finset.range j, step w B data i

theorem layer_bound (w : ℕ) (h : Layers.Bounds data B a t) (hm : 0 < m)
    (hs : Fintype.card S = 2*m) (ht : Fintype.card T = 2*m) (hj : j ≤ b) :
    Within (base w m b B data) 345 (layer w B data j) := by
  let q := base w m b B data
  have h2 : 2 ≤ q := by unfold q base; omega
  have hlen : Within q 1 (Finset.range j).card := Within.linear (by rw [Finset.card_range]; unfold q base; omega)
  have hh := hlen.sum (f := step w B data) fun i hi =>
    step_bound w h hm hs ht ((Finset.mem_range.mp hi).trans_le hj)
  exact (Within.linear (show 1 ≤ q by omega)).add hh h2

/-- Rebuild the lower levels separately. Include both uses of the top
level in the probe and region expressions of `Regions.build`. -/
def work (w B : ℕ) (data : Layers.Input U S T) (b : ℕ) :=
  (∑ j ∈ Finset.range b, layer w B data j) + 2 * layer w B data b

set_option exponentiation.threshold 347 in
theorem work_le (w : ℕ) (h : Layers.Bounds data B a t) (hm : 0 < m)
    (hs : Fintype.card S = 2*m) (ht : Fintype.card T = 2*m) (b : ℕ) :
    work w B data b ≤ (base w m b B data)^347 := by
  let q := base w m b B data
  have h2 : 2 ≤ q := by unfold q base; omega
  have hlen : Within q 1 (Finset.range b).card := Within.linear (by rw [Finset.card_range]; unfold q base; omega)
  have hh := hlen.sum (f := layer w B data) fun j hj =>
    layer_bound w h hm hs ht (Finset.mem_range.mp hj).le
  exact hh.add ((Within.linear h2).mul (layer_bound w h hm hs ht le_rfl)) h2

end OCT.LayerCost
