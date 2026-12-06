import OCT.Edge
import OCT.BitWork
import OCT.Rates

/-!
# Preserving the OCT time bounds under edge subdivision (§10)

The interface uses numbered vertices and an explicit table of edge
endpoints. I dominates the numbers of vertices and edges and the bit
length of k. The OCT input is a dense Boolean adjacency table in
lexicographic vertex order with two integer headers. The fee passed
to ofResult belongs to the vertex algorithm on this table. The lift
incurs that fee at most once. The accounting is for materialized
tables, including the returned transversal and coloring.
-/

namespace OCT.EdgeCost

open Edge

variable {V E : Type} [Fintype V] [Fintype E]

abbrev target (I : ℕ) := (I+2)^8

/-- Explicit size of the fixed-width unsigned headers. -/
def header (I : ℕ) := (I+2)^2

@[instance_reducible] def order [LinearOrder V] [LinearOrder E] (k : ℕ) :
    LinearOrder (Vertex V E k) :=
  inferInstanceAs (LinearOrder ((V ×ₗ Fin (k+1)) ⊕ₗ (E ×ₗ Bool)))

private def labels (α : Type) [Fintype α] [LinearOrder α] :=
  (Finset.univ : Finset α).sort (· ≤ ·)

def pairs [LinearOrder V] [LinearOrder E] (k : ℕ) : List (Vertex V E k × Vertex V E k) :=
  letI := order (V := V) (E := E) k
  let vs := labels (Vertex V E k)
  vs ×ˢ vs

def bitmap [LinearOrder V] [LinearOrder E] (g : E → Bool → V) (k : ℕ) : List Bool :=
  (pairs k).map (fun p => decide ((graph g k).Adj p.1 p.2))

theorem bitmap_length [LinearOrder V] [LinearOrder E] (g : E → Bool → V) (k : ℕ) :
    (bitmap g k).length = (Fintype.card (Vertex V E k))^2 := by
  simp [bitmap, pairs, labels, List.length_product, pow_two]

theorem bitmap_spec [LinearOrder V] [LinearOrder E] (g : E → Bool → V) (k : ℕ)
    (u v : Vertex V E k) :
    ∃ i : ℕ, (pairs (V := V) (E := E) k)[i]? = some (u,v) ∧ (bitmap g k)[i]? = some (decide ((graph g k).Adj u v)) := by
  have h : (u,v) ∈ pairs k := by simp [pairs, labels]
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨i, hi, by simp [bitmap, hi]⟩

private theorem target_large (I : ℕ) : 256 ≤ target I :=
  Nat.pow_le_pow_left (show 2 ≤ I+2 by omega) 8

theorem graph_size {I k : ℕ} (hv : Fintype.card V ≤ I) (he : Fintype.card E ≤ I)
    (hk : k < Fintype.card E) :
    Fintype.card (Vertex V E k) ≤ header I ∧ Fintype.card (Link E k) ≤ (I+2)^3 := by
  obtain ⟨ha, hb⟩ := Edge.size_bound (V := V) k hk
  constructor
  · calc
      _ ≤ _ := ha
      _ ≤ I*I + I*2 := by gcongr
      _ ≤ header I := by unfold header; ring_nf; omega
  · calc
      _ ≤ _ := hb
      _ ≤ I * (2*I+1) := by gcongr
      _ ≤ (I+2)^3 := by ring_nf; omega

theorem encoded_size [LinearOrder V] [LinearOrder E] (g : E → Bool → V)
    {I k : ℕ} (hv : Fintype.card V ≤ I) (he : Fintype.card E ≤ I)
    (hk : k < Fintype.card E) :
    k < 2^header I ∧ Fintype.card (Vertex V E k) < 2^header I ∧
      2*header I + (bitmap g k).length ≤ target I := by
  have hh := (graph_size hv he hk).1
  refine ⟨(hk.trans_le he).trans_le ?_, hh.trans_lt Nat.lt_two_pow_self, ?_⟩
  · have : I ≤ header I := by unfold header; ring_nf; omega
    exact this.trans Nat.lt_two_pow_self.le
  rw [bitmap_length]
  calc
    _ ≤ 2*header I + (header I)^2 := by gcongr
    _ ≤ target I := by unfold target header; ring_nf; omega

/-- One elementary pass may use a full scan of the largest table.
The word size covers table offsets, counters and the binary budget. -/
def unit (I : ℕ) := BitWork.scan (target I) (target I)

theorem width_ok {I k : ℕ} (hk : k < 2^I) :
    k < 2^target I ∧ target I < 2^target I := by
  have h : I ≤ target I := by unfold target; ring_nf; omega
  exact ⟨hk.trans_le (Nat.pow_le_pow_right (by decide) h), Nat.lt_two_pow_self⟩

/-- Scan the input labels and both endpoint fields, count edges, test
k and allow returning every edge and a constant coloring. -/
def setup (n m : ℕ) := 4*(n+m+1)

/-- Materialize the links and order the vertex list. For every ordered
pair and link allow two endpoint lookups, comparisons of the tags,
indices and copy numbers in both orientations, and loop control.
Allow the full scan even when the first link already matches. -/
def build (N L : ℕ) := 8*(N+1)^2 + 8*(L+1) + N^2 * (32*L+4)

/-- For every edge check both private vertices against the deletion
table. For each copy test survival and retain the minimum index. Read
the color once per original vertex and materialize both output tables. -/
def recover (n m k : ℕ) := 8*(m+1) + n * (8*(k+1) + 4)

def overhead (V E : Type) [Fintype V] [Fintype E] (I k : ℕ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let extra := if k < m then
    build (n*(k+1)+2*m) (m*(2*(k+1)+1)) + recover n m k else 0
  (setup n m + extra) * unit I

private theorem rounds {p n m k N L : ℕ} (hp : 256 ≤ p)
    (hn : n ≤ p) (hm : m ≤ p) (hk : k ≤ p) (hN : N ≤ p) (hL : L ≤ p) :
    setup n m + (build N L + recover n m k) ≤ p^5 := by
  calc
    _ ≤ setup p p + (build p p + recover p p p) := by unfold setup build recover; gcongr
    _ ≤ p^5 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
      unfold setup build recover
      ring_nf
      omega

theorem overhead_le {I k : ℕ} (hv : Fintype.card V ≤ I) (he : Fintype.card E ≤ I) :
    overhead V E I k ≤ (I+2)^168 := by
  let p := target I
  have h : 256 ≤ p := target_large I
  have hI : I ≤ p := by unfold p target; ring_nf; omega
  have hu : unit I ≤ p^16 := BitWork.scan_le (by omega) le_rfl le_rfl
  have hv' := hv.trans hI
  have he' := he.trans hI
  unfold overhead
  dsimp only
  rw [show (I+2)^168 = p^5 * p^16 by unfold p target; rw [← pow_add, ← pow_mul]]
  apply Nat.mul_le_mul _ hu
  split
  · rename_i hk
    obtain ⟨hN, hL⟩ := graph_size hv he hk
    have hN' := hN.trans (show header I ≤ p from Nat.pow_le_pow_right (by omega) (by decide))
    have hL' := hL.trans (show (I+2)^3 ≤ p from Nat.pow_le_pow_right (by omega) (by decide))
    rw [vertex_count, Nat.mul_comm (Fintype.card E) 2] at hN'
    rw [link_count] at hL'
    exact rounds h hv' he' (hk.le.trans he') hN' hL'
  · have := rounds h hv' he' (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    omega

structure Answer {α : Type} (ok : α → Prop) where
  found : Option α
  sound : ∀ a, found = some a → ok a
  complete : found = none → ¬ ∃ a, ok a
  work : ℕ

def ofResult {G : SimpleGraph V} {k n : ℕ} (r : Iterative.Result G Finset.univ k n)
    (fee : ℕ) : Answer (Iterative.Valid G Finset.univ k) :=
  ⟨r.found, r.sound, r.complete, fee⟩

variable [DecidableEq V] [DecidableEq E]

def lift (I : ℕ) (g : E → Bool → V) (k : ℕ)
    (vertex : k < Fintype.card E → Answer (Iterative.Valid (graph g k) Finset.univ k)) :
    Answer (Valid g k) := by
  if h : k < Fintype.card E then
    let r := vertex h
    refine ⟨r.found.map decode, ?_, ?_, overhead V E I k + r.work⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact decode_valid (r.sound b hb)
    · intro ha hyes
      exact r.complete (Option.map_eq_none_iff.mp ha) ((edge_iff_vertex g k).1 hyes)
  else
    exact ⟨some (Finset.univ, fun _ => false), by simp [delete_all g k (by omega)], by simp,
      overhead V E I k⟩

private theorem combine {I c : ℕ} {f : ℝ} (hf : 0 ≤ f) :
    (I+2 : ℝ)^168 + (target I+2 : ℝ)^c * (2 : ℝ)^f ≤
      (I+2 : ℝ)^(200+9*c) * (2 : ℝ)^f := by
  let q : ℝ := I + 2
  have hq : 2 ≤ q := by unfold q; linarith [Nat.cast_nonneg (α := ℝ) I]
  have h₁ : 1 ≤ q := by linarith
  have he : 1 ≤ (2 : ℝ)^f := Real.one_le_rpow (by norm_num) hf
  have hj : (target I+2 : ℝ) ≤ q^9 := by
    have hh : (2 : ℝ) ≤ q^8 := hq.trans (by simpa using pow_le_pow_right₀ h₁ (show 1 ≤ 8 by decide))
    simp only [target, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    change q^8 + 2 ≤ q^9
    rw [show q^9 = q^8*q by ring]
    nlinarith
  let p := q^(199+9*c)
  have hu : q^168 ≤ p := pow_le_pow_right₀ h₁ (by omega)
  have hv : (target I+2 : ℝ)^c ≤ p := by
    calc
      _ ≤ (q^9)^c := pow_le_pow_left₀ (by positivity) hj _
      _ = q^(9*c) := (pow_mul ..).symm
      _ ≤ p := pow_le_pow_right₀ h₁ (by omega)
  have hp : 0 ≤ p := by unfold p; positivity
  calc
    _ ≤ p * (2 : ℝ)^f + p * (2 : ℝ)^f := add_le_add
      (hu.trans (le_mul_of_one_le_right hp he)) (mul_le_mul_of_nonneg_right hv (by positivity))
    _ = (p * 2) * (2 : ℝ)^f := by ring
    _ ≤ (p * q) * (2 : ℝ)^f := by gcongr
    _ = _ := by unfold p q; rw [← pow_succ, show 199 + 9*c + 1 = 200 + 9*c by omega]

/-- The exponent is unchanged at every k. A fee is required only in
the nontrivial branch. -/
theorem lift_bound {I k c : ℕ} {g : E → Bool → V} {f : ℝ}
    {vertex : k < Fintype.card E → Answer (Iterative.Valid (graph g k) Finset.univ k)}
    (hv : Fintype.card V ≤ I) (he : Fintype.card E ≤ I) (hk : k < 2^I) (hf : 0 ≤ f)
    (hvtx : ∀ h, ((vertex h).work : ℝ) ≤ (target I+2 : ℝ)^c * (2 : ℝ)^f) :
    ((lift I g k vertex).work : ℝ) ≤ (I+2 : ℝ)^(200+9*c) * (2 : ℝ)^f := by
  have hh : (overhead V E I k : ℝ) ≤ (I+2 : ℝ)^168 := by
    exact_mod_cast overhead_le (k := k) hv he
  have _ := width_ok hk
  apply le_trans _ (combine hf)
  unfold lift
  split
  · rename_i h
    simpa only [Nat.cast_add] using add_le_add hh (hvtx h)
  · exact hh.trans (le_add_of_nonneg_right (by positivity))



open Filter Asymptotics

/-- Uniform family of calls for one pair of label types. The polynomial
exponent in the conclusion is independent of the types and inputs. -/
abbrev Oracle (V E : Type) [Fintype V] [Fintype E] :=
  (I k : ℕ) → (g : E → Bool → V) → k < Fintype.card E →
    Answer (Iterative.Valid (graph g k) Finset.univ k)

def VertexBudget (s : Oracle V E) (c : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ (I k : ℕ) (g : E → Bool → V), Fintype.card V ≤ I → Fintype.card E ≤ I → k < 2^I →
    ∀ h, ((s I k g h).work : ℝ) ≤ (target I+2 : ℝ)^c * (2 : ℝ)^f k

def EdgeBudget (s : Oracle V E) (c : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ (I k : ℕ) (g : E → Bool → V), Fintype.card V ≤ I → Fintype.card E ≤ I → k < 2^I →
    ((lift I g k (s I k g)).work : ℝ) ≤ (I+2 : ℝ)^c * (2 : ℝ)^f k

theorem preserve {s : Oracle V E} {c : ℕ} {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hs : VertexBudget s c f) : EdgeBudget s (200+9*c) f :=
  fun I k g hV hE hk => lift_bound hV hE hk (hf k) (hs I k g hV hE hk)

theorem qualitative {s : Oracle V E} {c : ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hr : Tendsto (fun k => f k / k) atTop (nhds 0)) (hs : VertexBudget s c f) :
    ∃ e : ℕ → ℝ, Tendsto (fun k => e k / k) atTop (nhds 0) ∧ EdgeBudget s (200+9*c) e :=
  ⟨f, hr, preserve hf hs⟩

theorem quantitative {s : Oracle V E} {c : ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hr : f =O[atTop] Rates.octRate) (hs : VertexBudget s c f) :
    ∃ e : ℕ → ℝ, e =O[atTop] Rates.octRate ∧ EdgeBudget s (200+9*c) e :=
  ⟨f, hr, preserve hf hs⟩

end OCT.EdgeCost
