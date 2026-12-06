import OCT.TapeTrial
import OCT.TapeIsolation
import OCT.TapeSigned
import OCT.TapeWhile

/-! Uniform restart schedule. The machine receives only the graph and
budget. A successful deadline is used in the proof of its halting time. -/
namespace OCT.Tape
open Stack

def input {n : ℕ} (x : GraphInput n) (k : ℕ) : Bits :=
  pack (pack (unary n) (matrix (Closure.read x.edges))) (enc (k : ℤ))

def ValidOutput {n : ℕ} (x : GraphInput n) (k : ℕ) (out : Bits) : Prop :=
  (out = [false] ∧ ¬ ∃ a, Iterative.Valid x.graph Finset.univ k a) ∨
    ∃ a, Iterative.Valid x.graph Finset.univ k a ∧
      out = true :: pack (mask a.1) (List.ofFn a.2)

theorem ValidOutput.negative {n : ℕ} {x : GraphInput n} {k : ℕ} {out : Bits}
    (h : ValidOutput x k out) :
    out = [false] ↔ ¬ ∃ D : Finset (Fin n), D.card ≤ k ∧
      (x.graph.induce {u | u ∉ D}).IsBipartite := by
  have eq : (∃ a, Iterative.Valid x.graph Finset.univ k a) ↔
      ∃ D : Finset (Fin n), D.card ≤ k ∧ (x.graph.induce {u | u ∉ D}).IsBipartite := by
    simp only [Prod.exists, Iterative.valid_iff_bipartite, Finset.subset_univ, true_and]
    refine exists_congr fun D => ?_
    have e : {u | u ∈ (Finset.univ : Finset (Fin n)) ∧ u ∉ D} = {u | u ∉ D} := by ext; simp
    rw [e]
  rw [← eq]
  rcases h with ⟨e, no⟩ | ⟨a, ok, e⟩
  · exact ⟨fun _ => no, fun _ => e⟩
  · exact ⟨fun hf => by simp [e] at hf, fun no => (no ⟨a, ok⟩).elim⟩

theorem input_length {n : ℕ} (x : GraphInput n) (k : ℕ) :
    (input x k).length ≤ 4 * inputSize n k := by
  have h : |(k : ℤ)| ≤ 2^(Nat.log 2 k + 1) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hk := enc_length h
  simp only [input, inputSize, pack_length, length_matrix, unary, List.length_replicate]
  omega

private structure Request where
  n : ℕ
  graph : GraphInput n
  k : ℕ

private def code (x : Request) := input x.graph x.k
private def period (k : ℕ) := Nat.log 2 (k+1)+1

private def batch (x : Request) (j : ℕ) : Batch where
  n := x.n
  graph := x.graph
  k := x.k
  i := j % period x.k
  t := j / period x.k + 1
  scheduled := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

private def deleted (n : ℕ) : Bits := true :: pack (unary n) (List.replicate n false)

variable (run : (x : Batch) → Reply x)

private def trial (x : Request) (j : ℕ) : Bits :=
  if x.k < x.n then reply (run (batch x j)) else deleted x.n

private def tick (z : Request × ℕ) := pack (code z.1) (unary z.2)

private theorem trial_poly (hr : Poly Batch.code (fun x => reply (run x))) :
    Poly tick (fun z => trial run z.1 z.2) := by
  have src := Poly.refl tick
  have hn : Poly tick (fun z => unary z.1.n) := src.left.left.left
  have hk : Poly tick (fun z => enc (z.1.k : ℤ)) := src.left.right
  have test : Poly tick (fun z => [decide (z.1.k < z.1.n)]) := by
    simpa using hk.intLt hn.intNatCast
  apply test.branch
  · let S := {z : Request × ℕ // z.1.k < z.1.n}
    let inp := fun z : S => tick z.val
    have h := Poly.refl inp
    have k : Poly inp (fun z => unary z.val.1.k) := by
      refine (hn.reindex Subtype.val).of_lt_test (fun z : S => z.property.le) ?_
      intro Y u f j hx hj
      have bin := hx.trans (hk.reindex (fun y => (f y).val))
      simpa using hj.intNatCast.intLt bin
    have p := k.succ.log2.succ
    have i := h.right.umod p
    have t := (h.right.div p).succ
    have call : Poly inp (fun z => (batch z.val.1 z.val.2).code) :=
      h.left.left.pair (k.pair (i.pair t))
    apply (call.trans (hr.reindex (fun z : S => batch z.val.1 z.val.2))).congr (fun _ => rfl)
    exact fun z => (ite_eq_left z.property).symm
  · have del := (Poly.constant tick [true]).cons (hn.pair (Poly.replicate false hn))
    apply (del.reindex (fun z : {z : Request × ℕ // ¬ z.1.k < z.1.n} => z.val)).congr (fun _ => rfl)
    exact fun z => (ite_eq_right z.property).symm

private theorem trial_valid (sound : ∀ x, Accurate x Finset.univ (run x))
    (x : Request) (j : ℕ) (h : trial run x j ≠ []) :
    ValidOutput x.graph x.k (trial run x j) := by
  by_cases hk : x.k < x.n
  · rw [trial, ite_eq_left hk] at h ⊢
    have ok := sound (batch x j)
    cases he : run (batch x j) with
    | none => simp [he, reply] at h
    | some a =>
      cases a with
      | none => exact .inl ⟨rfl, ok.2 he⟩
      | some sol => exact .inr ⟨sol, ok.1 _ he, rfl⟩
  · rw [trial, ite_eq_right hk]
    refine .inr ⟨(Finset.univ, fun _ => false), ?_, ?_⟩
    · simp [Iterative.Valid, Nat.le_of_not_gt hk]
    · simp [deleted, mask, unary, List.ofFn_const]

variable {c e : ℕ} {f : ℕ → ℝ}

private theorem trial_hit (ready : ∀ x, Timely c e f x → run x ≠ none)
    (x : Request) (T i : ℕ)
    (h : x.n ≤ x.k ∨ (i ≤ Nat.log 2 (x.k+1) ∧ Adaptive.deadline x.k x.n c e f i ≤ T)) :
    ∃ j ≤ (inputSize x.n x.k + T + 2)^2, trial run x j ≠ [] := by
  by_cases hk : x.k < x.n
  swap
  · exact ⟨0, Nat.zero_le _, by simp [trial, hk, deleted]⟩
  obtain ⟨hi, hT⟩ := h.resolve_left (by omega)
  have hi' : i < period x.k := Nat.lt_succ_of_le hi
  have pos : 0 < period x.k := Nat.succ_pos _
  have hpos : 1 ≤ T := (le_max_left ..).trans hT
  let j := period x.k * (T-1) + i
  have hi_eq : (batch x j).i = i := by
    simp [batch, j, Nat.mod_eq_of_lt hi']
  have ht_eq : (batch x j).t = T := by
    simp [batch, j, Nat.mul_add_div pos, Nat.div_eq_of_lt hi', hpos]
  have good : Timely c e f (batch x j) := by
    rw [Timely, hi_eq, ht_eq]
    exact hT
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (ready _ good)
  refine ⟨j, ?_, by cases v <;> simp [trial, hk, hv, reply]⟩
  let q := inputSize x.n x.k + T + 2
  have hp : period x.k ≤ q := by
    have := Nat.log_le_self 2 (x.k+1)
    unfold period q inputSize
    omega
  have hj : j ≤ period x.k * T := by
    have h := Nat.add_le_add_left hi'.le (period x.k * (T-1))
    rwa [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h
  exact hj.trans (by rw [pow_two]; exact Nat.mul_le_mul hp (by omega))

open OracleMachine (Program motor step start)
open Function

/-- One finite table handles all graphs, binary budgets and successful
deadlines. No analysis parameters are supplied to that table. -/
theorem adaptive_machine (hr : Poly Batch.code (fun x => reply (run x)))
    (sound : ∀ x, Accurate x Finset.univ (run x))
    (ready : ∀ x, Timely c e f x → run x ≠ none) :
    ∃ (P : Program) (d : ℕ), ∀ n (x : GraphInput n) k T i,
      (n ≤ k ∨ (i ≤ Nat.log 2 (k+1) ∧ Adaptive.deadline k n c e f i ≤ T)) →
      ∃ s ≤ (inputSize n k + T + 2)^d, Clock.First (motor P) (start P (input x k)) s true ∧
        ValidOutput x k ((step P)^[s] (start P (input x k))).emitted := by
  obtain ⟨P, d, halt⟩ := Poly.search_machine (src := code)
    (test := fun x j => (trial run x j).reverse) (trial_poly run hr).reverse
  refine ⟨P, 4*d, fun n x k T i ht => ?_⟩
  let z := Request.mk n x k
  obtain ⟨j, hj, hj'⟩ := trial_hit run ready z T i ht
  obtain ⟨a, _, ha, s, hs, first, out⟩ := halt z j (by simpa using hj')
  rw [List.reverse_reverse] at out
  let q := inputSize n k + T + 2
  have hq : 4 ≤ q := by unfold q inputSize; omega
  have len : (code z).length ≤ q^2 := by
    rw [pow_two]
    exact (input_length x k).trans (Nat.mul_le_mul hq (by unfold q; omega))
  have total : Resources.Within q 4 ((code z).length+j+2) :=
    ((show Resources.Within q 2 _ from len).add (show Resources.Within q 2 j from hj) (by omega)).add
      (Resources.Within.linear (show 2 ≤ q by omega)) (by omega)
  refine ⟨s, hs.trans (total.pow d), first, ?_⟩
  change ValidOutput z.graph z.k ((step P)^[s] (start P (code z))).emitted
  rw [out]
  exact trial_valid run sound z a (by simpa using ha)

end OCT.Tape
