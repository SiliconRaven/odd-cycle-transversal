import OCT.TapeAdaptive
import OCT.TapeEdgeModel
import OCT.TapeLookup

/-! The external input has linear overhead. Positive certificates can
be read back as unique deletion sets on the given numbered graph. -/
namespace OCT.Tape
open Stack

theorem input_length_lower {n : ℕ} (x : GraphInput n) (k : ℕ) :
    inputSize n k ≤ (input x k).length := by
  have hk : Nat.log 2 k ≤ k.bits.length := by
    by_cases h : k = 0
    · simp [h]
    · have := value_lt k.bits
      rw [value_bits] at this
      exact (Nat.log_lt_of_lt_pow h this).le
  simp only [input, inputSize, pack_length, length_matrix, enc, unary,
    List.length_replicate, List.length_cons, Int.natAbs_natCast]
  omega

theorem input_injective :
    Function.Injective (fun z : Σ n, GraphInput n × ℕ => input z.2.1 z.2.2) := by
  rintro ⟨n,x,k⟩ ⟨m,y,l⟩ eq
  obtain ⟨graphs,budgets⟩ := pack_inj eq
  obtain ⟨dims,tables⟩ := pack_inj graphs
  have nm : n = m := by simpa [unary] using congrArg List.length dims
  subst m
  have kl : k = l := Int.natCast_inj.mp (enc_injective budgets)
  subst l
  have same : x.edges = y.edges := by
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    let u : Fin n := ⟨i,hi⟩
    let v : Fin n := ⟨j,hj⟩
    have h := congrArg (fun bits : Bits => bits.getD (u.val*n+v.val) false) tables
    rw [getD_matrix, getD_matrix] at h
    exact h
  cases x; cases y; cases same; rfl

private def unpackBits : Bits → Bits × Bits
  | true :: bit :: rest => let p := unpackBits rest; (bit :: p.1, p.2)
  | false :: rest => ([],rest)
  | _ => ([],[])

private theorem unpackBits_pack (a b : Bits) : unpackBits (pack a b) = (a,b) := by
  induction a with
  | nil => rfl
  | cons bit a ih => simp only [pack_cons, unpackBits, ih]

/-- Discard the positive tag and read the deletion and color masks. -/
def vertexAnswer (n : ℕ) (out : Bits) : Iterative.Solution (Fin n) :=
  let p := unpackBits out.tail
  (Finset.univ.filter (fun v => p.1.getD v.val false), fun v => p.2.getD v.val false)

@[simp] theorem vertexAnswer_eq {n : ℕ} (a : Iterative.Solution (Fin n)) :
    vertexAnswer n (true :: pack (mask a.1) (List.ofFn a.2)) = a := by
  simp only [vertexAnswer, List.tail_cons, unpackBits_pack, mask, getD_ofFn, decide_eq_true_eq]
  simp

theorem ValidOutput.positive {n : ℕ} {x : GraphInput n} {k : ℕ} {out : Bits}
    (h : ValidOutput x k out) (hp : out.head? = some true) :
    let a := vertexAnswer n out
    Iterative.Valid x.graph Finset.univ k a ∧
      (x.graph.induce {u | u ∉ a.1}).IsBipartite ∧ out = true :: pack (mask a.1) (List.ofFn a.2) := by
  rcases h with ⟨rfl,_⟩ | ⟨a,ha,rfl⟩
  · cases hp
  · dsimp only
    rw [vertexAnswer_eq]
    obtain ⟨_,_,hb⟩ := (Iterative.valid_iff_bipartite a.1).mp ⟨a.2, ha⟩
    have eq : {u | u ∈ (Finset.univ : Finset (Fin n)) ∧ u ∉ a.1} = {u | u ∉ a.1} := by ext; simp
    rw [eq] at hb
    exact ⟨ha,hb,rfl⟩

/-- Read each original edge once in canonical endpoint order. -/
def edgeAnswer {n : ℕ} (x : GraphInput n) (out : Bits) : Finset x.graph.edgeSet :=
  Finset.univ.filter fun e =>
    out.tail.getD ((EdgeTheorem.endpoint x.graph e false).val*n +
      (EdgeTheorem.endpoint x.graph e true).val) false

@[simp] theorem edgeAnswer_eq {n : ℕ} (x : GraphInput n) (D : Finset x.graph.edgeSet) :
    edgeAnswer x (true :: edgeMask x D) = D := by
  ext e
  simp only [edgeAnswer, List.tail_cons, edgeMask, Finset.mem_filter, Finset.mem_univ, true_and,
    getD_matrix, decide_eq_true_eq, EdgeTheorem.endpoint_spec]
  simp

theorem EdgeValidOutput.positive {n : ℕ} {x : GraphInput n} {k : ℕ} {out : Bits}
    (h : EdgeValidOutput x k out) (hp : out.head? = some true) :
    let D := edgeAnswer x out
    D.card ≤ k ∧ (x.graph.deleteEdges (EdgeTheorem.removed _ D)).IsBipartite ∧
      out = true :: edgeMask x D := by
  rcases h with ⟨rfl,_⟩ | ⟨D,hk,hb,rfl⟩
  · cases hp
  · dsimp only
    rw [edgeAnswer_eq]
    exact ⟨hk,hb,rfl⟩

theorem EdgeValidOutput.negative {n : ℕ} {x : GraphInput n} {k : ℕ} {out : Bits}
    (h : EdgeValidOutput x k out) :
    out = [false] ↔ ¬ ∃ D : Finset x.graph.edgeSet, D.card ≤ k ∧
      (x.graph.deleteEdges (EdgeTheorem.removed _ D)).IsBipartite := by
  rcases h with ⟨e,no⟩ | ⟨D,hk,hb,e⟩
  · exact ⟨fun _ => no, fun _ => e⟩
  · exact ⟨fun hf => by simp [e] at hf, fun no => (no ⟨D,hk,hb⟩).elim⟩

end OCT.Tape
