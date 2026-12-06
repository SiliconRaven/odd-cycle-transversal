import OCT.TapeWords
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! Uniform, polynomial-time materialization and lookup of bit tables. -/

namespace OCT.Stack

variable {X : Type} {src : X → Bits} {m n : X → ℕ}

/-- The machine sees the original input followed by a unary index. -/
abbrev Index (n : X → ℕ) := (x : X) × Fin (n x)

def indexed (src : X → Bits) (z : Index n) : Bits := pack (src z.1) (unary z.2.val)

/-- Row-major encoding, with no row separators. -/
def matrix {r c : ℕ} (f : Fin r → Fin c → Bool) : Bits :=
  (List.ofFn fun i => List.ofFn (f i)).flatten

private theorem matrix_ofFn {r c : ℕ} (f : Fin r → Fin c → Bool) :
    matrix f = List.ofFn (Function.uncurry f ∘ finProdFinEquiv.symm) := by
  rw [List.ofFn_mul]
  unfold matrix
  congr 2
  funext i
  congr 1
  funext j
  have e : (finProdFinEquiv (i,j)).val = i.val*c+j.val := by dsimp [finProdFinEquiv]; ac_rfl
  simp only [← e, Function.comp_apply, Fin.eta, Equiv.symm_apply_apply]
  rfl

@[simp] theorem length_matrix {r c : ℕ} (f : Fin r → Fin c → Bool) :
    (matrix f).length = r*c := by rw [matrix_ofFn, List.length_ofFn]

@[simp] theorem getD_ofFn {r : ℕ} (f : Fin r → Bool) (i : Fin r) :
    (List.ofFn f).getD i.val false = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

@[simp] theorem getD_matrix {r c : ℕ} (f : Fin r → Fin c → Bool) (i : Fin r) (j : Fin c) :
    (matrix f).getD (i.val*c+j.val) false = f i j := by
  have e : (finProdFinEquiv (i,j)).val = i.val*c+j.val := by dsimp [finProdFinEquiv]; ac_rfl
  rw [matrix_ofFn, ← e, getD_ofFn, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

private theorem length_flatten_le (xs : List Bits) (b : ℕ)
    (h : ∀ a ∈ xs, a.length ≤ b) : xs.flatten.length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have := h a (by simp)
    omega

theorem Poly.underIndex {dst : X → Bits} (h : Poly src dst) :
    Poly (indexed src) (fun z : Index n => dst z.1) :=
  (Poly.refl (indexed src)).left.trans (h.reindex Sigma.fst)

/-- A fixed program may concatenate polynomially many words if it computes
each word uniformly from the input and the word's index. -/
theorem Poly.flatten {f : (x : X) → Fin (n x) → Bits}
    (count : Poly src (fun x => unary (n x)))
    (word : Poly (indexed src) (fun z : Index n => f z.1 z.2)) :
    Poly src (fun x => (List.ofFn (f x)).flatten) := by
  let F (x : X) (k : ℕ) := ((List.ofFn (f x)).drop k).flatten
  let ix (z : LoopIndex n) : Index n := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  let input (z : LoopIndex n) := pack (indexed src (ix z)) (F z.val.1 (z.val.2+1))
  have init : Poly src (fun x => F x (n x)) :=
    (Poly.constant src []).congr (fun _ => rfl) (by
      intro x
      unfold F
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl)
  have step : Poly input (fun z => F z.val.1 z.val.2) := by
    have h := Poly.refl input
    refine ((h.left.trans (word.reindex ix)).append h.right).congr (fun _ => rfl) ?_
    intro z
    have hk : z.val.2 < (List.ofFn (f z.val.1)).length := by simpa using z.property
    simp only [F, ix, List.drop_eq_getElem_cons hk, List.flatten_cons, List.getElem_ofFn]
  obtain ⟨p, hp⟩ := ((Poly.refl src).pair count).size
  obtain ⟨d, hd⟩ := word.size
  have size (x : X) (k : ℕ) (_ : k ≤ n x) :
      (F x k).length ≤ ((src x).length+2)^(p+p*d) := by
    let b := ((src x).length+2)^p
    have hh := hp x
    simp only [pack_length, unary, List.length_replicate] at hh
    have hn : ((List.ofFn (f x)).drop k).length ≤ b := by
      simp only [List.length_drop, List.length_ofFn, b]
      omega
    rw [pow_add, pow_mul]
    apply (length_flatten_le _ (b^d) ?_).trans (Nat.mul_le_mul_right _ hn)
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop ha)
    have hi : (indexed src (⟨x, i⟩ : Index n)).length+2 ≤ b := by
      simp only [indexed, pack_length, unary, List.length_replicate, b]
      omega
    exact (Nat.le_add_right _ 2).trans ((hd ⟨x,i⟩).trans (Nat.pow_le_pow_left hi d))
  simpa only [F, List.drop_zero] using count.descend init step size

theorem Poly.tabulate {f : (x : X) → Fin (n x) → Bool}
    (count : Poly src (fun x => unary (n x)))
    (cell : Poly (indexed src) (fun z : Index n => [f z.1 z.2])) :
    Poly src (fun x => List.ofFn (f x)) := by
  have h := count.flatten (f := fun x i => [f x i]) cell
  refine h.congr (fun _ => rfl) ?_
  intro x
  rw [List.ofFn_comp' (f x) (fun b => [b])]
  exact List.flatMap_singleton' _

abbrev Index₂ (m n : X → ℕ) := Index (fun z : Index m => n z.1)

theorem Poly.matrix {f : (x : X) → Fin (m x) → Fin (n x) → Bool}
    (rows : Poly src (fun x => unary (m x))) (cols : Poly src (fun x => unary (n x)))
    (cell : Poly (indexed (indexed src)) (fun z : Index₂ m n => [f z.1.1 z.1.2 z.2])) :
    Poly src (fun x => matrix (f x)) :=
  rows.flatten (f := fun x i => List.ofFn (f x i))
    (cols.underIndex.tabulate (f := fun z : Index m => f z.1 z.2) cell)

theorem Poly.getCell {f : (x : X) → Fin (m x) → Fin (n x) → Bool}
    {i : (x : X) → Fin (m x)} {j : (x : X) → Fin (n x)}
    (a : Poly src (fun x => Stack.matrix (f x))) (cols : Poly src (fun x => unary (n x)))
    (row : Poly src (fun x => unary (i x).val)) (col : Poly src (fun x => unary (j x).val)) :
    Poly src (fun x => [f x (i x) (j x)]) := by
  simpa only [getD_matrix] using a.getD ((row.mul cols).add col)

theorem Poly.index :
    Poly (indexed src) (fun z : Index n => unary z.2.val) :=
  (Poly.refl (indexed src)).right

theorem Poly.getBit {f : (x : X) → Fin (n x) → Bool} {i : (x : X) → Fin (n x)}
    (h : Poly src (fun x => List.ofFn (f x))) (k : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => [f x (i x)]) := by
  simpa only [getD_ofFn] using h.getD k

end OCT.Stack
