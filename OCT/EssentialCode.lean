import OCT.Essential
import OCT.TapeSAT
import OCT.TapeMasks

/-! Read a cut-cover machine input as a row-major bit table and two masks. -/
namespace OCT.Essential

open Stack

structure Input where
  n : ℕ
  E : Closure.Table n
  S : Finset (Fin n)
  T : Finset (Fin n)

def Input.code (d : Input) : Bits :=
  pack (matrix (Closure.read d.E)) (pack (mask d.S) (mask d.T))

def Shortlist.Poly (f : Shortlist) : Prop :=
  Stack.Poly Input.code fun d => mask (f d.E d.S d.T)

def Input.external (d : Input) := OracleMachine.coverInput d.n d.E d.S d.T

variable {X : Type} {src a b : X → Bits}

private theorem suffix (h : Poly src (fun x => a x ++ b x))
    (len : Poly src (fun x => unary (a x).length)) : Poly src b := by
  simpa only [List.drop_left] using h.drop len

private theorem initial (h : Poly src (fun x => a x ++ b x))
    (len : Poly src (fun x => unary (a x).length)) : Poly src a := by
  have tail := suffix h len
  simpa only [List.reverse_append, ← List.length_reverse (as := b _),
    List.drop_left, List.reverse_reverse] using (h.reverse.drop tail.length).reverse

private def Input.items (d : Input) := OracleMachine.rows d.E ++ [mask d.S,mask d.T]

private theorem Input.width (d : Input) (r : Bits) (h : r ∈ d.items) : r.length = d.n := by
  simp only [items, OracleMachine.rows, List.mem_append, List.mem_ofFn, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨i,rfl⟩ | rfl | rfl <;> simp

private theorem items_length (n : ℕ) (l : List Bits) (h : ∀ r ∈ l, r.length = n) :
    (l.flatMap OracleMachine.bits).length = l.length*(n+1+n) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr := h r (by simp)
    have hl := ih (fun s hs => h s (by simp [hs]))
    simp only [List.flatMap_cons, List.length_cons, List.length_append, hl, OracleMachine.bits,
      OracleMachine.unary, List.length_replicate, List.length_nil, hr, Nat.succ_mul]
    omega

private theorem read_item {d : X → Input} {i : X → ℕ} (hi : ∀ x, i x < (d x).items.length)
    (input : Poly src (fun x => (d x).external)) (num : Poly src (fun x => unary (i x))) :
    Poly src (fun x => (d x).items[i x]'(hi x)) := by
  let n := fun x => (d x).n
  let head := fun x => OracleMachine.unary (n x)
  let pre := fun x => ((d x).items.take (i x)).flatMap OracleMachine.bits
  let item := fun x => (d x).items[i x]'(hi x)
  let rest := fun x => ((d x).items.drop (i x+1)).flatMap OracleMachine.bits
  have hn : Poly src (fun x => unary (n x)) := TapeSAT.read_header input
  have width (x) : (item x).length = n x := (d x).width _ (List.getElem_mem (hi x))
  have split : Poly src (fun x =>
      (head x ++ head x ++ pre x ++ head x) ++ (item x ++ rest x)) := by
    apply input.congr (fun _ => rfl)
    intro x
    have eq : (d x).items.flatMap OracleMachine.bits =
        pre x ++ (head x ++ item x) ++ rest x := by
      conv_lhs => rw [← List.take_append_drop (i x) (d x).items, List.drop_eq_getElem_cons (hi x)]
      simp only [List.flatMap_append, List.flatMap_cons, OracleMachine.bits, List.append_assoc]
      rw [show ((d x).items[i x]'(hi x)).length = n x from width x]
    calc
      _ = head x ++ head x ++ (d x).items.flatMap OracleMachine.bits := by
        simp [head, n, Input.external, Input.items, OracleMachine.coverInput, OracleMachine.seq,
          OracleMachine.rows, OracleMachine.mask, mask, List.append_assoc]
      _ = _ := by rw [eq]; simp only [List.append_assoc]
  have len : Poly src (fun x => unary (head x ++ head x ++ pre x ++ head x).length) := by
    apply (((hn.succ.add hn.succ).add (num.mul (hn.succ.add hn))).add hn.succ).congr (fun _ => rfl)
    intro x
    have lp := items_length (n x) ((d x).items.take (i x))
      (fun r hr => (d x).width r (List.mem_of_mem_take hr))
    simp only [List.length_take, min_eq_left (hi x).le] at lp
    simp only [List.length_append, head, OracleMachine.unary, List.length_replicate,
      List.length_singleton, pre, lp]
  exact initial (suffix split len) (hn.congr (fun _ => rfl) (fun x => congrArg unary (width x).symm))

theorem Input.decode : Poly Input.external Input.code := by
  have h := Poly.refl Input.external
  have hn : Poly Input.external (fun d => unary d.n) := TapeSAT.read_header h
  have rs : Poly Input.external (fun d => matrix (Closure.read d.E)) := by
    apply hn.flatten
    have ok (z : Index Input.n) : z.2.val < z.1.items.length := by
      simp [Input.items, OracleMachine.rows]; omega
    refine (read_item ok h.underIndex Poly.index).congr (fun _ => rfl) (fun z => ?_)
    simp [Input.items, OracleMachine.rows, z.2.isLt]
  have hs : Poly Input.external (fun d => mask d.S) := by
    have ok (d : Input) : d.n < d.items.length := by simp [Input.items, OracleMachine.rows]
    refine (read_item ok h hn).congr (fun _ => rfl) (fun d => ?_)
    simp [Input.items, OracleMachine.rows]
  have ht : Poly Input.external (fun d => mask d.T) := by
    have ok (d : Input) : d.n+1 < d.items.length := by simp [Input.items, OracleMachine.rows]
    refine (read_item ok h hn.succ).congr (fun _ => rfl) (fun d => ?_)
    simp [Input.items, OracleMachine.rows]
  exact rs.pair (hs.pair ht)

end OCT.Essential
