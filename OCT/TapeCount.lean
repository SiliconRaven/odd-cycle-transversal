import OCT.TapeClauses
import OCT.TapeNat

/-! A counter state consists of two lists of live wires, the current low
bit, the remaining budget and the next fresh wire. Names are unary. -/

namespace OCT.Stack
open Counter

def wires : List Nat → Bits
  | [] => []
  | i::xs => pack (unary i) (wires xs)

private theorem wires_flat (xs : List Nat) :
    wires xs = xs.flatMap (fun i => pack (unary i) []) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [wires,ih,pack]

variable {X : Type} {src : X → Bits}

theorem Poly.wireList {n : X → Nat} {f : (x : X) → Fin (n x) → Nat}
    (count : Poly src (fun x => unary (n x)))
    (word : Poly (indexed src) (fun z : Index n => unary (f z.1 z.2))) :
    Poly src (fun x => wires (List.ofFn (f x))) := by
  have h := count.flatten (f := fun x i => pack (unary (f x i)) [])
    (word.pair (Poly.constant _ []))
  refine h.congr (fun _ => rfl) ?_
  intro x
  rw [List.ofFn_comp' (f x) (fun i => pack (unary i) []),wires_flat]
  rfl

private theorem emptyWires {xs : X → List Nat} (h : Poly src (fun x => wires (xs x))) :
    Poly src (fun x => [(xs x).isEmpty]) := by
  refine (h.classify Option.isNone).congr (fun _ => rfl) ?_
  intro x
  cases xs x <;> simp [wires, pack]

private theorem popWire {xs : X → List Nat} (h : Poly src (fun x => wires (xs x))) :
    Poly src (fun x => pack (unary ((xs x).headD 0)) (wires (xs x).tail)) := by
  refine ((emptyWires h).ite (Poly.constant _ (pack [] [])) h).congr (fun _ => rfl) ?_
  intro x
  cases xs x <;> rfl

abbrev CounterState := Counter.Task Nat × Nat

private def mode : Counter.Task Nat → Bool | .start .. => true | .column .. => false
private def xs : Counter.Task Nat → List Nat | .start l _ => l | .column l .. => l
private def ys : Counter.Task Nat → List Nat | .start .. => [] | .column _ l .. => l
private def low : Counter.Task Nat → Nat | .start .. => 0 | .column _ _ r _ => r
private def limit : Counter.Task Nat → Nat | .start _ k => k | .column _ _ _ k => k

def countCode (s : CounterState) := pack [mode s.1] (pack (wires (xs s.1))
  (pack (wires (ys s.1)) (pack (unary (low s.1)) (pack (unary (limit s.1)) (unary s.2)))))

def nextCount (s : CounterState) : CounterState :=
  let q := tick s.2 s.1
  (q.1,q.2.1)

def outputCount (s : CounterState) := (tick s.2 s.1).2.2

private theorem startPoly {l : X → List Nat} {k o : X → Nat}
    (hl : Poly src (fun x => wires (l x))) (hk : Poly src (fun x => unary (k x)))
    (ho : Poly src (fun x => unary (o x))) :
    Poly src (fun x => countCode (.start (l x) (k x),o x)) :=
  (Poly.constant _ [true]).pair (hl.pair
    ((Poly.constant _ []).pair ((Poly.constant _ []).pair (hk.pair ho))))

private theorem columnPoly {l m : X → List Nat} {r k o : X → Nat}
    (hl : Poly src (fun x => wires (l x))) (hm : Poly src (fun x => wires (m x)))
    (hr : Poly src (fun x => unary (r x))) (hk : Poly src (fun x => unary (k x)))
    (ho : Poly src (fun x => unary (o x))) :
    Poly src (fun x => countCode (.column (l x) (m x) (r x) (k x),o x)) :=
  (Poly.constant _ [false]).pair (hl.pair (hm.pair (hr.pair (hk.pair ho))))

theorem Poly.counterTick : Poly countCode
    (fun s => pack (countCode (nextCount s)) (cnfCode (outputCount s))) := by
  have h := Poly.refl countCode
  have hm := h.left
  have hx := h.right.left
  have hy := h.right.right.left
  have hr := h.right.right.right.left
  have hk := h.right.right.right.right.left
  have ho := h.right.right.right.right.right
  have h₀ := emptyWires hx
  have h₁ := emptyWires (popWire hx).right
  have ha := (popWire hx).left
  have hb := (popWire (popWire hx).right).left
  let emp := Poly.constant countCode (wires [])
  let nil := Poly.constant countCode (cnfCode [])
  let zero := Poly.constant countCode (unary 0)
  have done := startPoly emp zero ho
  have half := hk.div (Poly.constant _ (unary 2))
  have even : Poly countCode (fun s => [decide (limit s.1 % 2 = 0)]) := by
    refine ((half.add half).beq hk).congr (fun _ => rfl) ?_
    intro s
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_iff]
    omega
  have last := (hk.beq zero).ite (ha.unitClause (Poly.constant _ [false])) nil
  have start := h₀.ite (done.pair nil) (h₁.ite (done.pair last)
    ((columnPoly hx emp ho half ho.succ).pair (ho.unitClause even)))
  have carry : Poly countCode (fun s => wires (s.2 :: ys s.1)) := ho.pair hy
  have carry' : Poly countCode (fun s => wires ((s.2+4) :: ys s.1)) :=
    ho.succ.succ.succ.succ.pair hy
  have halfAdd := (startPoly carry hk ho.succ).pair (Poly.gate Bool.and ha hr ho)
  have fullAdd := (columnPoly (popWire (popWire hx).right).right carry'
    ho.succ.succ.succ hk ho.succ.succ.succ.succ.succ).pair (Poly.fullAdder ha hb hr ho)
  have col := h₀.ite ((startPoly hy hk ho).pair nil) (h₁.ite halfAdd fullAdd)
  refine (hm.ite start col).congr (fun _ => rfl) ?_
  rintro ⟨(⟨l,k⟩|⟨l,m,r,k⟩),o⟩ <;> rcases l with _|⟨a,_|⟨b,l⟩⟩ <;>
    first | rfl | cases k <;> rfl

private theorem growth (s : CounterState) :
    (nextCount s).2 ≤ s.2+5 ∧
      (countCode (nextCount s)).length ≤ (countCode s).length + 16*(s.2+8) := by
  rcases s with ⟨(⟨l,k⟩|⟨l,m,r,k⟩),o⟩ <;> rcases l with _|⟨a,_|⟨b,l⟩⟩ <;>
    simp only [nextCount, tick, countCode, mode, xs, ys, low, limit, wires, pack_length,
      List.length_cons, List.length_nil, unary, List.length_replicate] <;> omega

private def after (s : CounterState) : Nat → CounterState
  | 0 => s
  | t+1 => nextCount (after s t)

private theorem shift (s : CounterState) (t : Nat) :
    after s (t+1) = after (nextCount s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg nextCount ih

private theorem after_length (s : CounterState) (t N : Nat) (ht : t ≤ N) :
    (after s t).2 ≤ s.2+5*t ∧
      (countCode (after s t)).length ≤ (countCode s).length + t * (16*(s.2+5*N+8)) := by
  induction t with
  | zero => simp [after]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,d⟩ := growth (after s t)
    simp only [after]
    rw [Nat.succ_mul t]
    omega

private theorem emit_rows (s : CounterState) (t : Nat) :
    emit t s.2 s.1 = (List.ofFn (fun i : Fin t => outputCount (after s i.val))).flatten := by
  induction t generalizing s with
  | zero => simp [emit]
  | succ t ih =>
    change outputCount s ++ emit t (nextCount s).2 (nextCount s).1 = _
    rw [ih, List.ofFn_succ, List.flatten_cons]
    simp only [Fin.val_zero, Fin.val_succ, shift, after]

private theorem polyAfter {s : X → CounterState} {n : X → Nat}
    (start : Poly src (fun x => countCode (s x))) (count : Poly src (fun x => unary (n x))) :
    Poly src (fun x => countCode (after (s x) (n x))) := by
  let c (a : Nat) := Poly.constant src (unary a)
  have name := start.right.right.right.right.right
  have cap := start.length.add (count.mul ((c 16).mul ((name.add ((c 5).mul count)).add (c 8))))
  obtain ⟨d,hd⟩ := cap.size
  apply Poly.iterate (F := fun x i => countCode (after (s x) i)) (d := d) (count.pair start)
  · exact Poly.counterTick.left.reindex (fun z : LoopIndex n => after (s z.val.1) z.val.2)
  · intro x i hi
    calc
      _ ≤ (countCode (s x)).length + i * (16*((s x).2+5*n x+8)) := (after_length _ _ _ hi.le).2
      _ ≤ (countCode (s x)).length + n x * (16*((s x).2+5*n x+8)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _
      _ ≤ _ := by have := hd x; simp only [unary, List.length_replicate] at this; omega

theorem Poly.counterEmit {l : X → List Nat} {k o n : X → Nat}
    (hl : Poly src (fun x => wires (l x))) (hk : Poly src (fun x => unary (k x)))
    (ho : Poly src (fun x => unary (o x))) (hn : Poly src (fun x => unary (n x))) :
    Poly src (fun x => cnfCode (emit (n x) (o x) (.start (l x) (k x)))) := by
  let s (x : X) : CounterState := (.start (l x) (k x),o x)
  have step := polyAfter (n := fun z : Index n => z.2.val)
    (startPoly hl hk ho).underIndex Poly.index
  have sum := hn.cnfFlatten (f := fun x i => outputCount (after (s x) i.val))
    (step.trans (Poly.counterTick.right.reindex (fun z : Index n => after (s z.1) z.2.val)))
  simpa only [← emit_rows] using sum

theorem Poly.counterFormula {A : X → Type} {l : (x : X) → List (A x)}
    {name : (x : X) → A x → Nat} {k o : X → Nat}
    (hl : Poly src (fun x => wires ((l x).map (name x))))
    (size : Poly src (fun x => unary (l x).length))
    (hk : Poly src (fun x => unary (k x))) (ho : Poly src (fun x => unary (o x))) :
    Poly src (fun x => cnfCode
      (Counter.rename (names (name x) (o x)) (Counter.formula (l x) (k x)))) := by
  simp only [emit_formula]
  exact hl.counterEmit hk ho ((Poly.constant src (unary 20)).mul size)

end OCT.Stack
