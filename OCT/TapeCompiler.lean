import OCT.TapePoly
import OCT.OracleMachine

/-! Compile bit-stack commands into finite binary multitape tables. -/
namespace OCT.Stack
open OracleMachine (Tape Move Symbol Tests Program Config Rule step start motor)
open Function

namespace Compiler

/-- Only the prefix up to the first blank represents the stack. -/
def read : List Symbol → Bits
  | [] => []
  | none :: _ => []
  | some b :: t => b :: read t

def view (s : Tape) := read (s.head :: s.right)

@[simp] theorem view_head (s : Tape) : (view s).head? = s.head := by
  unfold view; cases s.head <;> rfl

@[simp] theorem view_load (xs : Bits) : view (Tape.load xs) = xs := by
  have aux (ys : Bits) : read (ys.map some) = ys := by
    induction ys <;> simp_all [read]
  cases xs <;> simp [view, Tape.load, read, aux]

def popOp (a : Symbol) : Symbol × Move := (none, if a = none then .stay else .right)

@[simp] theorem view_pop (s : Tape) : view (s.apply (popOp s.head)) = (view s).tail := by
  rcases s with ⟨l, h, t⟩
  cases h <;> cases t <;> simp [view, Tape.apply, popOp, read]

@[simp] theorem view_push (s : Tape) (b : Bool) :
    view ((s.apply (s.head, .left)).apply (some b, .stay)) = b :: view s := rfl

deriving instance DecidableEq for Cmd

/-- Labels carry their continuation. A loop stores its source body so that
a back edge needs no cyclic data structure. -/
inductive Label (R : Type)
  | push (i : R) (b : Bool) (next : Label R)
  | write (i : R) (b : Bool) (next : Label R)
  | pop (i : R) (next : Label R)
  | branch (i : R) (empty zero one : Label R)
  | loop (i : R) (body : Cmd R) (next : Label R)
  | emit (i : R)
  | halt
  deriving DecidableEq

variable {R : Type}

def entry : Cmd R → Label R → Label R
  | .skip, k => k
  | .push i b, k => .push i b k
  | .pop i, k => .pop i k
  | .seq a b, k => entry a (entry b k)
  | .branch i a b c, k => .branch i (entry a k) (entry b k) (entry c k)
  | .loop i body, k => .loop i body k

def labels : Cmd R → Label R → List (Label R)
  | .skip, _ => []
  | .push i b, k => [.push i b k, .write i b k]
  | .pop i, k => [.pop i k]
  | .seq a b, k => labels a (entry b k) ++ labels b k
  | .branch i a b c, k => entry (.branch i a b c) k :: (labels a k ++ labels b k ++ labels c k)
  | .loop i body, k => .loop i body k :: labels body (.loop i body k)

structure Action (R : Type) where
  next : Label R
  edit : Option (R × Symbol × Move)
  emit : Option Bool

def action (h : R → Symbol) : Label R → Action R
  | .push i b k => ⟨.write i b k, some (i, h i, .left), none⟩
  | .write i b k => ⟨k, some (i, some b, .stay), none⟩
  | .pop i k => ⟨k, some (i, popOp (h i)), none⟩
  | .branch i a b c => ⟨pick (h i) a b c, none, none⟩
  | .loop i body k =>
    ⟨if h i = none then k else entry body (.loop i body k), none, none⟩
  | .emit i => ⟨if h i = none then .halt else .emit i, some (i, popOp (h i)), h i⟩
  | .halt => ⟨.halt, none, none⟩

abbrev Tapes (R : Type) := R → Tape

variable [DecidableEq R]

def edits (f : Tapes R) : Option (R × Symbol × Move) → Tapes R
  | none => f
  | some (i, op) => update f i ((f i).apply op)

def output (out : Bits) : Option Bool → Bits
  | none => out
  | some b => b :: out

/-- Every transition starts from a listed, nonhalting label. -/
inductive Path (ls : List (Label R)) :
    Label R → Tapes R → Bits → Label R → Tapes R → Bits → ℕ → Prop
  | refl (l f o) : Path ls l f o l f o 0
  | one {l} (f o) (hl : l ∈ ls) (hn : l ≠ .halt) :
    Path ls l f o (action (Tape.head ∘ f) l).next (edits f (action (Tape.head ∘ f) l).edit)
      (output o (action (Tape.head ∘ f) l).emit) 1
  | trans {l k j f g h o p q m n} :
    Path ls l f o k g p m → Path ls k g p j h q n → Path ls l f o j h q (m+n)

@[simp] theorem view_update (f : Tapes R) (i : R) (s : Tape) :
    view ∘ update f i s = put (view ∘ f) i (view s) := by
  funext j
  by_cases h : j = i <;> simp [h, put]

theorem simulate {p : Cmd R} {s t : Store R} {n} (run : Exec p s t n)
    (ls : List (Label R)) (k : Label R) (f : Tapes R) (hs : view ∘ f = s)
    (hl : labels p k ⊆ ls) :
    ∃ g, view ∘ g = t ∧ Path ls (entry p k) f [] k g [] n := by
  induction run generalizing k f with
  | skip => exact ⟨f, hs, .refl ..⟩
  | push s i b =>
    simp only [labels, List.cons_subset] at hl
    let g := update f i ((f i).apply ((f i).head, .left))
    have h₁ := Path.one f [] hl.1 (by simp)
    have h₂ := Path.one g [] hl.2.1 (by simp)
    refine ⟨update g i ((g i).apply (some b, .stay)), ?_, h₁.trans h₂⟩
    simp [g, ← hs]
  | pop s i =>
    have h := Path.one f [] (hl (List.mem_cons_self ..)) (by simp)
    refine ⟨update f i ((f i).apply (popOp (f i).head)), ?_, h⟩
    simp [← hs]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := List.append_subset.mp hl
    obtain ⟨g,hg,h₁⟩ := ih₁ _ _ hs ha
    obtain ⟨u,hu,h₂⟩ := ih₂ _ _ hg hb
    exact ⟨u,hu,h₁.trans h₂⟩
  | @branch i a b c s t n _ ih =>
    simp only [labels, List.cons_subset, List.append_subset] at hl
    have test := Path.one f [] hl.1 (by simp [entry])
    have head : (f i).head = (s i).head? := by simp [← hs]
    have sub : labels (pick (s i).head? a b c) k ⊆ ls := by
      rcases (s i).head? with _ | (_ | _) <;> simp_all [pick]
    have eq : pick (f i).head (entry a k) (entry b k) (entry c k) =
        entry (pick (s i).head? a b c) k := by
      rw [head]; rcases (s i).head? with _ | (_ | _) <;> rfl
    simp only [entry, action, comp_apply, edits, output, eq] at test
    obtain ⟨g,hg,go⟩ := ih _ _ hs sub
    exact ⟨g,hg,test.trans go⟩
  | @done i body s h =>
    have head : (f i).head = none := by rw [← view_head]; simpa [← hs] using congrArg List.head? h
    have test := Path.one f [] (List.cons_subset.mp hl).1 (by simp)
    exact ⟨f,hs,by simpa [entry, action, edits, output, head] using test⟩
  | @more i body s t u n m h _ _ ih₁ ih₂ =>
    have head : (f i).head ≠ none := by
      intro e; apply h; rw [← hs]; simp [view, e, read]
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hl
    have test := Path.one f [] ha (by simp)
    simp only [action, comp_apply, ite_eq_right head, edits, output] at test
    obtain ⟨g,hg,h₁⟩ := ih₁ _ _ hs hb
    obtain ⟨v,hv,h₂⟩ := ih₂ _ _ hg hl
    exact ⟨v,hv,(test.trans h₁).trans h₂⟩

theorem drain (ls : List (Label R)) (i : R) (hl : Label.emit i ∈ ls)
    (xs o : Bits) (f : Tapes R) (hx : view (f i) = xs) :
    ∃ g, Path ls (.emit i) f o .halt g (xs.reverse ++ o) (xs.length + 1) := by
  induction xs generalizing o f with
  | nil =>
    have head : (f i).head = none := by rw [← view_head, hx]; rfl
    have test := Path.one f o hl (by simp)
    simp only [action, comp_apply, head, ↓reduceIte, output] at test
    exact ⟨_, test⟩
  | cons b bs ih =>
    have head : (f i).head = some b := by rw [← view_head, hx]; rfl
    let g := update f i ((f i).apply (popOp (f i).head))
    have hg : view (g i) = bs := by simp [g, hx]
    have test : Path ls (.emit i) f o (.emit i) g (b :: o) 1 := by
      simpa [action, edits, head, output, g] using Path.one f o hl (by simp)
    obtain ⟨u, go⟩ := ih _ g hg
    refine ⟨u, ?_⟩
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, List.append_assoc] using test.trans go

def tabulate {α : Type} : (n : ℕ) → (List Symbol → α) → Tests α n
  | 0, f => .leaf (f [])
  | n+1, f => .test (tabulate n fun xs => f (none :: xs))
      (tabulate n fun xs => f (some false :: xs)) (tabulate n fun xs => f (some true :: xs))

theorem tabulate_lookup {α : Type} (f : List Symbol → α) {n} (xs : List Symbol)
    (h : xs.length = n) : (tabulate n f).lookup xs = f xs := by
  subst n
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rcases x with _ | (_ | _) <;> simp [tabulate, Tests.lookup, ih]

structure Layout (R : Type) where
  first : Label R
  rest : List (Label R)
  extra : Nat
  slot : R ≃ Fin (extra+1)

namespace Layout

variable (L : Layout R)

abbrev all := L.first :: L.rest

def index (l : Label R) : Fin (L.rest.length+1) := by
  exact if h : l ∈ L.all then ⟨L.all.idxOf l, List.idxOf_lt_length_of_mem h⟩ else 0

@[simp] theorem index_first : L.index L.first = 0 := by
  simp [index, all]

theorem get_index {l : Label R} (hl : l ∈ L.all) : L.all.get (L.index l) = l := by
  rw [index, dite_eq_left hl]
  exact List.getElem_idxOf _

def op (h : R → Symbol) (e : Option (R × Symbol × Move)) (i : R) : Symbol × Move :=
  match e with
  | none => (h i, .stay)
  | some (j, v) => if i = j then v else (h i, .stay)

theorem apply_op (f : Tapes R) (e : Option (R × Symbol × Move)) (i : R) :
    (f i).apply (op (Tape.head ∘ f) e i) = edits f e i := by
  rcases e with _|⟨j,v⟩
  · rfl
  · by_cases h : i = j <;> simp [h, op, edits, Tape.apply]

def heads (xs : List Symbol) (i : R) : Symbol := xs.getD (L.slot i).val none

def rule (l : Label R) (xs : List Symbol) :
    Rule (L.rest.length+1) (L.extra+1) :=
  let a := action (L.heads xs) l
  ⟨L.index a.next, Vector.ofFn (op (L.heads xs) a.edit ∘ L.slot.symm), a.emit⟩

def halted : Label R → Option Bool
  | .halt => some true
  | _ => none

/-- Tabulation is done on the fixed labels and all combinations of
head symbols. No function is stored in the resulting program. -/
def program : Program where
  extraStates := L.rest.length
  extraTapes := L.extra
  halted := Vector.ofFn (fun j => halted (L.all.get j))
  table := Vector.ofFn (fun j => tabulate _ (L.rule (L.all.get j)))

def config (l : Label R) (f : Tapes R) (out : Bits) : Config L.program :=
  ⟨L.index l, Vector.ofFn (f ∘ L.slot.symm), out⟩

@[simp] private theorem getVec {α : Type} {n} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn _

theorem observe {l : Label R} (hl : l ∈ L.all) (f : Tapes R) (o : Bits) :
    (motor L.program).observe (L.config l f o) = halted l := by
  simp only [motor, program, config, getVec, get_index _ hl]

omit [DecidableEq R] in
theorem read_heads (f : Tapes R) :
    L.heads ((Vector.ofFn (f ∘ L.slot.symm)).toList.map Tape.head) = Tape.head ∘ f := by
  funext i
  simp only [heads, Vector.toList_ofFn, List.map_ofFn]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (L.slot i).isLt)]
  simp only [List.getElem_ofFn, comp_apply, Fin.eta, Equiv.symm_apply_apply]

theorem advance {l : Label R} (hl : l ∈ L.all) (f : Tapes R) (o : Bits) :
    let a := action (Tape.head ∘ f) l
    step L.program (L.config l f o) = L.config a.next (edits f a.edit) (output o a.emit) := by
  simp only [step, config, program, getVec, get_index _ hl]
  rw [tabulate_lookup _ _ (by simp)]
  simp only [rule, read_heads, getVec, comp_apply, apply_op]
  rfl

theorem realize {l k : Label R} {f g : Tapes R} {u v : Bits} {n : ℕ}
    (path : Path L.all l f u k g v n) :
    (step L.program)^[n] (L.config l f u) = L.config k g v ∧
    ∀ j < n, (motor L.program).observe ((step L.program)^[j] (L.config l f u)) = none := by
  induction path with
  | refl => simp
  | @one l f o hl hn =>
    refine ⟨L.advance hl f o, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [iterate_zero_apply, observe L hl]
    cases l <;> simp_all [halted]
  | @trans l k a f g h o p q m n _ _ h₁ h₂ =>
    constructor
    · rw [Nat.add_comm, iterate_add_apply, h₁.1, h₂.1]
    · intro j hj
      by_cases lt : j < m
      · exact h₁.2 j lt
      · have e : j = (j - m) + m := by omega
        rw [e, iterate_add_apply, h₁.1]
        exact h₂.2 (j-m) (by omega)

theorem initial (r : R) (hr : L.slot r = 0) (xs : Bits) :
    start L.program xs = L.config L.first (Tape.load ∘ solo r xs) [] := by
  simp only [start, config, index_first, program]
  congr 2
  funext j
  have e : L.slot.symm j = r ↔ j.val = 0 := by
    rw [Equiv.symm_apply_eq, hr, Fin.ext_iff]; rfl
  by_cases h : j.val = 0 <;> simp [solo, put, update_apply, e, h]

end Layout

end Compiler

open Compiler

/-- One table handles every input. The final scan emits each bit in order
and halts at the first blank. The machine prepends emitted bits. -/
theorem Computes.machine {X : Type} {src dst : X → Bits} {bound : X → ℕ}
    (h : Computes src dst bound) :
    ∃ P : Program, ∀ x, ∃ k ≤ bound x + (dst x).length + 1,
      Clock.First (motor P) (start P (src x)) k true ∧
      ((step P)^[k] (start P (src x))).emitted = (dst x).reverse := by
  obtain ⟨R,fin,dec,r,p,run⟩ := h
  have pos := Fintype.card_pos_iff.mpr (show Nonempty R from ⟨r⟩)
  let e := Fintype.equivFinOfCardEq (show Fintype.card R = (Fintype.card R - 1) + 1 by omega)
  let L : Layout R := ⟨entry p (.emit r), .emit r :: .halt :: labels p (.emit r),
    Fintype.card R - 1, e.trans (Equiv.swap (e r) 0)⟩
  refine ⟨L.program, fun x => ?_⟩
  obtain ⟨n,hn,go⟩ := run x
  let f := Tape.load ∘ solo r (src x)
  have hf : view ∘ f = solo r (src x) := by funext i; simp [f]
  have sub : labels p (.emit r) ⊆ L.all := by intro l hl; simp [L, Layout.all, hl]
  obtain ⟨g,hg,sim⟩ := simulate go L.all _ f hf sub
  have out : view (g r) = dst x := by simpa [solo, put] using congrFun hg r
  obtain ⟨u,scan⟩ := drain L.all r (by simp [L, Layout.all]) (dst x) [] g out
  refine ⟨n + ((dst x).length + 1), by omega, ?_⟩
  obtain ⟨eq,live⟩ := L.realize (sim.trans scan)
  rw [L.initial r (Equiv.swap_apply_left ..)]
  refine ⟨⟨?_,live⟩, ?_⟩
  · change (motor L.program).observe ((step L.program)^[n+((dst x).length+1)]
      (L.config (entry p (.emit r)) f [])) = some true
    rw [eq, L.observe (by simp [L, Layout.all])]
    rfl
  · change ((step L.program)^[n+((dst x).length+1)]
      (L.config (entry p (.emit r)) f [])).emitted = _
    rw [eq]
    exact List.append_nil _

theorem Poly.machine {X : Type} {src dst : X → Bits} (h : Poly src dst) :
    ∃ (P : Program) (e : ℕ), ∀ x, ∃ k ≤ ((src x).length+2)^e,
      Clock.First (motor P) (start P (src x)) k true ∧
      ((step P)^[k] (start P (src x))).emitted = (dst x).reverse := by
  obtain ⟨b,sz⟩ := h.size
  obtain ⟨a,h⟩ := h
  obtain ⟨P,run⟩ := h.machine
  refine ⟨P, max a b + 1, fun x => ?_⟩
  obtain ⟨k,lim,ok⟩ := run x
  let q := (src x).length + 2
  have t : Resources.Within q a (q^a) := le_rfl
  have l : Resources.Within q b ((dst x).length + 2) := sz x
  have upper : k ≤ q^a + ((dst x).length + 2) := by unfold q; omega
  exact ⟨k, upper.trans (t.add l (by unfold q; omega)), ok⟩

end OCT.Stack
