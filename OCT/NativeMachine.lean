import OCT.TapeDecision
import OCT.TapeSimulate
import OCT.TapeWhile
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-! Compilation of CSLib's deterministic multitape machines. A single control bit
distinguishes the two blank cells adjacent to the read-only input. -/

namespace OCT.NativeMachine

open OracleMachine Function

private def move : SignType → Move
  | .neg => .left
  | .zero => .stay
  | .pos => .right

private def CellRep (t : Tape) (f : ℤ → Symbol) (p : ℤ) : Prop :=
  t.head = f p ∧ (∀ j : ℕ, t.left.getD j none = f (p-j-1)) ∧
    (∀ j : ℕ, t.right.getD j none = f (p+j+1))

private theorem tail_getD (l : List Symbol) (j : ℕ) :
    l.tail.getD j none = l.getD (j+1) none := by cases l <;> simp

private theorem first (l : List Symbol) : l.headD none = l.getD 0 none := by
  cases l <;> rfl

private theorem CellRep.shift {t f p} (h : CellRep t f p) (m : SignType) :
    CellRep (t.apply (t.head,move m)) f (p + (m.cast : ℤ)) := by
  obtain ⟨hh, hl, hr⟩ := h
  cases m
  case zero => simpa [move, Tape.apply, CellRep] using And.intro hh (And.intro hl hr)
  case neg =>
    simp only [move, Tape.apply, CellRep, SignType.cast]
    refine ⟨?_,fun j => ?_,fun j => ?_⟩
    · rw [first,hl]; congr 1; omega
    · rw [tail_getD,hl]; congr 1; omega
    · cases j with
      | zero => simpa using hh
      | succ j => rw [List.getD_cons_succ,hr]; congr 1; omega
  case pos =>
    simp only [move, Tape.apply, CellRep, SignType.cast]
    refine ⟨?_,fun j => ?_,fun j => ?_⟩
    · rw [first,hr]; congr 1; omega
    · cases j with
      | zero => simpa using hh
      | succ j => rw [List.getD_cons_succ,hl]; congr 1; omega
    · rw [tail_getD,hr]; congr 1; omega

private theorem CellRep.write {t f p} (h : CellRep t f p) (b : Symbol) :
    CellRep {t with head := b} (update f p b) p := by
  refine ⟨by simp,fun j => ?_,fun j => ?_⟩
  · rw [update_of_ne (by omega)]; exact h.2.1 j
  · rw [update_of_ne (by omega)]; exact h.2.2 j

private def contents (xs : Bits) (p : ℤ) : Symbol :=
  if 0 < p then xs[p.toNat-1]? else none

private theorem load_rep (xs : Bits) : CellRep (Tape.load xs) (contents xs) 1 := by
  refine ⟨by simp [Tape.load, contents, List.head?_eq_getElem?],fun j => ?_,fun j => ?_⟩
  · simp [Tape.load,contents]
  · rw [contents, ite_eq_left (by omega), show (1+(j:ℤ)+1).toNat-1 = j+1 by omega]
    simp [Tape.load, List.getD_eq_getElem?_getD]
    cases xs[j+1]? <;> simp

private theorem blank_rep : CellRep (Tape.load []) (fun _ => none) 0 := by
  simp [Tape.load,CellRep]

variable {k : ℕ} {S : Type} {xs : Bits}

private theorem read_input (c : Turing.Cfg k Bool S xs) :
    contents xs c.inputPos.val = c.inputSymbol := by
  by_cases h : c.inputPos.val = 0
  · rw [Turing.inputSymbol_eq_none_of_boundary (.inl h), h]; rfl
  by_cases h' : c.inputPos.val = xs.length+1
  · rw [Turing.inputSymbol_eq_none_of_boundary (.inr h'),h']
    simp [contents]
  rw [Turing.inputSymbolInner (c.inputPos.val-1) (by omega) (by have := c.inputPos.isLt; omega)]
  simp [contents,show 0 < c.inputPos.val by omega,show c.inputPos.val-1 < xs.length by omega]

private def Sides {n} (p : Fin (n+2)) (b : Bool) : Prop :=
  (p.val = 0 → b = true) ∧ (p.val = n+1 → b = false)

private def clamp (b : Bool) (h : Symbol) (m : SignType) : SignType :=
  if h = none ∧ m = (if b then .neg else .pos) then .zero else m

private def side (b : Bool) : SignType → Bool
  | .neg => true
  | .pos => false
  | .zero => b

private theorem input_move (c : Turing.Cfg k Bool S xs) (m : SignType) {b : Bool}
    (good : Sides c.inputPos b) :
    ((Turing.moveInputPos c.inputPos m).val : ℤ) =
      (c.inputPos.val : ℤ) + ((clamp b c.inputSymbol m).cast : ℤ) ∧
    Sides (Turing.moveInputPos c.inputPos m) (side b m) := by
  have hp := c.inputPos.isLt
  have hv := Turing.val_moveInputPos_eq c.inputPos m
  constructor
  · by_cases l : c.inputPos.val = 0
    · rw [good.1 l,Turing.inputSymbol_eq_none_of_boundary (.inl l)]
      cases m <;> simp [clamp,SignType.cast] at hv ⊢ <;> omega
    by_cases r : c.inputPos.val = xs.length+1
    · rw [good.2 r,Turing.inputSymbol_eq_none_of_boundary (.inr r)]
      cases m <;> simp [clamp,SignType.cast] at hv ⊢ <;> omega
    have ht := Turing.inputSymbolInner (cfg := c) (c.inputPos.val-1) (by omega) (by omega)
    cases m <;> simp [clamp,ht,SignType.cast] at hv ⊢ <;> omega
  · cases m with
    | zero => simpa [side] using good
    | pos =>
      simp only [SignType.cast] at hv
      exact ⟨fun hl => by omega,fun _ => rfl⟩
    | neg => simp [side,Sides,SignType.cast] at hv ⊢; omega

private def workOp (head : Symbol) (a : Option Symbol × SignType) :=
  (a.1.getD head,move a.2)

private theorem work_move (c : Turing.Cfg k Bool S xs) (a : Turing.Action k Bool S)
    (i : Fin k) {t : Tape} (h : CellRep t (c.workTapes i) (c.workTapePos i)) :
    CellRep (t.apply (workOp t.head (a.workTapes i)))
      ((a.apply c).workTapes i) ((a.apply c).workTapePos i) := by
  simp only [Turing.Action.apply,workOp]
  cases (a.workTapes i).1 with
  | none => exact h.shift _
  | some v =>
    have hw := (h.write v).shift (a.workTapes i).2
    cases hm : (a.workTapes i).2 <;> simpa only [hm, move, Tape.apply, Option.getD_some] using hw


noncomputable section

variable [Fintype S] (M : Turing.MultiTapeTM k Bool S)

private abbrev Control (S : Type) := Option S × Bool
private abbrev Q (S : Type) [Fintype S] := Fintype.card (Control S)
private def number (q : Control S) : Fin (Q S + 1) :=
  (Fintype.equivFin (Control S) q).succ

private def state : Fin (Q S + 1) → Control S :=
  Fin.cases (some M.q₀,false) (Fintype.equivFin (Control S)).symm

@[simp] private theorem state_number (q : Control S) : state M (number q) = q := by
  simp [state,number]

private def ops (b : Bool) (h : Fin (k+1) → Symbol) (a : Turing.Action k Bool S) :
    Fin (k+1) → Symbol × Move :=
  Fin.cases (h 0, move (clamp b (h 0) a.inputTape))
    (fun i => workOp (h i.succ) (a.workTapes i))

private def heads (w : List Symbol) (i : Fin (k+1)) := w.getD i.val none

private def rule (q : Control S) (w : List Symbol) : Rule (Q S + 1) (k+1) :=
  let h : Fin (k+1) → Symbol := heads w
  let a := M.tr (q.1.getD M.q₀) (h 0) (h ∘ Fin.succ)
  ⟨number (a.state,side q.2 a.inputTape),Vector.ofFn (ops q.2 h a),a.output⟩

/-- State zero is an alias for the initial control. Tape zero is the input.
Every query to the source transition function is tabulated in the fixed program. -/
private def program : Program where
  extraStates := Q S
  extraTapes := k
  halted := Vector.ofFn fun j => if (state M j).1.isNone then some true else none
  table := Vector.ofFn fun j => Stack.Compiler.tabulate _ (rule M (state M j))

private def config (j : Fin (Q S + 1)) (f : Fin (k+1) → Tape) (out : Bits) :
    Config (program M) := ⟨j,Vector.ofFn f,out.reverse⟩

private def Matches (c : Turing.Cfg k Bool S xs) (s : Config (program M)) : Prop :=
  ∃ j b f, s = config M j f c.output ∧ state M j = (c.state,b) ∧ Sides c.inputPos b ∧
    CellRep (f 0) (contents xs) (c.inputPos.val : ℤ) ∧
    ∀ i : Fin k, CellRep (f i.succ) (c.workTapes i) (c.workTapePos i)

private theorem initial (xs : Bits) : Matches M (M.initCfg xs) (start (program M) xs) := by
  let f (i : Fin (k+1)) := Tape.load (if i.val = 0 then xs else [])
  refine ⟨0,false,f,rfl,rfl,?_,?_,fun i => ?_⟩
  · simp [Sides,Turing.MultiTapeNTM.initCfg,Turing.Cfg.init]
  · simpa [f,Turing.MultiTapeNTM.initCfg,Turing.Cfg.init] using load_rep xs
  · simpa [f,Turing.MultiTapeNTM.initCfg,Turing.Cfg.init] using blank_rep

@[simp] private theorem getVec {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn _

private theorem observe {c : Turing.Cfg k Bool S xs} {s : Config (program M)}
    (h : Matches M c s) :
    (motor (program M)).observe s = if c.state.isNone then some true else none := by
  obtain ⟨j,b,f,rfl,hq,_⟩ := h
  simp only [motor,program,config,getVec,hq]

private theorem read_heads (f : Fin (k+1) → Tape) :
    heads ((Vector.ofFn f).toList.map Tape.head) = Tape.head ∘ f := by
  funext i
  simp only [heads, Vector.toList_ofFn, List.map_ofFn]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt)]
  simp only [List.getElem_ofFn, Fin.eta]

private theorem advance {c : Turing.Cfg k Bool S xs} {s : Config (program M)} {q : S}
    (h : Matches M c s) (live : c.state = some q) :
    Matches M (M.step c) (step (program M) s) := by
  obtain ⟨j,b,f,rfl,hq,good,hi,hw⟩ := h
  rw [Turing.MultiTapeTM.step_of_state live]
  let a := M.tr q c.inputSymbol c.workTapeSymbols
  let hd := Tape.head ∘ f
  have hI : hd 0 = c.inputSymbol := hi.1.trans (read_input c)
  have hW : hd ∘ Fin.succ = c.workTapeSymbols := funext fun i => (hw i).1
  let j' := number (a.state,side b a.inputTape)
  let f' := fun i => (f i).apply (ops b hd a i)
  obtain ⟨delta,good'⟩ := input_move c a.inputTape good
  refine ⟨j',side b a.inputTape,f',?_,state_number M _,good',?_,fun i => ?_⟩
  · simp only [step,config,program,getVec,hq,live]
    rw [Stack.Compiler.tabulate_lookup _ _ (by simp)]
    simp only [rule,read_heads,getVec,Option.getD_some]
    dsimp only [hd] at hI hW
    rw [hI,hW]
    simp only [j',f',hd,a,Turing.Action.apply_output,List.reverse_append]
    cases (M.tr q c.inputSymbol c.workTapeSymbols).output <;> rfl
  · change CellRep (f' 0) _ ((Turing.moveInputPos c.inputPos a.inputTape).val : ℤ)
    rw [delta, ← hI]
    exact hi.shift _
  · exact work_move c a i (hw i)

private theorem matches_run (xs : Bits) (n : ℕ)
    (live : ∀ j < n, (M.runFrom (M.initCfg xs) j).state ≠ none) :
    Matches M (M.runFrom (M.initCfg xs) n) ((step (program M))^[n] (start (program M) xs)) := by
  induction n with
  | zero => exact initial M xs
  | succ n ih =>
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (live n (by omega))
    rw [Turing.MultiTapeTM.runFrom, iterate_succ_apply', iterate_succ_apply']
    exact advance M (ih (fun j hj => live j (by omega))) hq

/-- No slowdown on already encoded inputs. The transition table is chosen
before the input, the output and both resource bounds. -/
theorem compile (tm : Turing.MultiTapeTM k Bool S) :
    ∃ P : Program, ∀ input output t s, tm.ComputesInTimeAndSpace input output t s →
      ∃ n ≤ t, Clock.First (motor P) (start P input) n true ∧
        ((step P)^[n] (start P input)).emitted = output.reverse := by
  classical
  refine ⟨program tm, fun input output t s run => ?_⟩
  obtain ⟨p,h₀,hhalt,hout,ht,_⟩ :=
    Turing.MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp run
  rw [Turing.MultiTapeTM.runPath_last_eq_runFrom p,h₀] at hhalt hout
  have hex : ∃ n, (tm.runFrom (tm.initCfg input) n).state = none := ⟨_,hhalt⟩
  let n := Nat.find hex
  have hn : n ≤ p.length := Nat.find_min' hex hhalt
  have stop : (tm.runFrom (tm.initCfg input) n).state = none := Nat.find_spec hex
  have live (j) (hj : j < n) : (tm.runFrom (tm.initCfg input) j).state ≠ none :=
    Nat.find_min hex hj
  rw [Turing.MultiTapeTM.runFrom_eq_of_halt tm _ hn stop] at hout
  have last := matches_run tm input n live
  refine ⟨n, hn.trans ht, ⟨?_,fun j hj => ?_⟩,?_⟩
  · simpa only [motor,stop,Option.isNone_none,↓reduceIte] using observe tm last
  · obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (live j hj)
    have obs := observe tm (matches_run tm input j (fun i hi => live i (hi.trans hj)))
    rw [hq] at obs
    exact obs
  · obtain ⟨_,_,_,eq,_⟩ := last
    rw [eq,hout]; rfl


/-- Polynomial preprocessing followed by a native computation. The Boolean
answer is the last symbol emitted, or false on empty output. Repeated bounded simulations avoid needing to compute a
time limit or a convergence rate. -/
theorem preprocess {X : Type} {src dst : X → Bits} (enc : Stack.Poly src dst) :
    ∃ (P : Program) (d : ℕ), ∀ x ys t s, M.ComputesInTimeAndSpace (dst x) ys t s →
      ∃ u ≤ ((src x).length+t+2)^d,
        Clock.First (motor P) (start P (src x)) u (ys.reverse.headD false) := by
  obtain ⟨R,run⟩ := compile M
  let D := decision R
  let answer (x : X) (k : ℕ) :=
    (Clock.simulate (motor D) k (start D (dst x))).answer.toList
  have trial : Stack.Poly (fun z : X × ℕ => Stack.pack (src z.1) (Stack.unary z.2))
      (fun z => answer z.1 z.2) := by
    have h := Stack.Poly.refl (fun z : X × ℕ => Stack.pack (src z.1) (Stack.unary z.2))
    exact (Stack.Poly.simulate D h.right (h.left.trans (enc.reindex Prod.fst))).left
  obtain ⟨P,d,hp⟩ := Stack.Poly.search_machine trial
  refine ⟨decision P,d, fun x ys t s ok => ?_⟩
  let b := ys.reverse.headD false
  obtain ⟨n,hn,first,out⟩ := run _ _ _ _ ok
  have hit : Clock.First (motor D) (start D (dst x)) n b := (decision_first first out).1
  have results (j) : answer x j = if n ≤ j then [b] else [] := by
    unfold answer
    rw [Clock.simulate_first _ hit]
    split <;> rfl
  obtain ⟨j,_,hj,u,hbound,halt,emit⟩ := hp x t (by simp [results,hn])
  have hj' : n ≤ j := by by_contra h; exact hj (by simp [results,h])
  rw [results j,ite_eq_left hj'] at emit
  exact ⟨u,hbound,(decision_first halt emit).1⟩

end
end OCT.NativeMachine
