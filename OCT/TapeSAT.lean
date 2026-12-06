import OCT.TapeSimulate
import OCT.TapeMatrix

/-! Bounded witness recovery. Every query is encoded for the same SAT
machine. A timed-out query freezes the search with an empty result. -/
namespace OCT.TapeSAT

open SatSearch (Formula Covers)
open Counter (Sat Width3)
open OracleMachine (Program sat satInput)
open Stack (Bits Poly pack unary)

variable {n : ℕ} {P : Program} {t : ℕ} {F : Formula n}

def setBit (Q : Formula n) (i : Fin n) (b : Bool) := Q ++ [[(i,b)]]

@[simp] theorem sat_set (Q : Formula n) (i : Fin n) (b : Bool) (a : Fin n → Bool) :
    Sat (setBit Q i b) a ↔ Sat Q a ∧ a i = b := by simp [setBit]

theorem width_set (w : Width3 F) (i : Fin n) (b : Bool) : Width3 (setBit F i b) :=
  (Counter.width_append _ _).mpr ⟨w, by simp [Width3]⟩

theorem covers_set (c : Covers F) (i : Fin n) (b : Bool) : Covers (setBit F i b) := by
  intro j
  obtain ⟨d,hd,l,hl,e⟩ := c j
  exact ⟨d,List.mem_append_left _ hd,l,hl,e⟩

abbrev ask (P : Program) (t : ℕ) (Q : Formula n) := TimedSAT.limited (sat P) t n Q

structure Record (n : ℕ) where
  query : Formula n
  bits : Bits

def advance (P : Program) (t : ℕ) (r : Record n) (i : Fin n) : Record n :=
  if r.bits.head? = some true then
    match ask P t (setBit r.query i true) with
    | none => ⟨r.query, []⟩
    | some b => ⟨setBit r.query i b, r.bits ++ [b]⟩
  else r

def walk (P : Program) (t : ℕ) (F : Formula n) : ℕ → Record n
  | 0 => ⟨F,(ask P t F).toList⟩
  | k+1 => if h : k < n then advance P t (walk P t F k) ⟨k,h⟩ else walk P t F k

def run (P : Program) (t : ℕ) (F : Formula n) := (walk P t F n).bits

theorem walk_bounds (w : Width3 F) (c : Covers F) (k : ℕ) :
    let Q := (walk P t F k).query
    Width3 Q ∧ Covers Q ∧ Q.length ≤ F.length + k := by
  induction k with
  | zero => exact ⟨w,c,le_rfl⟩
  | succ k ih =>
    obtain ⟨w,c,l⟩ := ih
    let Q := (walk P t F k).query
    have same : Width3 Q ∧ Covers Q ∧ Q.length ≤ F.length+(k+1) :=
      ⟨w,c,l.trans (by omega)⟩
    simp only [walk]
    split
    · unfold advance
      split
      · split
        · exact same
        · refine ⟨width_set w _ _,covers_set c _ _,?_⟩
          simp only [setBit, List.length_append, List.length_singleton]
          omega
      · exact same
    · exact same

variable {dec : SatSearch.SAT} {ticks : RegionSearch.Cost}

private theorem sat_next {i : Fin n} {b : Bool} (yes : ∃ a, Sat F a)
    (ok : b = true ↔ ∃ a, Sat (setBit F i true) a) : ∃ a, Sat (setBit F i b) a := by
  cases b
  · obtain ⟨a,ha⟩ := yes
    refine ⟨a,(sat_set ..).mpr ⟨ha,?_⟩⟩
    cases e : a i
    · rfl
    · exact Bool.noConfusion (ok.mpr ⟨a,(sat_set ..).mpr ⟨ha,e⟩⟩)
  · exact ok.mp rfl

private def Invariant (F : Formula n) (k : ℕ) (r : Record n) : Prop :=
  r.bits = [] ∨ (r.bits = [false] ∧ ¬ ∃ a, Sat F a) ∨
    (∃ a, Sat r.query a) ∧ ∀ a, Sat r.query a → Sat F a ∧ r.bits = true :: (List.ofFn a).take k

private theorem walk_valid (runs : TimedSAT.Runs (sat P) dec ticks) (ok : SatSearch.Spec dec)
    (w : Width3 F) (c : Covers F) (k : ℕ) (hk : k ≤ n) :
    Invariant F k (walk P t F k) := by
  have sound (Q : Formula n) (hw : Width3 Q) (hc : Covers Q) (b : Bool)
      (e : ask P t Q = some b) : b = true ↔ ∃ a, Sat Q a := by
    rw [(TimedSAT.spec runs).sound t n Q hw hc b e]
    exact ok n Q hw hc
  induction k with
  | zero =>
    simp only [walk]
    rcases e : ask P t F with _ | (_ | _)
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl,mt (sound _ w c _ e).mpr (by decide)⟩)
    · exact .inr (.inr ⟨(sound _ w c _ e).mp rfl, fun a ha => ⟨ha,rfl⟩⟩)
  | succ k ih =>
    have lt : k < n := by omega
    let i : Fin n := ⟨k, lt⟩
    let r := walk P t F k
    rw [walk, dite_eq_left lt]
    change Invariant F (k+1) (advance P t r i)
    have h : Invariant F k r := ih lt.le
    rcases h with miss|⟨no,neg⟩|⟨⟨a,ha⟩,agree⟩
    · simp [advance, miss, Invariant]
    · simp [advance, no, Invariant, neg]
    · have tag : r.bits.head? = some true := by rw [(agree a ha).2]; rfl
      rw [advance, ite_eq_left tag]
      cases e : ask P t (setBit r.query i true) with
      | none => exact .inl rfl
      | some b =>
        obtain ⟨w,c,_⟩ := walk_bounds (P := P) (t := t) w c k
        have ans := sound _ (width_set w i true) (covers_set c i true) b e
        refine .inr (.inr ⟨sat_next ⟨a,ha⟩ ans, fun v hv => ?_⟩)
        obtain ⟨hq,hb⟩ := (sat_set ..).mp hv
        obtain ⟨orig,eq⟩ := agree v hq
        refine ⟨orig,?_⟩
        change r.bits ++ [b] = true :: (List.ofFn v).take (k+1)
        rw [eq, List.cons_append, List.take_succ_eq_append_getElem (by simp [lt])]
        simp [← hb, i]

theorem sound (runs : TimedSAT.Runs (sat P) dec ticks) (ok : SatSearch.Spec dec)
    (w : Width3 F) (c : Covers F) :
    run P t F = [] ∨ (run P t F = [false] ∧ ¬ ∃ a, Sat F a) ∨
      ∃ a, Sat F a ∧ run P t F = true :: List.ofFn a := by
  rcases walk_valid (t := t) runs ok w c n le_rfl with miss|no|⟨⟨a,ha⟩,agree⟩
  · exact .inl miss
  · exact .inr (.inl no)
  · obtain ⟨orig,eq⟩ := agree a ha
    exact .inr (.inr ⟨a,orig,eq.trans (by rw [List.take_of_length_le (by simp)])⟩)

theorem ready {f : ℕ → ℝ} {e : ℕ} (runs : TimedSAT.Runs (sat P) dec ticks)
    (ok : Premises.Solver dec ticks f e) (w : Width3 F) (c : Covers F)
    (len : F.length+n ≤ RegionSearch.clauseCap n)
    (fuel : (n+2)^(9*e) * ⌈Real.exp (f n)⌉₊ ≤ t) : run P t F ≠ [] := by
  have yes (Q : Formula n) (hw : Width3 Q) (hc : Covers Q)
      (hl : Q.length ≤ RegionSearch.clauseCap n) : ∃ b, ask P t Q = some b :=
    Option.isSome_iff_exists.mp ((TimedSAT.spec runs).ready _ _ _ hw hc
      ((ok.oracle n Q hw hc hl).trans fuel))
  have go (k : ℕ) (hk : k ≤ n) : (walk P t F k).bits ≠ [] := by
    induction k with
    | zero =>
      obtain ⟨b,hb⟩ := yes F w c (by omega)
      simp [walk,hb]
    | succ k ih =>
      have lt : k < n := by omega
      obtain ⟨w,c,l⟩ := walk_bounds (P := P) (t := t) w c k
      let i : Fin n := ⟨k,lt⟩
      obtain ⟨b,hb⟩ := yes _ (width_set w i true) (covers_set c i true) (by
        simp only [setBit, List.length_append, List.length_singleton]; omega)
      rw [walk, dite_eq_left lt, advance]
      split
      · rw [hb]
        simp
      · exact ih lt.le
  exact go n le_rfl

def sequence (Q : Formula n) := OracleMachine.seq (OracleMachine.seq OracleMachine.literal) Q

theorem sequence_set (Q : Formula n) (i : Fin n) (b : Bool) :
    sequence (setBit Q i b) =
      true :: (sequence Q ++ [true,false] ++ unary i.val ++ [false,b]) := by
  simp [sequence, setBit, OracleMachine.seq, OracleMachine.literal, OracleMachine.unary,
    unary, List.replicate_succ, List.append_assoc]

def code (r : Record n) := pack (sequence r.query) r.bits

theorem growth (r : Record n) (i : Fin n) :
    (code (advance P t r i)).length ≤ (code r).length + 2*n+11 := by
  unfold advance
  split
  · split
    · simp [code]; omega
    · have := i.isLt
      simp [code, sequence_set, unary]; omega
  · omega

theorem walk_size (k : ℕ) :
    (code (walk P t F k)).length ≤ (code (walk P t F 0)).length + (2*n+11)*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [walk.eq_2, Nat.mul_succ]
    split
    · exact (growth _ _).trans (by omega)
    · omega

variable {X : Type} {n : X → ℕ} {qs : (x : X) → Formula (n x)} {src : X → Bits}

/-- Count initial ones up to the first delimiter. -/
theorem read_header {rest : X → Bits} (h : Poly src (fun x => OracleMachine.unary (n x) ++ rest x)) :
    Poly src (fun x => unary (n x)) := by
  let input := fun x => OracleMachine.unary (n x) ++ rest x
  let m := fun x => (input x).length
  let acc := fun x i => unary (min i (n x))
  have len (x) : n x ≤ m x := by simp [m, input, OracleMachine.unary]
  have init : Poly input (fun x => acc x 0) := by simpa [acc] using Poly.constant input []
  let current := fun z : Stack.LoopIndex m =>
    pack (pack (input z.val.1) (unary z.val.2)) (acc z.val.1 z.val.2)
  have go : Poly current (fun z => acc z.val.1 (z.val.2+1)) := by
    have id := Poly.refl current
    have test := id.left.left.getD id.right
    refine (test.ite id.right.succ id.right).congr (fun _ => rfl) (fun z => ?_)
    rcases z with ⟨⟨x,i⟩,hi⟩
    change (if (input x).getD (min i (n x)) false then unary (min i (n x)+1)
      else unary (min i (n x))) = acc x (i+1)
    by_cases lt : i < n x
    · simp [acc, input, OracleMachine.unary, List.getD_eq_getElem?_getD, lt,
        min_eq_left lt.le, List.getElem?_append]
    · simp [acc, input, OracleMachine.unary, List.getD_eq_getElem?_getD,
        min_eq_right (show n x ≤ i by omega), min_eq_right (show n x ≤ i+1 by omega)]
  have size (x) (i) (hi : i < m x) : (acc x i).length ≤ ((input x).length+2)^1 := by
    simp only [acc, unary, List.length_replicate, pow_one]; unfold m at hi; omega
  have all := Poly.ascend (F := acc) (Poly.refl input).length init go size
  exact h.trans (all.congr (fun _ => rfl) (fun x => congrArg unary (min_eq_right (len x))))

variable {fuel : X → ℕ}

theorem set_poly {i : (x : X) → Fin (n x)} {b : X → Bool}
    (q : Poly src (fun x => sequence (qs x)))
    (ix : Poly src (fun x => unary (i x).val)) (v : Poly src (fun x => [b x])) :
    Poly src (fun x => sequence (setBit (qs x) (i x) (b x))) := by
  have units := ((q.append (Poly.constant src [true,false])).append ix).append
    ((Poly.constant src [false]).append v)
  simpa only [sequence_set, List.singleton_append] using (Poly.constant src [true]).append units

theorem ask_poly (P : Program) (ht : Poly src (fun x => unary (fuel x)))
    (hn : Poly src (fun x => unary (n x))) (q : Poly src (fun x => sequence (qs x))) :
    Poly src (fun x => (ask P (fuel x) (qs x)).toList) := by
  have h := (hn.append (Poly.constant src [false])).append q
  exact (Poly.simulate P ht h).left

theorem advance_poly (P : Program) {rs : (x : X) → Record (n x)} {i : (x : X) → Fin (n x)}
    (ht : Poly src (fun x => unary (fuel x))) (hn : Poly src (fun x => unary (n x)))
    (ix : Poly src (fun x => unary (i x).val)) (r : Poly src (fun x => code (rs x))) :
    Poly src (fun x => code (advance P (fuel x) (rs x) (i x))) := by
  have q := r.left
  have bs := r.right
  let a := fun x => ask P (fuel x) (setBit (rs x).query (i x) true)
  have ans : Poly src (fun x => (a x).toList) :=
    ask_poly P ht hn (set_poly q ix (Poly.constant src [true]))
  have v := Poly.classify (·.getD false) ans
  have next := (set_poly q ix v).pair (bs.append v)
  have live := Poly.chooseWord Option.isNone ans (q.pair (Poly.constant src [])) next
  have g := Poly.chooseWord (·.getD false) bs live r
  refine g.congr (fun _ => rfl) (fun x => ?_)
  simp only [code, advance, a]
  rcases (rs x).bits.head? with _ | (_ | _) <;>
    cases ask P (fuel x) (setBit (rs x).query (i x) true) <;> rfl

theorem sequence_poly (h : Poly src (fun x => satInput (n x) (qs x))) :
    Poly src (fun x => sequence (qs x)) := by
  have hn := read_header h
  refine (h.drop hn.succ).congr (fun _ => rfl) (fun x => ?_)
  change (OracleMachine.unary (n x) ++ sequence (qs x)).drop (n x + 1) = _
  have e : (OracleMachine.unary (n x)).length = n x + 1 := by simp [OracleMachine.unary]
  rw [← e, List.drop_left]

end OCT.TapeSAT

namespace OCT.Stack
open TapeSAT

theorem Poly.satSearch {X : Type} {n t : X → ℕ} {qs : (x : X) → SatSearch.Formula (n x)}
    {src : X → Bits} (P : OracleMachine.Program) (ht : Poly src (fun x => unary (t x)))
    (hF : Poly src (fun x => OracleMachine.satInput (n x) (qs x))) :
    Poly src (fun x => run P (t x) (qs x)) := by
  have hn := read_header hF
  let A := fun x k => code (walk P (t x) (qs x) k)
  have init : Poly src (fun x => A x 0) :=
    (sequence_poly hF).pair (Poly.simulate P ht hF).left
  let input := fun z : LoopIndex n =>
    pack (pack (src z.val.1) (unary z.val.2)) (A z.val.1 z.val.2)
  have go : Poly input (fun z => A z.val.1 (z.val.2+1)) := by
    have id := Poly.refl input
    let x := fun z : LoopIndex n => z.val.1
    let i := fun z : LoopIndex n => (⟨z.val.2,z.property⟩ : Fin (n (x z)))
    have h := advance_poly P (i := i) (id.left.left.trans (ht.reindex x))
      (id.left.left.trans (hn.reindex x)) id.left.right id.right
    refine h.congr (fun _ => rfl) (fun z => ?_)
    simp only [A, walk, dite_eq_left z.property, i, x]
  obtain ⟨d,hd⟩ := init.size
  obtain ⟨e,he⟩ := hn.size
  let c := max (1+e) (Nat.log 2 11 + 1) + 1
  have lim (x) (k) (lt : k < n x) : (A x k).length ≤ ((src x).length+2)^(max d (c+e)+1) := by
    let q := (src x).length+2
    have hq : 2 ≤ q := by unfold q; omega
    have a : Resources.Within q d (A x 0).length := (Nat.le_add_right _ 2).trans (hd x)
    have b : Resources.Within q e (n x) := by
      have h := he x
      simp only [unary, List.length_replicate] at h
      exact (Nat.le_add_right _ 2).trans h
    have g := ((Resources.Within.linear hq).mul b).add (Resources.Within.constant hq 11) hq
    exact (walk_size k).trans (a.add (g.mul (b.smaller lt.le)) hq)
  exact (Poly.ascend (F := A) hn init go lim).right

end OCT.Stack

namespace OCT.TapeSAT
open SatSearch (Formula Covers)
open Counter (Sat Width3)
variable {n : ℕ}

def tautology (i : Fin n) := [(i,true),(i,false)]

/-- Include every index without constraining any unused variable. -/
def pad (F : Formula n) := F ++ List.ofFn tautology

@[simp] theorem sat_pad (F : Formula n) (a : Fin n → Bool) : Sat (pad F) a ↔ Sat F a := by
  have h : Sat (List.ofFn tautology) a := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨(i,a i), by cases a i <;> simp [tautology], rfl⟩
  simp [pad,h]

theorem pad_bounds (F : Formula n) (w : Width3 F) :
    Width3 (pad F) ∧ Covers (pad F) ∧ (pad F).length = F.length+n := by
  refine ⟨(Counter.width_append _ _).mpr ⟨w,?_⟩, ?_, by simp [pad]⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    simp [tautology]
  · intro i
    exact ⟨tautology i, List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩),
      (i,true), by simp [tautology],rfl⟩

end OCT.TapeSAT

namespace OCT.Stack
open TapeSAT

theorem Poly.satPad {X : Type} {n : X → ℕ} {qs : (x : X) → SatSearch.Formula (n x)}
    {src : X → Bits} (hn : Poly src (fun x => unary (n x)))
    (h : Poly src (fun x => pack (unary (qs x).length)
      ((qs x).flatMap (OracleMachine.seq OracleMachine.literal)))) :
    Poly src (fun x => OracleMachine.satInput (n x) (pad (qs x))) := by
  let cell := fun (x : X) (i : Fin (n x)) =>
    OracleMachine.seq OracleMachine.literal (tautology i)
  have row : Poly (indexed src) (fun z : Index n => cell z.1 z.2) := by
    have i := Poly.index (src := src) (n := n)
    have p := (Poly.constant _ [true,true,false]).append (i.append (Poly.constant _ [false,true]))
    have q := i.append (Poly.constant _ [false,false])
    refine (p.append q).congr (fun _ => rfl) (fun z => ?_)
    simp [cell, tautology, OracleMachine.seq, OracleMachine.literal, OracleMachine.unary,
      unary, List.append_assoc]
  have suffix := hn.flatten (f := cell) row
  have sep := Poly.constant src [false]
  have headers := (hn.append sep).append ((h.left.add hn).append sep)
  refine (headers.append (h.right.append suffix)).congr (fun _ => rfl) (fun x => ?_)
  simp only [OracleMachine.satInput, pad, OracleMachine.seq, List.length_append,
    List.length_ofFn, List.flatMap, List.map_append, List.flatten_append, List.map_ofFn, OracleMachine.unary,
    unary, List.append_assoc, cell, Function.comp_def]

end OCT.Stack
