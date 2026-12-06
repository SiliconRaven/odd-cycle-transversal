import OCT.TapeLists
import OCT.TapeSAT
import OCT.TapeSigned
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Complexity.Problems.SAT

/-! Keep the same variables and clauses when converting to the Cslib 3-SAT input. -/
namespace OCT.SatCodec

open Cslib.Logic.PL (CNF Clause)
open Cslib.Encoding (encList encProd encNat encBool delimit)
open Cslib.Complexity (encCNF)
open SatSearch (Formula)

variable {n : ℕ} {F : Formula n}

def toCNF (F : Formula n) : CNF ℕ := CNF.relabel Fin.val F

theorem covers (c : SatSearch.Covers F) : (toCNF F).vars.toFinset = Finset.range n := by
  rw [toCNF, CNF.vars_relabel]
  ext i
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact j.isLt
  · intro hi
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨d,hd,⟨k,b⟩,hb,e⟩ := c j
    change k = j at e
    subst k
    exact ⟨j, CNF.mem_vars.mpr ⟨d,hd,b,hb⟩,rfl⟩

theorem numVars (c : SatSearch.Covers F) : (toCNF F).numVars = n := by
  rw [CNF.numVars, covers c, Finset.card_range]

theorem width (w : Counter.Width3 F) : ∀ c ∈ toCNF F, c.length ≤ 3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa [Clause.relabel] using w d hd

theorem satisfiable (F : Formula n) : (toCNF F).Satisfiable ↔ ∃ a, Counter.Sat F a := by
  rw [toCNF, CNF.satisfiable_relabel Fin.val_injective]
  simp only [CNF.Satisfiable, CNF.eval_eq_true_iff, Clause.eval_eq_true_iff, Counter.Sat]

open Stack (Bits Poly pack words unary LoopIndex Index indexed)
open OracleMachine (seq)

private abbrev Reads {α : Type} (input output : α → Bits) : Prop :=
  Poly (fun z : α × Bits => input z.1 ++ z.2) (fun z => pack (output z.1) z.2)

variable {α X : Type} {f g : α → Bits} {src : X → Bits}

private theorem readNum : Reads OracleMachine.unary unary := by
  let s := fun z : ℕ × Bits => OracleMachine.unary z.1 ++ z.2
  have id := Poly.refl s
  have h := TapeSAT.read_header id
  apply (h.pair (id.drop h.succ)).congr (fun _ => rfl)
  intro z
  have e : z.1 + 1 = (OracleMachine.unary z.1).length := by simp [OracleMachine.unary]
  simp only [s, e, List.drop_left]

private theorem pack_eq (a b : Bits) : pack a b = delimit a ++ b := by
  simp [pack, delimit, List.append_assoc]

private theorem encList_eq (e : α ↪ Bits) (l : List α) : encList e l = words (l.map e) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [words, pack_eq, ih]

private def inputLit (l : ℕ × Bool) := OracleMachine.unary l.1 ++ [l.2]

private theorem readLit : Reads inputLit (encProd encNat encBool) := by
  have h := readNum.reindex (fun z : (ℕ × Bool) × Bits => (z.1.1,z.1.2 :: z.2))
  have v := h.left.intNatCast.tail
  have b := Poly.classify (·.getD false) h.right
  apply ((v.pair b).pair h.right.tail).congr
  · intro z
    simp [inputLit, List.append_assoc]
  · exact fun z => congrArg (fun l => pack l z.2) (pack_eq z.1.1.bits [z.1.2])

private def suffix (f : α → Bits) (l : List α) (tail : Bits) (i : ℕ) :=
  (l.drop i).flatMap f ++ tail

private theorem suffix_step (l : List α) (tail : Bits) (i : ℕ) (lt : i < l.length) :
    suffix f l tail i = f l[i] ++ suffix f l tail (i+1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons lt, List.flatMap_cons, List.append_assoc]

private theorem Reads.skip (h : Reads f g) {l : X → List α} {r : X → Bits} {n : X → ℕ}
    (bits : Poly src (fun x => (l x).flatMap f ++ r x))
    (count : Poly src (fun x => unary (n x))) (lim : ∀ x, n x ≤ (l x).length) :
    Poly src (fun x => suffix f (l x) (r x) (n x)) := by
  let A := fun x i => suffix f (l x) (r x) i
  obtain ⟨d,hd⟩ := bits.size
  apply Poly.iterate (F := A) (d := d) (count.pair bits)
  · let el := fun z : LoopIndex n => ((l z.val.1)[z.val.2]'(z.property.trans_le (lim _)),
      A z.val.1 (z.val.2+1))
    apply (h.reindex el).right.congr _ (fun _ => rfl)
    exact fun z => (suffix_step _ _ _ (z.property.trans_le (lim _))).symm
  · intro x i _
    have he := hd x
    rw [← List.take_append_drop i (l x), List.flatMap_append] at he
    simp only [A, suffix, List.length_append] at he ⊢
    omega

/-- Convert a length-prefixed sequence and leave the following bits untouched. -/
private theorem Reads.list {g : α ↪ Bits} (h : Reads f g) : Reads (seq f) (encList g) := by
  let s := fun z : List α × Bits => seq f z.1 ++ z.2
  let n := fun z : List α × Bits => z.1.length
  have header : Poly s (fun z => pack (unary (n z)) (z.1.flatMap f ++ z.2)) := by
    apply (readNum.reindex (fun z : List α × Bits => (n z,z.1.flatMap f ++ z.2))).congr _
      (fun _ => rfl)
    exact fun z => (List.append_assoc ..).symm
  have rest := h.skip header.right header.left (fun _ => le_rfl)
  let cell := fun (z : List α × Bits) (i : Fin (n z)) => g z.1[i.val]
  have item : Poly (indexed s) (fun z : Index n => cell z.1 z.2) := by
    have id := Poly.refl (indexed (n := n) s)
    have b := id.left.trans (header.right.reindex (fun z : Index n => z.1))
    have start := h.skip b id.right (fun z => z.2.isLt.le)
    let el := fun z : Index n => (z.1.1[z.2.val], suffix f z.1.1 z.1.2 (z.2.val+1))
    apply start.trans
    apply (h.reindex el).left.congr _ (fun _ => rfl)
    exact fun z => (suffix_step _ _ _ z.2.isLt).symm
  apply ((header.left.ofFnWords (f := cell) item).pair rest).congr (fun _ => rfl)
  intro z
  simp [suffix, n, cell, encList_eq]

/-- One fixed program converts all SAT inputs, even without a width bound. -/
theorem poly {n : X → ℕ} {F : (x : X) → Formula (n x)}
    (h : Poly src (fun x => OracleMachine.satInput (n x) (F x))) :
    Poly src (fun x => encCNF (toCNF (F x))) := by
  apply (TapeSAT.sequence_poly h).trans
  apply (readLit.list.list.reindex (fun x => (toCNF (F x),[]))).left.congr _ (fun _ => rfl)
  intro x
  simp [toCNF, CNF.relabel, Clause.relabel, TapeSAT.sequence, seq, List.flatMap_map, inputLit]
  rfl

end OCT.SatCodec
