import OCT.OracleMachine
import OCT.TapeEmit
import OCT.TapeMatrix

/-! A numerical SAT stream with the clause count stored separately. The
body already uses the SAT machine's self-delimiting literal format. -/

namespace OCT.Stack
open Counter

def rawLit (p : Nat × Bool) : Bits := OracleMachine.unary p.1 ++ [p.2]
def rawBody (F : CNF Nat) := F.flatMap (OracleMachine.seq rawLit)
def cnfCode (F : CNF Nat) := pack (unary F.length) (rawBody F)

theorem cnfCode_index {n : Nat} (F : SatSearch.Formula n) :
    cnfCode (Counter.rename Fin.val F) =
      pack (unary F.length) (F.flatMap (OracleMachine.seq OracleMachine.literal)) := by
  simp only [cnfCode, rawBody, Counter.rename, List.flatMap_map,
    OracleMachine.seq, List.length_map]
  rfl

variable {X : Type} {src : X → Bits} {F G : X → CNF Nat}

theorem Poly.cnfAppend (h : Poly src (fun x => cnfCode (F x)))
    (g : Poly src (fun x => cnfCode (G x))) :
    Poly src (fun x => cnfCode (F x ++ G x)) := by
  simpa only [cnfCode, rawBody, List.length_append, List.flatMap_append] using
    (h.left.add g.left).pair (h.right.append g.right)

private theorem bodies (rows : List (CNF Nat)) :
    (rows.map rawBody).flatten = rawBody rows.flatten := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp only [List.map_cons,List.flatten_cons,ih,rawBody,List.flatMap_append]

private theorem counts (rows : List (CNF Nat)) :
    (rows.map (fun F => unary F.length)).flatten = unary rows.flatten.length := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [List.map_cons,List.flatten_cons,ih,List.length_append,unary,List.replicate_add]

theorem Poly.cnfFlatten {n : X → Nat} {f : (x : X) → Fin (n x) → CNF Nat}
    (count : Poly src (fun x => unary (n x)))
    (word : Poly (indexed src) (fun z : Index n => cnfCode (f z.1 z.2))) :
    Poly src (fun x => cnfCode (List.ofFn (f x)).flatten) := by
  have h := count.flatten (f := fun x i => unary (f x i).length) word.left
  have g := count.flatten (f := fun x i => rawBody (f x i)) word.right
  refine (h.pair g).congr (fun _ => rfl) ?_
  intro x
  rw [List.ofFn_comp' (f x) (fun a => unary a.length), List.ofFn_comp' (f x) rawBody,
    counts,bodies]
  rfl

def litCode (c : List (Nat × Bool)) := pack (unary c.length) (c.flatMap rawLit)

theorem Poly.cnfLit {a : X → Nat} {b : X → Bool} {c : X → List (Nat × Bool)}
    (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => [b x]))
    (hc : Poly src (fun x => litCode (c x))) :
    Poly src (fun x => litCode ((a x,b x)::c x)) :=
  hc.left.succ.pair (((ha.append (Poly.constant src [false])).append hb).append hc.right)

theorem Poly.cnfClause {c : X → List (Nat × Bool)}
    (hc : Poly src (fun x => litCode (c x))) :
    Poly src (fun x => cnfCode [c x]) := by
  refine ((Poly.constant src (unary 1)).pair
    ((hc.left.append (Poly.constant src [false])).append hc.right)).congr (fun _ => rfl) ?_
  intro x
  simp [cnfCode,rawBody,OracleMachine.seq,OracleMachine.unary]

theorem Poly.unitClause {a : X → Nat} {b : X → Bool}
    (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => [b x])) :
    Poly src (fun x => cnfCode [[(a x,b x)]]) :=
  (ha.cnfLit hb (Poly.constant src (litCode []))).cnfClause

theorem Poly.twoClause {a b : X → Nat} (p q : Bool)
    (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x))) :
    Poly src (fun x => cnfCode [[(a x,p),(b x,q)]]) :=
  (ha.cnfLit (Poly.constant src [p])
    (hb.cnfLit (Poly.constant src [q]) (Poly.constant src (litCode [])))).cnfClause

theorem Poly.threeClause {a b c : X → Nat} (p q r : Bool)
    (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x)))
    (hc : Poly src (fun x => unary (c x))) :
    Poly src (fun x => cnfCode [[(a x,p),(b x,q),(c x,r)]]) :=
  (ha.cnfLit (Poly.constant src [p])
    (hb.cnfLit (Poly.constant src [q])
      (hc.cnfLit (Poly.constant src [r]) (Poly.constant src (litCode []))))).cnfClause

theorem Poly.gate {a b c : X → Nat} (op : Bool → Bool → Bool)
    (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x)))
    (hc : Poly src (fun x => unary (c x))) :
    Poly src (fun x => cnfCode (Counter.gate (a x) (b x) (c x) op)) := by
  let row (p q : Bool) := Poly.threeClause p q (op (!p) (!q)) ha hb hc
  exact ((row true true).cnfAppend (row true false)).cnfAppend
    ((row false true).cnfAppend (row false false))

theorem Poly.fullAdder {a b r o : X → Nat}
    (ha : Poly src (fun x => unary (a x))) (hb : Poly src (fun x => unary (b x)))
    (hr : Poly src (fun x => unary (r x))) (ho : Poly src (fun x => unary (o x))) :
    Poly src (fun x => cnfCode (adder (a x) (b x) (r x) (o x))) :=
  ((((Poly.gate Bool.xor ha hb ho).cnfAppend (Poly.gate Bool.and ha hb ho.succ)).cnfAppend
    (Poly.gate Bool.and ho hr ho.succ.succ)).cnfAppend
    (Poly.gate Bool.xor ho hr ho.succ.succ.succ)).cnfAppend
    (Poly.gate Bool.or ho.succ ho.succ.succ ho.succ.succ.succ.succ)

end OCT.Stack
