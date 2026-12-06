import OCT.TapeMatrix

namespace OCT.Stack

variable {X : Type} {src : X → Bits} {n : X → ℕ}

/-- Emit a bit for each accepting index and test whether the result is empty. -/
theorem Poly.anyFin {p : (x : X) → Fin (n x) → Bool}
    (count : Poly src (fun x => unary (n x)))
    (cell : Poly (indexed src) (fun z : Index n => [p z.1 z.2])) :
    Poly src (fun x => [decide (∃ i, p x i = true)]) := by
  let f (x : X) (i : Fin (n x)) : Bits := if p x i then [true] else []
  have h := count.flatten (f := f) (cell.ite (Poly.constant _ [true]) (Poly.constant _ []))
  refine (h.classify Option.isSome).congr (fun _ => rfl) ?_
  intro x
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  have hnil : (List.ofFn (f x)).flatten = [] ↔ ∀ i, p x i = false := by
    simp [f, List.flatten_eq_nil_iff]
  simp [hnil]

end OCT.Stack
