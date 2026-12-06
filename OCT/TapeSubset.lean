import OCT.TapeLists
import OCT.Tabulate

namespace OCT.Stack

theorem onOrdered_strictMono (U : Type) [Fintype U] [LinearOrder U] :
    StrictMono (Weights.onOrdered U) := by
  intro i j h
  exact (Finset.univ.sortedLT_sort.strictMono_get h)

variable {X : Type} {src : X → Bits} {m n : X → ℕ}

/-- Enumerate the positions of all set bits in ascending order. -/
theorem Poly.subindices {keep : (x : X) → Fin (n x) → Bool}
    {e : (x : X) → Fin (m x) → Fin (n x)}
    (h : Poly src (fun x => List.ofFn (keep x)))
    (hm : ∀ x, StrictMono (e x)) (hr : ∀ x i, keep x i = true ↔ i ∈ Set.range (e x)) :
    Poly src (fun x => words (List.ofFn fun i => unary (e x i).val)) := by
  let all x := List.ofFn fun i : Fin (n x) => unary i.val
  have hn : Poly src (fun x => unary (n x)) := by simpa only [List.length_ofFn] using h.length
  have ha : Poly src (fun x => words (all x)) := hn.ofFnWords Poly.index
  let p (x : X) (bs : Bits) := (List.ofFn (keep x)).getD bs.length false
  let input (z : Element all) := pack (src z.val.1) z.val.2
  have test : Poly input (fun z => [p z.val.1 z.val.2]) :=
    ((Poly.refl input).left.trans (h.reindex fun z : Element all => z.val.1)).getD
      (Poly.refl input).right.length
  refine (ha.filterWords (p := p) test).congr (fun _ => rfl) ?_
  intro x
  have he : ((List.finRange (n x)).filter (keep x)) = List.ofFn (e x) := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · exact (List.sortedLT_finRange _).pairwise.filter _
    · exact List.pairwise_ofFn.mpr (hm x)
    · intro i
      simp [hr, Set.mem_range]
  simp only [all, List.ofFn_eq_map, List.filter_map]
  have hp : (p x ∘ fun i : Fin (n x) => unary i.val) = keep x := by
    funext i
    simp only [Function.comp_apply, p, unary, List.length_replicate, getD_ofFn]
  rw [hp, he, List.ofFn_eq_map, List.map_map]
  rfl

theorem Poly.getIndex {e : (x : X) → Fin (m x) → Fin (n x)} {i : (x : X) → Fin (m x)}
    (h : Poly src (fun x => words (List.ofFn fun k => unary (e x k).val)))
    (hi : Poly src (fun x => unary (i x).val)) :
    Poly src (fun x => unary (e x (i x)).val) := by
  refine (h.getWord hi).congr (fun _ => rfl) ?_
  intro x
  simp [List.getD_eq_getElem?_getD, (i x).isLt]

end OCT.Stack
