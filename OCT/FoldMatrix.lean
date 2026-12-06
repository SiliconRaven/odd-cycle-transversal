import Mathlib.Data.Matrix.Basic

/-! Entries of the geometric sampling matrix for a bipartite support relation.
Column intervals are followed by row intervals on the same geometric sequence. -/

namespace OCT.Fold

def height (n t : ℕ) := t + 2*n

def width (n t : ℕ) := n*(t+n)+1

def entry (n t u h v a : ℕ) : ℤ :=
  let j := n * width n t + u * height n t + h
  (2:ℤ)^(j*a) * ∏ i ∈ Finset.range (width n t), ((2:ℤ)^j - 2^(v * width n t + i))

def matrix {U V : Type*} {n : ℕ} (t : ℕ) (u : U ↪ Fin n) (v : V ↪ Fin n)
    (E : U → V → Prop) [DecidableRel E] : Matrix (U × Fin (height n t)) (V × Fin t) ℤ :=
  fun r c => if E r.1 c.1 then entry n t (u r.1) r.2 (v c.1) c.2 else 0

end OCT.Fold
