import OCT.TapeGuard
import OCT.TapeNetwork
import OCT.TapeBranch

/-! A bounded trial processes the full graph with one fixed parameter
index and one time slice per SAT query. Inconclusive and negative
answers remain distinct throughout. -/
namespace OCT.Tape
open Stack

structure Batch where
  n : ℕ
  graph : GraphInput n
  k : ℕ
  i : ℕ
  t : ℕ
  scheduled : i ≤ Nat.log 2 (k+1)

def Batch.code (x : Batch) : Bits :=
  pack (pack (unary x.n) (matrix (Closure.read x.graph.edges)))
    (pack (unary x.k) (pack (unary x.i) (unary x.t)))

abbrev Vertex (x : Batch) := Fin x.n
abbrev Sol (x : Batch) := Iterative.Solution (Vertex x)
abbrev Reply (x : Batch) := Option (Option (Sol x))

def mask {n} (s : Finset (Fin n)) := List.ofFn fun i => decide (i ∈ s)
def cert {x : Batch} (v : Sol x) := pack (mask v.1) (List.ofFn v.2)
def reply {x : Batch} : Reply x → Bits
  | none => []
  | some none => [false]
  | some (some a) => true :: cert a

theorem reply_length {x : Batch} (s : Reply x) : (reply s).length ≤ 3*x.n+2 := by
  rcases s with _ | (_ | a) <;> simp [reply, cert, mask]
  omega

def Accurate (x : Batch) (S : Finset (Vertex x)) (s : Reply x) :=
  (∀ a, s = some (some a) → Iterative.Valid x.graph.graph S x.k a) ∧
    (s = some none → ¬ ∃ a, Iterative.Valid x.graph.graph S x.k a)

def Timely (c e : ℕ) (f : ℕ → ℝ) (x : Batch) :=
  Adaptive.deadline x.k x.n c e f x.i ≤ x.t

structure Call where
  x : Batch
  S : Finset (Vertex x)
  seed : Sol x
  valid : Iterative.Valid x.graph.graph S (x.k+1) seed
  full : seed.1.card = x.k+1

namespace Call
def code (p : Call) := pack p.x.code (pack (mask p.S) (cert p.seed))
abbrev W (p : Call) := ↥p.seed.1
abbrev H (p : Call) := ↥(p.S \ p.seed.1)
theorem proper (p : Call) : ∀ u v, p.x.graph.graph.Adj u v →
    u ∈ p.S \ p.seed.1 → v ∈ p.S \ p.seed.1 → p.seed.2 u ≠ p.seed.2 v :=
  fun u v h uv vv => p.valid.2.2 u v h
    (Finset.mem_sdiff.mp uv).1 (Finset.mem_sdiff.mp vv).1
    (Finset.mem_sdiff.mp uv).2 (Finset.mem_sdiff.mp vv).2
def G (p : Call) : Instance p.W p.H :=
  Iterative.split p.x.graph.graph p.S p.seed.1 p.seed.2 p.proper
instance (p : Call) : DecidableRel p.G.inside := fun i j => inferInstanceAs
  (Decidable (p.x.graph.graph.Adj i.val j.val))
instance (p : Call) : DecidableRel p.G.outside := fun i j => inferInstanceAs
  (Decidable (p.x.graph.graph.Adj i.val j.val))
instance (p : Call) : DecidableRel p.G.cross := fun i j => inferInstanceAs
  (Decidable (p.x.graph.graph.Adj i.val j.val))
theorem hg (p : Call) : Network.Enumerates p.G := Iterative.enumerates_split ..
theorem hm (p : Call) : Fintype.card p.W = p.x.k+1 := by simpa [W] using p.full
theorem feasible (p : Call) :
    solves p.G p.x.k ↔ ∃ a, Iterative.Valid p.x.graph.graph p.S p.x.k a :=
  Iterative.split_iff p.seed.1 p.valid.1 p.seed.2 p.proper
end Call

/-- Interface to one step. A proof of Poly provides a *single program*
on encoded inputs. It is not a per-instance choice of programs. -/
structure Compressor (c e : ℕ) (f : ℕ → ℝ) where
  ans : (z : Call) → Reply z.x
  correct : ∀ z, Accurate z.x z.S (ans z)
  ready : ∀ z, Timely c e f z.x → ans z ≠ none
  poly : Poly Call.code (fun z => reply (ans z))

def front (x : Batch) (j : ℕ) : Finset (Vertex x) :=
  Finset.univ.filter fun u => u.val < j

@[simp] theorem front_zero (x : Batch) : front x 0 = ∅ := by simp [front]
@[simp] theorem front_all (x : Batch) : front x x.n = Finset.univ := by
  ext u
  simp [front]
theorem front_succ (x : Batch) (v : Vertex x) :
    front x (v.val+1) = insert v (front x v.val) := by
  ext w
  simp [front, Fin.ext_iff]
  omega

def enlarge {x : Batch} (v : Vertex x) (s : Sol x) : Sol x := (insert v s.1,s.2)

structure State (c e : ℕ) (f : ℕ → ℝ) (x : Batch) (j : ℕ) where
  result : Reply x
  valid : Accurate x (front x j) result
  ready : Timely c e f x → result ≠ none

variable {c e : ℕ} {f : ℕ → ℝ} (p : Compressor c e f)

def extend (x : Batch) (v : Vertex x) (a : Sol x)
    (h : Iterative.Valid x.graph.graph (front x v) x.k a) : State c e f x (v.val+1) := by
  let s := enlarge v a
  have good : Iterative.Valid x.graph.graph (front x (v.val+1)) (x.k+1) s := by
    rw [front_succ]
    exact h.enlarge v
  if full : s.1.card = x.k+1 then
    let z := Call.mk x (front x (v.val+1)) s good full
    exact ⟨p.ans z,p.correct z,p.ready z⟩
  else
    have small : s.1.card ≤ x.k := by have := good.2.1; omega
    exact ⟨some (some s), ⟨by simpa using show Iterative.Valid _ _ _ s from
      ⟨good.1,small,good.2.2⟩, by simp⟩, by simp⟩

def advance (x : Batch) (v : Vertex x) (s : State c e f x v.val) : State c e f x (v.val+1) :=
  match eq : s.result with
  | none => ⟨none, by simp [Accurate], fun h => (s.ready h eq).elim⟩
  | some none => ⟨some none, ⟨by simp, by
      rintro _ ⟨a,ha⟩
      rw [front_succ] at ha
      exact s.valid.2 eq ⟨_,ha.restrict (Finset.subset_insert v _)⟩⟩, by simp⟩
  | some (some a) => extend p x v a (s.valid.1 a eq)

def states (x : Batch) : (j : ℕ) → State c e f x j
  | 0 => ⟨some (some (∅,fun _ => false)), by simp [Accurate,Iterative.Valid], by simp⟩
  | j+1 =>
    if h : j < x.n then advance p x ⟨j,h⟩ (states x j)
    else
      let s := states x j
      ⟨s.result, by
        have eq : front x (j+1) = front x j := by
          ext u; simp [front]; have := u.isLt; omega
        rw [eq]; exact s.valid, s.ready⟩

end OCT.Tape
