import Std

/-! The separator argument of §3, up to the application of Menger.
Reachability includes the surviving sources. A path to the sink-only copy
of x exists exactly when a predecessor of x is reachable. -/
namespace OCT.Closest

variable {V : Type}
variable (edge : V → V → Prop) (sources : V → Prop)

inductive Reach (deleted : V → Prop) : V → Prop
  | start {v} : sources v → ¬ deleted v → Reach deleted v
  | step {u v} : Reach deleted u → edge u v → ¬ deleted v → Reach deleted v

def Cut (sinks deleted : V → Prop) : Prop :=
  ∀ v, Reach edge sources deleted v → ¬ sinks v

private theorem transfer {X Y : V → Prop}
    (avoids : ∀ v, Reach edge sources Y v → ¬ X v) :
    ∀ v, Reach edge sources Y v → Reach edge sources X v := by
  intro v path
  induction path with
  | start p h => exact .start p (avoids _ (.start p h))
  | step prev e h ih => exact .step ih e (avoids _ (.step prev e h))

theorem predecessor {sinks X : V → Prop} {x : V} (hx : ¬ sources x)
    (separates : Cut edge sources sinks X)
    (needed : ¬ Cut edge sources sinks (fun v => X v ∧ v ≠ x)) :
    ∃ u, Reach edge sources X u ∧ edge u x := by
  apply Classical.byContradiction
  intro none
  apply needed
  intro v path
  apply separates
  induction path with
  | @start v p h =>
    exact .start p (fun hX => h ⟨hX, fun eq => hx (eq ▸ p)⟩)
  | @step u v prev e h ih =>
    exact .step ih e (fun hX => h ⟨hX, fun eq => none ⟨u, ih, eq ▸ e⟩⟩)

/- On a finite network, take allowed Y to mean size Y ≤ size X.
Minimality of the reachable side under inclusion follows by minimizing
its cardinality among allowed cuts. -/
theorem extra_target {sinks X : V → Prop} (allowed : (V → Prop) → Prop)
    (separates : Cut edge sources sinks X)
    (closest : ∀ Y, allowed Y → Cut edge sources sinks Y →
      (∀ v, Reach edge sources Y v → Reach edge sources X v) →
      (∀ v, Reach edge sources X v → Reach edge sources Y v))
    {x : V} (hx : ¬ sources x)
    (needed : ¬ Cut edge sources sinks (fun v => X v ∧ v ≠ x))
    (Y : V → Prop) (ok : allowed Y)
    (blocksX : Cut edge sources X Y) :
    ∃ u, Reach edge sources Y u ∧ edge u x := by
  have sub := transfer edge sources blocksX
  have blocks : Cut edge sources sinks Y := fun v path => separates v (sub v path)
  obtain ⟨u, path, e⟩ := predecessor edge sources hx separates needed
  exact ⟨u, closest Y ok blocks sub u path, e⟩

#print axioms extra_target
end OCT.Closest
