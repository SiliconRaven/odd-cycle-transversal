import OCT.Counter

/-! The budget compiler with numerical wire names. Each step consumes
at least one unit of the original reserve, and emits at most five gates. -/

namespace OCT.Counter

def names (a : α → Nat) (first : Nat) : Wire α n → Nat
  | .inl x => a x
  | .inr i => first + i.val

theorem rename_comp (a : α → β) (b : β → γ) (F : CNF α) :
    rename b (rename a F) = rename (b ∘ a) F := by
  simp [rename, List.map_map, Function.comp_def]

private theorem rename_append (a : α → β) (F G : CNF α) :
    rename a (F ++ G) = rename a F ++ rename a G := List.map_append ..

private def flat (a : α → Nat) (o : Nat) {t : Task α} (e : Encoding t n) :=
  rename (names a o) e.clauses

private theorem flat_cast {t : Task α} (a : α → Nat) (o : Nat) (e : Encoding t m)
    (h : n = m) (he : Encoding t n = Encoding t m) :
    flat a o (he.mpr e) = flat a o e := by cases h; rfl

private theorem flat_splice {t : Task α} {q : Task (Wire α d)}
    (a : α → Nat) (o : Nat) (F : CNF (Wire α d))
    hw hs (tail : Encoding q n) visits hv hr hq :
    flat a o (splice (t := t) F hw hs tail visits hv hr hq) =
      rename (names a o) F ++ flat (names a o) (o+d) tail := by
  unfold flat splice
  dsimp only
  rw [rename_append, rename_comp, rename_comp]
  congr 2
  · funext i; cases i <;> rfl
  · funext i
    rcases i with (_|_) | j
    · rfl
    · rfl
    · simp [names, Nat.add_assoc]

private def Task.map (a : α → Nat) : Task α → Task Nat
  | .start xs k => .start (xs.map a) k
  | .column xs ys r k => .column (xs.map a) (ys.map a) (a r) k

def adder (x y r o : Nat) : CNF Nat :=
  gate x y o Bool.xor ++ gate x y (o+1) Bool.and ++
  gate o r (o+2) Bool.and ++ gate o r (o+3) Bool.xor ++ gate (o+1) (o+2) (o+4) Bool.or

/-- Empty starts remain empty for all remaining ticks. -/
def tick (o : Nat) : Task Nat → Task Nat × Nat × CNF Nat
  | .start [] _ => (.start [] 0, o, [])
  | .start [x] k => (.start [] 0, o, if k = 0 then [[(x, false)]] else [])
  | .start (x::y::xs) k => (.column (x::y::xs) [] o (k/2), o+1, [[(o,decide (k%2=0))]])
  | .column [] ys _ k => (.start ys k, o, [])
  | .column [x] ys r k => (.start (o::ys) k, o+1, gate x r o Bool.and)
  | .column (x::y::xs) ys r k => (.column xs ((o+4)::ys) (o+3) k, o+5, adder x y r o)

def emit : Nat → Nat → Task Nat → CNF Nat
  | 0, _, _ => []
  | i+1, o, t =>
    let (q,p,F) := tick o t
    F ++ emit i p q

@[simp] private theorem emit_empty (i o k : Nat) : emit i o (.start [] k) = [] := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih => simp [emit,tick,ih]

private theorem emit_eq (i : Nat) {α : Type} (a : α → Nat) (o : Nat) (t : Task α)
    (n : Nat) (hn : t.reserve ≤ n) (hi : t.reserve ≤ i) :
    flat a o (compile t n hn) = emit i o (t.map a) := by
  induction i generalizing α a o t n with
  | zero =>
    cases t with
    | column => simp [Task.reserve] at hi
    | start xs k =>
      cases xs with
      | nil => rw [compile]; rfl
      | cons => simp [Task.reserve] at hi
  | succ i ih =>
    rcases t with ⟨xs,k⟩ | ⟨xs,ys,r,k⟩
    · rcases xs with _ | ⟨x, _| ⟨y,xs⟩⟩
      · rw [compile]; simp [Task.map,flat,rename]
      · cases k <;> rw [compile] <;> simp [flat,rename,Task.map,emit,tick,names]
      · rw [compile.eq_4]
        dsimp only
        erw [flat_cast a o _ (show n = 1 + (n-1) by simp [Task.reserve] at hn; omega), flat_splice, ih]
        · simp [emit,tick,Task.map,names,rename,Function.comp_def]
        · simp [Task.reserve] at hi ⊢; omega
    · rcases xs with _ | ⟨x, _ | ⟨y,xs⟩⟩
      · rw [compile.eq_5]
        change flat a o (compile (.start ys k) n _) = _
        rw [ih]
        · simp [emit, tick, Task.map]
        · simp [Task.reserve] at hi ⊢; omega
      · rw [compile.eq_6]
        dsimp only
        erw [flat_cast a o _ (show n = 1 + (n-1) by simp [Task.reserve] at hn; omega), flat_splice, ih]
        · simp [emit,tick,Task.map,names,rename,gate,Function.comp_def]
        · simp [Task.reserve] at hi ⊢; omega
      · rw [compile.eq_7]
        dsimp only
        erw [flat_cast a o _ (show n = 5 + (n-5) by simp [Task.reserve] at hn; omega), flat_splice, ih]
        · simp [emit,tick,Task.map,names,Function.comp_def]
          rfl
        · simp [Task.reserve] at hi ⊢; omega

theorem emit_formula {α : Type} (xs : List α) (k o : Nat) (a : α → Nat) :
    rename (names a o) (formula xs k) = emit (20*xs.length) o (.start (xs.map a) k) :=
  emit_eq (20*xs.length) a o (.start xs k) _ (Nat.le_refl _) (Nat.le_refl _)

end OCT.Counter
