import OCT.Stack

/-! Linear-time stack routines. Only the stated registers change. -/
namespace OCT.Stack

variable {R : Type} [DecidableEq R]

def clear (i : R) : Cmd R := .loop i (.pop i)

theorem clear_run (s : Store R) (i : R) :
    Within (clear i) s (put s i []) (2 * (s i).length + 1) := by
  generalize ei : s i = a
  induction a generalizing s with
  | nil =>
    rw [← ei, put, Function.update_eq_self]
    exact ⟨1, by omega, .done ei⟩
  | cons x xs ih =>
    obtain ⟨n, hn, run⟩ := ih (put s i (s i).tail) (by simp [put, ei])
    refine ⟨1 + 1 + n, by simp; omega, ?_⟩
    simpa [put, clear] using Exec.more (by simp [ei]) (.pop s i) run

/-- Consume a bit and execute one of two statically selected commands. -/
private def readBit (i : R) (f : Bool → Cmd R) : Cmd R :=
  .branch i .skip (.seq (.pop i) (f false)) (.seq (.pop i) (f true))

private theorem readBit_run {i : R} {f : Bool → Cmd R} {s t : Store R}
    {x xs n} (ei : s i = x :: xs) (run : Exec (f x) (put s i xs) t n) :
    Exec (readBit i f) s t (1 + (1 + n)) := by
  apply Exec.branch
  have pop : Exec (.pop i) s (put s i xs) 1 := by simpa [ei] using Exec.pop s i
  cases x <;> simpa [ei, pick] using pop.seq run

/-- Reverse the source onto the destination, preserving the existing suffix. -/
def rev (i j : R) : Cmd R := .loop i (readBit i (.push j))

theorem rev_run (s : Store R) {i j : R} (ij : i ≠ j) :
    Within (rev i j) s (put (put s i []) j ((s i).reverse ++ s j))
      (5 * (s i).length + 1) := by
  generalize ei : s i = a
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
    rw [← ei, put, put, Function.update_eq_self, Function.update_eq_self]
    exact ⟨1, le_rfl, .done ei⟩
  | cons x xs ih =>
    let t := put (put s i xs) j (x :: s j)
    have step : Exec (readBit i (.push j)) s t 4 := by
      apply readBit_run ei (n := 2)
      simpa [t, put, ij.symm] using Exec.push (put s i xs) j x
    obtain ⟨n, hn, run⟩ := ih t (by simp [t, put, ij])
    refine ⟨1 + 4 + n, by simp; omega, ?_⟩
    have eq : put (put t i []) j (xs.reverse ++ t j) =
        put (put s i []) j ((x :: xs).reverse ++ s j) := by
      funext k
      simp [t, put, Function.update_apply, List.append_assoc]
      grind
    rw [← eq]
    exact .more (by simp [ei]) step run

@[simp] theorem pack_nil (b : Bits) : pack [] b = false :: b := rfl

@[simp] theorem pack_cons (x : Bool) (a b : Bits) :
    pack (x :: a) b = true :: x :: pack a b := by simp [pack]

@[simp] theorem pack_length (a b : Bits) :
    (pack a b).length = 2 * a.length + 1 + b.length := by
  induction a with
  | nil => simp; omega
  | cons x a ih => simp [ih]; omega

/-- The single bit on j keeps the loop running until the separator. -/
private def decodeStep (i j h : R) : Cmd R :=
  readBit i (fun flag => if flag then readBit i (.push h) else .pop j)

private theorem decode_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (ej : s j = [true]) {a b : Bits} (ei : s i = pack a b) :
    Within (.loop j (decodeStep i j h)) s
      (put (put (put s i b) j []) h (a.reverse ++ s h)) (7 * a.length + 5) := by
  induction a generalizing s with
  | nil =>
    let t := put (put s i b) j []
    have step : Exec (decodeStep i j h) s t 3 := by
      apply readBit_run (ei.trans (pack_nil b)) (n := 1)
      simpa [t, put, ij.symm, ej] using Exec.pop (put s i b) j
    have e : put t h ([].reverse ++ s h) = t := by
      have : t h = s h := by simp [t, put, ih.symm, jh.symm]
      simp [← this, put]
    rw [e]
    exact ⟨5, le_rfl, .more (by simp [ej]) step (.done (by simp [t, put]))⟩
  | cons x xs ind =>
    let t := put (put s i (pack xs b)) h (x :: s h)
    have step : Exec (decodeStep i j h) s t 6 := by
      apply readBit_run (ei.trans (pack_cons x xs b)) (n := 4)
      apply readBit_run (x := x) (xs := pack xs b) (n := 2) (by simp [put])
      simpa [t, put, ih.symm] using Exec.push (put s i (pack xs b)) h x
    obtain ⟨n, hn, run⟩ := ind t (by simp [t, put, jh, ij.symm, ej])
      (by simp [t, put, ih])
    have e : put (put (put t i b) j []) h (xs.reverse ++ t h) =
        put (put (put s i b) j []) h ((x :: xs).reverse ++ s h) := by
      funext k
      simp [t, put, Function.update_apply, List.append_assoc]
      grind
    rw [← e]
    exact ⟨1 + 6 + n, by simp; omega, .more (by simp [ej]) step run⟩

/-- Read the left component into j, leaving the untouched right component on i. -/
def unpack (i j h : R) : Cmd R :=
  .seq (.push j true) (.seq (.loop j (decodeStep i j h)) (rev h j))

theorem unpack_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (eh : s h = []) (ej : s j = []) {a b : Bits} (ei : s i = pack a b) :
    Within (unpack i j h) s (put (put s i b) j a) (12 * a.length + 8) := by
  let t := put s j [true]
  let u := put (put (put t i b) j []) h a.reverse
  have init : Within (.push j true) s t 2 :=
    ⟨2, le_rfl, by simpa [t, ej] using Exec.push s j true⟩
  have read : Within (.loop j (decodeStep i j h)) t u (7 * a.length + 5) := by
    simpa [u, t, put, jh.symm, eh] using
      decode_run t ij ih jh (by simp [t, put]) (a := a) (b := b) (by simp [t, put, ij, ei])
  have e : put (put u h []) j ((u h).reverse ++ u j) = put (put s i b) j a := by
    funext k
    simp [u, t, put, jh, Function.update_apply]
    grind
  have run := init.seq (read.seq (rev_run u jh.symm))
  rw [e] at run
  exact run.mono (by simp [u, put]; omega)

end OCT.Stack
