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

/-- Prepend the source to the destination using a scratch stack. -/
def move (i j h : R) : Cmd R := .seq (rev i h) (rev h j)

theorem move_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) (eh : s h = []) :
    Within (move i j h) s (put (put s i []) j (s i ++ s j))
      (10 * (s i).length + 2) := by
  let t := put (put s i []) h ((s i).reverse ++ s h)
  have e : put (put t h []) j ((t h).reverse ++ t j) =
      put (put s i []) j (s i ++ s j) := by
    funext k
    simp [t, put, Function.update_apply, jh, ij.symm, eh]
    grind
  have run := (rev_run s ih).seq (rev_run t jh.symm)
  rw [e] at run
  exact run.mono (by simp [t, put, eh]; omega)

/-- Move the pair before unpacking so that i receives the left component. -/
def split (i j h : R) : Cmd R := .seq (move i j h) (unpack j i h)

theorem split_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (eh : s h = []) (ej : s j = []) {a b : Bits} (ei : s i = pack a b) :
    Within (split i j h) s (put (put s i a) j b)
      (40 * (a.length + b.length + 1)) := by
  let t := put (put s i []) j (s i ++ s j)
  have go := unpack_run t ij.symm jh ih (by simp [t, put, jh.symm, ih.symm, eh])
    (by simp [t, put, ij]) (a := a) (b := b) (by simp [t, put, ej, ei])
  have e : put (put t j b) i a = put (put s i a) j b := by
    funext k
    simp [t, put, Function.update_apply]
    grind
  rw [e] at go
  exact ((move_run s ij ih jh eh).seq go).mono (by simp [ei]; omega)

private def dupStep (i j h : R) : Cmd R :=
  readBit h fun x => .seq (.push i x) (.push j x)

private theorem dup_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) :
    Within (.loop h (dupStep i j h)) s
      (put (put (put s h []) i ((s h).reverse ++ s i)) j ((s h).reverse ++ s j))
      (7 * (s h).length + 1) := by
  generalize eh : s h = a
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    simp only [← eh, put, Function.update_eq_self]
    exact ⟨1, le_rfl, .done eh⟩
  | cons x xs ind =>
    let u := put s h xs
    let v := put u i (x :: u i)
    let t := put v j (x :: v j)
    have step : Exec (dupStep i j h) s t 6 := by
      apply readBit_run eh (n := 4)
      exact (Exec.push u i x).seq (Exec.push v j x)
    obtain ⟨n, hn, run⟩ := ind t (by simp [t, v, u, put, ih.symm, jh.symm])
    have e : put (put (put t h []) i (xs.reverse ++ t i)) j (xs.reverse ++ t j) =
        put (put (put s h []) i ((x :: xs).reverse ++ s i)) j ((x :: xs).reverse ++ s j) := by
      funext k
      simp [t, v, u, put, Function.update_apply, List.append_assoc, ih, jh, ij, ij.symm]
      grind
    rw [← e]
    exact ⟨1 + 6 + n, by simp; omega, .more (by simp [eh]) step run⟩

/-- Copy onto j, restoring the source and the empty scratch stack. -/
def copy (i j h : R) : Cmd R := .seq (rev i h) (.loop h (dupStep i j h))

theorem copy_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) (eh : s h = []) :
    Within (copy i j h) s (put s j (s i ++ s j)) (12 * (s i).length + 2) := by
  let t := put (put s i []) h ((s i).reverse ++ s h)
  have e : put (put (put t h []) i ((t h).reverse ++ t i)) j ((t h).reverse ++ t j) =
      put s j (s i ++ s j) := by
    funext k
    simp [t, put, Function.update_apply, ih, jh, ij.symm, eh]
    grind
  have run := (rev_run s ih).seq (dup_run t ij ih jh)
  rw [e] at run
  exact run.mono (by simp [t, put, eh]; omega)

private def encodeStep (h j : R) : Cmd R :=
  readBit h fun x => .seq (.push j x) (.push j true)

private theorem encode_run (s : Store R) {h j : R} (hj : h ≠ j) :
    Within (.loop h (encodeStep h j)) s
      (put (put s h []) j ((s h).reverse.flatMap (fun x => [true, x]) ++ s j))
      (7 * (s h).length + 1) := by
  generalize eh : s h = a
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    simp only [← eh, put, Function.update_eq_self]
    exact ⟨1, le_rfl, .done eh⟩
  | cons x xs ind =>
    let u := put s h xs
    let v := put u j (x :: u j)
    let t := put v j (true :: v j)
    have step : Exec (encodeStep h j) s t 6 := by
      apply readBit_run eh (n := 4)
      exact (Exec.push u j x).seq (Exec.push v j true)
    obtain ⟨n, hn, run⟩ := ind t (by simp [t, v, u, put, hj])
    have e : put (put t h []) j (xs.reverse.flatMap (fun x => [true, x]) ++ t j) =
        put (put s h []) j ((x :: xs).reverse.flatMap (fun x => [true, x]) ++ s j) := by
      funext k
      simp [t, v, u, put, Function.update_apply, List.flatMap_append, List.append_assoc, hj.symm]
      grind
    rw [← e]
    exact ⟨1 + 6 + n, by simp; omega, .more (by simp [eh]) step run⟩

/-- Place the packed pair on j without traversing the right component. -/
def wrap (i j h : R) : Cmd R :=
  .seq (rev i h) (.seq (.push j false) (.loop h (encodeStep h j)))

theorem wrap_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) (eh : s h = []) :
    Within (wrap i j h) s (put (put s i []) j (pack (s i) (s j)))
      (12 * (s i).length + 4) := by
  let t := put (put s i []) h ((s i).reverse ++ s h)
  let u := put t j (false :: t j)
  have sep : Within (.push j false) t u 2 := ⟨2, le_rfl, .push t j false⟩
  have e : put (put u h []) j ((u h).reverse.flatMap (fun x => [true, x]) ++ u j) =
      put (put s i []) j (pack (s i) (s j)) := by
    funext k
    simp [u, t, put, pack, Function.update_apply, jh.symm, jh, ij.symm, eh]
    grind
  have run := (rev_run s ih).seq (sep.seq (encode_run u jh.symm))
  rw [e] at run
  exact run.mono (by simp [u, t, put, jh.symm, eh]; omega)

/-- Combine two registers into a packed pair on i. -/
def join (i j h : R) : Cmd R := .seq (wrap i j h) (move j i h)

theorem join_run (s : Store R) {i j h : R}
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) (eh : s h = []) :
    Within (join i j h) s (put (put s i (pack (s i) (s j))) j [])
      (40 * ((s i).length + (s j).length + 1)) := by
  let t := put (put s i []) j (pack (s i) (s j))
  have go := move_run t ij.symm jh ih (by simp [t, put, jh.symm, ih.symm, eh])
  have e : put (put t j []) i (t j ++ t i) = put (put s i (pack (s i) (s j))) j [] := by
    funext k
    simp [t, put, Function.update_apply, ij]
    grind
  rw [e] at go
  exact ((wrap_run s ij ih jh eh).seq go).mono (by simp [t, put]; omega)

end OCT.Stack
