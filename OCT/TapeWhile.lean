import OCT.TapeWords
import OCT.TapeCompiler

/-! Restart an increasing sequence of polynomial-time trials. The machine
receives only the original input. A successful index is used solely to
bound the run, including all failed trials and the final output scan. -/
namespace OCT.Stack
open OracleMachine (Program step start motor)
open Function

variable {X : Type} {src : X → Bits} {test : X → ℕ → Bits}

private def trialInput (src : X → Bits) (z : X × ℕ) := pack (src z.1) (unary z.2)

private def advance (src : X → Bits) (test : X → ℕ → Bits) (z : X × ℕ) :=
  if test z.1 z.2 = [] then pack [true] (trialInput src (z.1, z.2+1))
  else pack [] (test z.1 z.2)

private theorem advance_poly (trial : Poly (trialInput src) (fun z => test z.1 z.2)) :
    Poly (trialInput src) (advance src test) := by
  have h := Poly.refl (trialInput src)
  have next := (Poly.constant _ [true]).pair (h.left.pair h.right.succ)
  have last := (Poly.constant _ []).pair trial
  apply (Poly.chooseWord Option.isNone trial next last).congr (fun _ => rfl)
  intro z
  unfold advance trialInput
  cases test z.1 z.2 <;> rfl

private abbrev Hit (test : X → ℕ → Bits) :=
  {z : X × ℕ // test z.1 z.2 ≠ [] ∧ ∀ i < z.2, test z.1 i = []}

/-- The continue flag is popped before running the trial. Unpacking the
trial output restores it exactly when there is another trial to run. -/
private theorem search_run {d : ℕ}
    (trial : Computes (trialInput src) (advance src test)
      (fun z => ((trialInput src z).length+2)^d)) :
    Computes (fun z : Hit test => trialInput src (z.val.1,0))
      (fun z => test z.val.1 z.val.2)
      (fun z => 2 + ((((src z.val.1).length+z.val.2+2)^(2*d)+22)*(z.val.2+1)+1)) := by
  obtain ⟨R, fin, dec, r, p, go⟩ := trial
  let i : R ⊕ Bool := .inl r
  let j : R ⊕ Bool := .inr false
  let h : R ⊕ Bool := .inr true
  let body := Cmd.seq (.pop j) (.seq (rename p Sum.inl) (unpack i j h))
  refine ⟨R ⊕ Bool, inferInstance, inferInstance, i,
    .seq (.push j true) (.loop j body), ?_⟩
  rintro ⟨⟨x,t⟩, success, fail⟩
  let q := (src x).length + t + 2
  let B := q^(2*d)
  let ready (k : ℕ) := put (solo i (trialInput src (x,k))) j [true]
  have empty (v : Bits) : put (solo i v) j [] = solo i v := by
    simp [solo, put, update_comm (show i ≠ j by simp [i, j])]
  have round (k : ℕ) (hk : k ≤ t) (a b : Bits) (flag : a.length ≤ 1)
      (out : advance src test (x,k) = pack a b) :
      Within body (ready k) (put (solo i b) j a) (B+21) := by
    let s := solo i (trialInput src (x,k))
    have pop : Within (.pop j) (ready k) s 1 := by
      refine ⟨1, le_rfl, ?_⟩
      simpa [ready, put, update_idem, empty] using Exec.pop (ready k) j
    have len : (trialInput src (x,k)).length+2 ≤ q^2 := by
      have small : (trialInput src (x,k)).length+2 ≤ 2*q := by
        simp only [trialInput, pack_length, unary, List.length_replicate]
        unfold q; omega
      rw [pow_two]
      exact small.trans (Nat.mul_le_mul_right _ (by unfold q; omega))
    have run : Within (rename p Sum.inl) s (solo i (pack a b)) B := by
      have lim : ((trialInput src (x,k)).length+2)^d ≤ B := by
        unfold B; rw [pow_mul]; exact Nat.pow_le_pow_left len _
      have run := ((go (x,k)).mono lim).rename_solo (s' := s) Sum.inl_injective
        (by simp [s, solo, i, put]) (by intro u hu; simp [s, solo, i, put, hu])
      simpa only [out, s, i, put_solo] using run
    have split := unpack_run (solo i (pack a b)) (i := i) (j := j) (h := h)
      (by simp [i, j]) (by simp [i, h]) (by simp [j, h])
      (by simp [solo, put, h, i]) (by simp [solo, put, j, i])
      (a := a) (b := b) (by simp [solo, put])
    rw [put_solo] at split
    exact (pop.seq (run.seq split)).mono (by omega)
  have runs (k l : ℕ) (hl : l+k = t) :
      Within (.loop j body) (ready l) (solo i (test x t)) ((B+22)*(k+1)+1) := by
    induction k generalizing l with
    | zero =>
      have : l = t := by omega
      subst l
      obtain ⟨u, hu, run⟩ := round t le_rfl [] (test x t) (by simp) (by simp [advance, success])
      rw [empty] at run
      exact ⟨1+u+1, by omega, .more (by simp [ready, put]) run (.done (by simp [solo, put, j, i]))⟩
    | succ k ih =>
      obtain ⟨u, hu, run⟩ := round l (by omega) [true] (trialInput src (x,l+1))
        (by simp) (by simp [advance, fail l (by omega)])
      obtain ⟨v, hv, more⟩ := ih (l+1) (by omega)
      exact ⟨1+u+v, by rw [Nat.mul_succ]; omega, .more (by simp [ready, put]) run more⟩
  have begin : Within (.push j true) (solo i (trialInput src (x,0))) (ready 0) 2 := by
    refine ⟨2, le_rfl, ?_⟩
    simpa [ready, solo, put, i, j] using Exec.push (solo i (trialInput src (x,0))) j true
  exact begin.seq (runs t 0 (by omega))

private theorem hit_computes (trial : Poly (trialInput src) (fun z => test z.1 z.2)) :
    ∃ e, Computes (fun z : Hit test => src z.val.1) (fun z => test z.val.1 z.val.2)
      (fun z => ((src z.val.1).length+z.val.2+2)^e) := by
  let input := fun z : Hit test => src z.val.1
  obtain ⟨a, ha⟩ := (Poly.refl input).pair (Poly.constant input [])
  obtain ⟨b, hb⟩ := advance_poly trial
  have run := ha.trans (search_run hb)
  refine ⟨?_, run.mono (fun z => ?_)⟩
  swap
  let q := (src z.val.1).length+z.val.2+2
  have hq : 2 ≤ q := by unfold q; omega
  have init : Resources.Within q a (((input z).length+2)^a) :=
    Nat.pow_le_pow_left (by unfold input q; omega) _
  have body : Resources.Within q (2*b) (q^(2*b)) := le_rfl
  have count : Resources.Within q 1 (z.val.2+1) := Resources.Within.linear (by unfold q; omega)
  have K := Resources.Within.constant hq
  exact init.add ((K 2).add (((body.add (K 22) hq).mul count).succ hq) hq) hq

/-- Run trials from index zero until the first nonempty response. The trial
bound T is never provided to the machine. Any successful T certifies the
same machine's time to first halt, in the tape transition model. -/
theorem Poly.search_machine
    (trial : Poly (fun z : X × ℕ => pack (src z.1) (unary z.2)) (fun z => test z.1 z.2)) :
    ∃ (P : Program) (d : ℕ), ∀ x T, test x T ≠ [] →
      ∃ j ≤ T, test x j ≠ [] ∧ ∃ s ≤ ((src x).length+T+2)^d,
        Clock.First (motor P) (start P (src x)) s true ∧
        ((step P)^[s] (start P (src x))).emitted = (test x j).reverse := by
  obtain ⟨e, run⟩ := hit_computes trial
  obtain ⟨P, hm⟩ := run.machine
  refine ⟨P, ?_, fun x T h => ?_⟩
  swap
  have hex : ∃ j, test x j ≠ [] := ⟨T,h⟩
  let j := Nat.find hex
  have hj : j ≤ T := Nat.find_min' hex h
  let z : Hit test := ⟨(x,j), Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  obtain ⟨s, hs, ok⟩ := hm z
  refine ⟨j, hj, Nat.find_spec hex, s, ?_, ok⟩
  let q := (src x).length + T + 2
  have hq : 2 ≤ q := by unfold q; omega
  have init : Resources.Within q 1 (src x).length := Resources.Within.linear (by unfold q; omega)
  have lim : Resources.Within q e (((src x).length+j+2)^e) :=
    Nat.pow_le_pow_left (by unfold q; omega) _
  have size := (init.add lim hq).smaller (run.size z)
  exact ((lim.add size hq).succ hq).smaller hs

end OCT.Stack
