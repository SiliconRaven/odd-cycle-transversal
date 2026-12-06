import OCT.TapeRows

/-! Uniform generation of the coefficient table. Each layer is materialized
before advancing to the next vertex. Only the number of distinct monomials
at each level must be polynomially bounded by the input length. -/
namespace OCT.Stack

noncomputable section

variable {X : Type} {src : X → Bits} {m n k : X → ℕ}

abbrev Labels (m n : X → ℕ) := (x : X) → Fin (m x) → Fin (n x) → Polynomial ℤ

variable {a b : Labels m n} {us : (x : X) → List (Fin (m x))}

theorem Poly.indexed₂_size {v : Index₂ m n → Bits}
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (term : Poly (indexed (indexed src)) v) :
    ∃ b, ∀ z : Index₂ m n, (v z).length ≤ ((src z.1.1).length+2)^b := by
  obtain ⟨p, hp⟩ := ((Poly.refl src).pair hm).size
  obtain ⟨d, hd⟩ := hn.underIndex.indexed_size term
  refine ⟨p*d, fun z => ?_⟩
  have h := hp z.1.1
  have hz : (indexed src z.1).length+2 ≤ ((src z.1.1).length+2)^p := by
    have := z.1.2.isLt
    simp only [indexed, pack_length, unary, List.length_replicate] at h ⊢
    omega
  rw [pow_mul]
  exact (hd z).trans (Nat.pow_le_pow_left hz d)

private theorem table_size {m n j q : ℕ} {a b : Fin m → Fin n → Polynomial ℤ}
    (us : List (Fin m)) (hq : 2 ≤ q) (hn : n ≤ q) (hj : j ≤ q)
    (ha : ∀ u i, Minors.Small (a u i) q q)
    (hb : ∀ u i, Minors.Small (b u i) q q)
    (rows : Fintype.card (Sym (Fin n) j) ≤ q) :
    (rowTable (Shadow.coeff a b j us)).length ≤ q^16 := by
  have base := Resources.Within.linear (le_rfl : q ≤ q)
  have two := Resources.Within.linear hq
  have num := Resources.Within.linear hn
  have dep := Resources.Within.linear hj
  have deg : Resources.Within q 3 (Coefficients.deg q j) := dep.mul (base.add base hq)
  have bits : Resources.Within q 6 (Coefficients.bits n n q q j) := by
    have g := base.add base hq
    exact dep.mul (((g.add g hq).add deg hq).add (two.mul ((num.add num hq).add dep hq)) hq)
  have width : Resources.Within q 12
      ((Coefficients.deg q j+1)*(2*Coefficients.bits n n q q j+5)) :=
    (deg.succ hq).mul ((two.mul bits).add (Resources.Within.constant hq 5) hq)
  let l := (rowList n j).map (fun r => polyCode (Shadow.coeff a b j us r))
  have small : ∀ v ∈ l, v.length ≤ q^12 := by
    intro v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    have h := Coefficients.coeff_small a b ha hb j us r
    simp only [Fintype.card_fin] at h
    exact (polyCode_le h).trans width
  have len : Resources.Within q 2 l.length := by
    simp only [l, List.length_map, length_rowList, PortRow, Shadow.Row, Fintype.card_prod]
    exact (Resources.Within.linear rows).mul (Resources.Within.linear rows)
  exact (words_length_le l _ small).trans
    (len.mul ((two.mul (show Resources.Within q 12 (q^12) from le_rfl)).succ hq))

private theorem coeff_size
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x)))
    (ha : Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (a z.1.1 z.1.2 z.2)))
    (hb : Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (b z.1.1 z.1.2 z.2)))
    {d : ℕ} (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    ∃ e, ∀ x j, j ≤ k x → ∀ l : List (Fin (m x)),
      (rowTable (Shadow.coeff (a x) (b x) j l)).length ≤ ((src x).length+2)^e := by
  obtain ⟨v,hv⟩ := hn.size
  obtain ⟨w,hw⟩ := hk.size
  obtain ⟨f,hf⟩ := hm.indexed₂_size hn ha
  obtain ⟨g,hg⟩ := hm.indexed₂_size hn hb
  let E := v+w+f+g+d
  refine ⟨E*16, fun x j hj l => ?_⟩
  let q := ((src x).length+2)^E
  have raise (i : ℕ) (hi : i ≤ E) : ((src x).length+2)^i ≤ q :=
    Nat.pow_le_pow_right (by omega) hi
  have h₁ := (hv x).trans (raise v (by unfold E; omega))
  have h₂ := (hw x).trans (raise w (by unfold E; omega))
  simp only [unary,List.length_replicate] at h₁ h₂
  rw [pow_mul]
  apply table_size (q := q) l (by omega) (by omega) (by omega)
  · intro u i
    have t := (hf ⟨⟨x,u⟩,i⟩).trans (raise f (by unfold E; omega))
    exact (polyCode_small _).mono t t
  · intro u i
    have t := (hg ⟨⟨x,u⟩,i⟩).trans (raise g (by unfold E; omega))
    exact (polyCode_small _).mono t t
  · exact (card x j hj).trans (raise d (by unfold E; omega))

private theorem table_step {a b : (x : X) → Fin (n x) → Polynomial ℤ}
    {v : (x : X) → PortRow (n x) (k x) → Polynomial ℤ}
    (hn : Poly src (fun x => unary (n x)))
    (ha : Poly (indexed src) (fun z : Index n => polyCode (a z.1 z.2)))
    (hb : Poly (indexed src) (fun z : Index n => polyCode (b z.1 z.2)))
    (hv : Poly src (fun x => rowTable (v x)))
    (hl : Poly src (fun x => rowWords (n x) (k x)))
    (hnxt : Poly src (fun x => rowWords (n x) (k x+1))) :
    Poly src (fun x => rowTable (Shadow.step (a x) (b x) (v x))) := by
  apply hnxt.tabulateRow (f := fun x => Shadow.step (a x) (b x) (v x))
  let Y := RowInput n (fun x => k x+1)
  let inp : Y → Bits := rowInput src
  let root := fun z : Y => z.1
  let m := fun z : Y => n z.1
  let ix (z : Index m) : Index n := ⟨z.1.1,z.2⟩
  have h := Poly.refl inp
  have g := Poly.refl (indexed (n := m) inp)
  have t := g.left.left.pair g.right
  have hn' := h.left.trans (hn.reindex root)
  have ha' := t.trans (ha.reindex ix)
  have hb' := t.trans (hb.reindex ix)
  have hv' := h.left.trans (hv.reindex root)
  have hl' := h.left.trans (hl.reindex root)
  have r := hn'.rowStep
    (a := fun z : Y => a z.1) (b := fun z : Y => b z.1)
    (v := fun z : Y => v z.1) (r := fun z : Y => z.2)
    ha' hb' hv' hl' h.right
  exact r

theorem Poly.shadowTable
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x)))
    (ha : Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (a z.1.1 z.1.2 z.2)))
    (hb : Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (b z.1.1 z.1.2 z.2)))
    (hus : Poly src (fun x => words ((us x).map (fun u => unary u.val))))
    (hlen : ∀ x, (us x).length = k x)
    {d : ℕ} (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => rowTable (Shadow.coeff (a x) (b x) (k x) (us x))) := by
  let tail := fun x i => (us x).drop (k x - i)
  let F := fun x i => rowTable (Shadow.coeff (a x) (b x) i (tail x i))
  let inp := fun z : LoopIndex k => pack (pack (src z.val.1) (unary z.val.2)) (F z.val.1 z.val.2)
  have init : Poly src (fun x => F x 0) := by
    refine (Poly.constant src (words [polyCode 1])).congr (fun _ => rfl) ?_
    intro x
    simp [F, rowTable, Stack.rowList, Stack.monomials, Shadow.coeff, List.product]
  let root := fun z : LoopIndex k => z.val.1
  let idx := fun z : LoopIndex k => z.val.2
  let idx' (z : LoopIndex k) : Fin (us (root z)).length :=
    ⟨k (root z) - (idx z+1), by
      rw [hlen]
      have h : idx z < k (root z) := z.property
      omega⟩
  let u := fun z : LoopIndex k => (us (root z)).get (idx' z)
  have advance : Poly inp (fun z => F (root z) (idx z+1)) := by
    have h := Poly.refl inp
    have s := h.left.left
    have i := h.left.right
    have ports := s.trans (hn.reindex root)
    have number := (s.trans (hk.reindex root)).sub i.succ
    have indexU := (s.trans (hus.reindex root)).getRecord (i := idx') number
    have card' (z : LoopIndex k) (j : ℕ) (e : j ≤ idx z+1) :
        Fintype.card (Sym (Fin (n (root z))) j) ≤ ((inp z).length+2)^d := by
      have bound : idx z < k (root z) := z.property
      refine (card (root z) j (by omega)).trans (Nat.pow_le_pow_left ?_ d)
      simp only [root, inp, pack_length]
      omega
    have old := ports.rowList i (fun z j e => card' z j (Nat.le_succ_of_le e))
    have newRows := ports.rowList i.succ card'
    let ix (z : Index (n ∘ root)) : Index₂ m n := ⟨⟨root z.1,u z.1⟩,z.2⟩
    have both := (s.pair indexU).underIndex.pair (Poly.index (src := inp) (n := n ∘ root))
    have one := both.trans (ha.reindex ix)
    have two := both.trans (hb.reindex ix)
    have run := table_step (a := fun z => a (root z) (u z))
      (b := fun z => b (root z) (u z)) ports one two h.right old newRows
    apply run.congr (fun _ => rfl)
    intro z
    have eq : tail (root z) (idx z+1) = u z :: tail (root z) (idx z) := by
      dsimp only [u, tail, List.get_eq_getElem, idx']
      rw [List.drop_eq_getElem_cons (idx' z).isLt]
      have hz : idx z < k (root z) := z.property
      have he : k (root z) - (idx z + 1) + 1 = k (root z) - idx z := by omega
      simp only [idx', he]
    simp only [F, eq, Shadow.coeff]
    rfl
  obtain ⟨e,hs⟩ := coeff_size hm hn hk ha hb card
  have endTable := hk.ascend (F := F) init advance (fun x i hi => hs x i hi.le (tail x i))
  simpa only [F, tail, Nat.sub_self, List.drop_zero] using endTable

theorem Poly.shadowCoeff {r : (x : X) → PortRow (n x) (k x)}
    (hm : Poly src (fun x => unary (m x))) (hn : Poly src (fun x => unary (n x)))
    (hk : Poly src (fun x => unary (k x)))
    (ha : Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (a z.1.1 z.1.2 z.2)))
    (hb : Poly (indexed (indexed src)) (fun z : Index₂ m n => polyCode (b z.1.1 z.1.2 z.2)))
    (hus : Poly src (fun x => words ((us x).map (fun u => unary u.val))))
    (hlen : ∀ x, (us x).length = k x)
    (hr : Poly src (fun x => rowKey (r x)))
    {d : ℕ} (card : ∀ x j, j ≤ k x → Fintype.card (Sym (Fin (n x)) j) ≤ ((src x).length+2)^d) :
    Poly src (fun x => polyCode (Shadow.coeff (a x) (b x) (k x) (us x) (r x))) :=
  (hm.shadowTable hn hk ha hb hus hlen card).readRow (hn.rowList hk card) hr

end
end OCT.Stack
