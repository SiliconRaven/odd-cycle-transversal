import OCT.TapeRegion
import OCT.TapeAny
import OCT.TapeLabels

/-! Recover original vertex coordinates and extend the boundary coloring
using the component table on the remaining interior. -/
namespace OCT.Stack
open Parts Network Region

namespace Region

/-- Scatter labeled Boolean values along a table of input indices.
Missing indices read as false. -/
def scatter {n : ℕ} (pos : Fin n → ℕ) (val : Fin n → Bool) (k : ℕ) : Bool :=
  decide (∃ i, ((pos i == k) && val i) = true)

theorem scatter_true {n : ℕ} {α : Type} (e : Fin n ≃ α) (p : α → ℕ) (v : α → Bool) (k : ℕ) :
    scatter (p ∘ e) (v ∘ e) k = true ↔ ∃ a, p a = k ∧ v a = true := by
  simp only [scatter, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Function.comp_apply]
  constructor
  · rintro ⟨i,h⟩; exact ⟨e i,h⟩
  · rintro ⟨a,h⟩; exact ⟨e.symm a,by simpa using h⟩

variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) (hg : Enumerates G) (J : Finset H)
  (v : CNF.Region W J → Bool) (u : {a // a ∉ J} → Bool)

def sw := scatter (iw G hg J) (v ∘ bnd G hg J)
def sh := scatter (ih G hg J) (u ∘ ext G hg J)

theorem sw_true (k : ℕ) :
    sw G hg J v k = true ↔ ∃ a, oldW G hg J a = k ∧ v a = true :=
  scatter_true (bnd G hg J) (oldW G hg J) v k

theorem sh_true (k : ℕ) :
    sh G hg J u k = true ↔ ∃ a, oldH G hg J a = k ∧ u a = true :=
  scatter_true (ext G hg J) (oldH G hg J) u k

theorem boundary (i : Fin (Fintype.card W)) :
    sw G hg J v i.val = v (.inl (boundaryEnum G hg i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [sw_true]
  constructor
  · rintro ⟨w|h,eq,ok⟩
    · have e := (boundaryEnum G hg).symm_apply_eq.mp (Fin.ext eq)
      rwa [← e]
    · simp only [oldW] at eq
      have := i.isLt
      omega
  · intro h; exact ⟨.inl (boundaryEnum G hg i),by simp [oldW], h⟩

theorem interior (i : Fin (Fintype.card H)) :
    sw G hg J v (Fintype.card W+i.val) = CNF.interior J v (interiorEnum G hg i) := by
  apply Bool.eq_iff_iff.mpr
  rw [sw_true]
  constructor
  · rintro ⟨w|h,eq,ok⟩
    · simp only [oldW] at eq
      have := ((boundaryEnum G hg).symm w).isLt
      omega
    · simp only [oldW, Nat.add_left_cancel_iff] at eq
      have e := (interiorEnum G hg).symm_apply_eq.mp (Fin.ext eq)
      simpa [← e,CNF.interior,h.property] using ok
  · unfold CNF.interior
    split
    · rename_i h
      exact fun hv => ⟨.inr ⟨interiorEnum G hg i,h⟩,by simp [oldW],hv⟩
    · simp

theorem remaining (i : Fin (Fintype.card H)) :
    sh G hg J u i.val =
      if h : interiorEnum G hg i ∉ J then u ⟨interiorEnum G hg i,h⟩ else false := by
  apply Bool.eq_iff_iff.mpr
  rw [sh_true]
  constructor
  · rintro ⟨a,eq,ok⟩
    have e := (interiorEnum G hg).symm_apply_eq.mp (Fin.ext eq)
    simpa [← e,a.property] using ok
  · split
    · rename_i h
      exact fun hv => ⟨⟨interiorEnum G hg i,h⟩,by simp [oldH],hv⟩
    · simp

theorem both (i : Fin (Fintype.card H)) :
    (sw G hg J v (Fintype.card W+i.val) || sh G hg J u i.val) =
      CNF.combined J v u (interiorEnum G hg i) := by
  rw [interior, remaining]
  by_cases h : interiorEnum G hg i ∈ J <;> simp [CNF.interior,CNF.combined,h]

end Region

variable {X : Type} {src : X → Bits} {m n : X → ℕ}

theorem Poly.scatter {p : (x : X) → Fin (m x) → ℕ} {v : (x : X) → Fin (m x) → Bool}
    {k : X → ℕ} (hp : Poly src (fun x => words (List.ofFn fun i => unary (p x i))))
    (hv : Poly src (fun x => List.ofFn (v x))) (hk : Poly src (fun x => unary (k x))) :
    Poly src (fun x => [Region.scatter (p x) (v x) (k x)]) := by
  have eq := (read_indices hp).beq hk.underIndex
  exact (count_indices hp).anyFin (p := fun x i => (p x i == k x) && v x i)
    (eq.and (hv.underIndex.getBit Poly.index))

namespace Region

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Enumerates (G x)) (J : (x : X) → Finset (H x))

theorem unpack {d c : (x : X) → CNF.Region (W x) (J x) → Bool}
    {f : (x : X) → {v // v ∉ J x} → Bool}
    (h : Poly src (fun x => fullCode (G x) (hg x)))
    (j : Poly src (fun x => mask (G x) (hg x) (J x)))
    (hd : Poly src (fun x => List.ofFn (d x ∘ bnd (G x) (hg x) (J x))))
    (hc : Poly src (fun x => List.ofFn (c x ∘ bnd (G x) (hg x) (J x))))
    (hf : Poly src (fun x => List.ofFn (f x ∘ ext (G x) (hg x) (J x)))) :
    Poly src (fun x => assignmentCode (G x) (hg x)
      (d x ∘ Sum.inl, c x ∘ Sum.inl, CNF.interior (J x) (d x), CNF.combined (J x) (c x) (f x))) := by
  obtain ⟨p,q⟩ := indices G hg J h j
  let n := fun x => Fintype.card (H x)
  let m := fun x => Fintype.card (W x)
  have a := given G hg h
  have nm : Poly src (fun x => unary (m x)) := a.m
  have nn : Poly src (fun x => unary (n x)) := a.n
  have w (v : (x : X) → CNF.Region (W x) (J x) → Bool)
      (hv : Poly src (fun x => List.ofFn (v x ∘ bnd (G x) (hg x) (J x)))) :
      Poly src (fun x => List.ofFn (fun i => v x (.inl (boundaryEnum (G x) (hg x) i)))) := by
    apply nm.tabulate
    have pass := p.underIndex.scatter hv.underIndex (Poly.index (n := m))
    exact pass.congr (fun _ => rfl) (fun z => congrArg (fun b => [b]) (boundary ..))
  have shift := nm.underIndex.add (Poly.index (n := n))
  have dH : Poly src (fun x => List.ofFn (CNF.interior (J x) (d x) ∘ interiorEnum (G x) (hg x))) := by
    apply nn.tabulate
    have pass := p.underIndex.scatter hd.underIndex shift
    exact pass.congr (fun _ => rfl) (fun z => congrArg (fun b => [b]) (interior ..))
  have cH : Poly src (fun x => List.ofFn (CNF.combined (J x) (c x) (f x) ∘ interiorEnum (G x) (hg x))) := by
    apply nn.tabulate
    have selected := p.underIndex.scatter hc.underIndex shift
    have leftover := q.underIndex.scatter hf.underIndex (Poly.index (n := n))
    exact (selected.or leftover).congr (fun _ => rfl)
      (fun z => congrArg (fun b => [b]) (both ..))
  exact (w d hd).pair ((w c hc).pair (dH.pair cH))

end Region

namespace Region
variable {W H : Type} [DecidableEq W] [DecidableEq H] [Fintype W] [Fintype H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G)

def link (i j : Fin (Fintype.card H)) :=
  decide (interiorEnum G hg j ∈ CNF.component G (interiorEnum G hg i))

def demand (d c : W → Bool) (v : Fin (Fintype.card H)) (u : Fin (Fintype.card W))
    (z : Fin (Fintype.card H)) : Bool :=
  (ofInstance G hg).cross u z && link G hg v z &&
    !(d (boundaryEnum G hg u)) && (c (boundaryEnum G hg u) == (ofInstance G hg).base z)

def flip (d c : W → Bool) (v : Fin (Fintype.card H)) :=
  decide (∃ u, decide (∃ z, demand G hg d c v u z = true) = true)

theorem extension_eq (d c : W → Bool) (v : Fin (Fintype.card H)) :
    CNF.extension G d c (interiorEnum G hg v) =
      !((ofInstance G hg).base v == flip G hg d c v) := by
  have w (u) : u ∈ G.w := by simp [← List.mem_toFinset, hg.wtotal]
  have h (z) : z ∈ G.h := by simp [← List.mem_toFinset, hg.htotal]
  unfold CNF.extension
  dsimp only
  have xorEq (a b : Bool) : (a ^^ b) = !(a == b) := by cases a <;> cases b <;> rfl
  rw [← xorEq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, w, h, true_and, flip, decide_eq_true_eq,
    demand, Bool.and_eq_true, Bool.not_eq_true', link, ofInstance, Function.comp_apply,
    and_assoc]
  constructor
  · rintro ⟨u,z,h⟩
    exact ⟨(boundaryEnum G hg).symm u,(interiorEnum G hg).symm z, by simpa using h⟩
  · rintro ⟨u,z,h⟩
    exact ⟨boundaryEnum G hg u,interiorEnum G hg z,h⟩

end Region

variable {W H : X → Type} [∀ x, DecidableEq (W x)] [∀ x, DecidableEq (H x)]
  [∀ x, Fintype (W x)] [∀ x, Fintype (H x)]
  (G : (x : X) → Instance (W x) (H x))
  [∀ x, DecidableRel (G x).inside] [∀ x, DecidableRel (G x).outside]
  [∀ x, DecidableRel (G x).cross] (hg : ∀ x, Enumerates (G x))

theorem Poly.extendColor {d c : (x : X) → W x → Bool}
    (h : Poly src (fun x => fullCode (G x) (hg x)))
    (adj : Poly src (fun x => Stack.matrix (link (G x) (hg x))))
    (hd : Poly src (fun x => List.ofFn (d x ∘ boundaryEnum (G x) (hg x))))
    (hc : Poly src (fun x => List.ofFn (c x ∘ boundaryEnum (G x) (hg x)))) :
    Poly src (fun x => List.ofFn (CNF.extension (G x) (d x) (c x) ∘ interiorEnum (G x) (hg x))) := by
  let m := fun x => Fintype.card (W x)
  let n := fun x => Fintype.card (H x)
  have a := given G hg h
  have hn : Poly src (fun x => unary (n x)) := a.n
  have hm : Poly src (fun x => unary (m x)) := a.m
  have cross : Poly src (fun x => Stack.matrix (ofInstance (G x) (hg x)).cross) := a.cross
  have base : Poly src (fun x => List.ofFn (ofInstance (G x) (hg x)).base) := a.base
  let N := fun z : Index₂ n m => n z.1.1
  let test := fun (z : Index₂ n m) i => demand (G z.1.1) (hg z.1.1) (d z.1.1) (c z.1.1) z.1.2 z.2 i
  let S := indexed (n := fun z : Index n => m z.1) (indexed src)
  have v := Poly.index (src := src) (n := n)
  have u := Poly.index (src := indexed src) (n := fun z : Index n => m z.1)
  have z := Poly.index (src := S) (n := N)
  have cell : Poly (indexed S) (fun k : Index N => [test k.1 k.2]) := by
    have width := hn.underIndex (n := n) |>.underIndex (n := fun k : Index n => m k.1)
      |>.underIndex (n := N)
    have cr := cross.underIndex.underIndex.underIndex.getCell width u.underIndex z
    have co := adj.underIndex.underIndex.underIndex.getCell width v.underIndex.underIndex z
    have del := hd.underIndex.underIndex.getBit u
    have col := hc.underIndex.underIndex.getBit u
    have target := base.underIndex.underIndex.underIndex.getBit z
    exact ((cr.and co).and del.underIndex.not).and (col.underIndex.boolEq target)
  have first := hn.underIndex.underIndex.anyFin (p := test) cell
  have all := hm.underIndex.anyFin (p := fun k i => decide (∃ z, test ⟨k,i⟩ z = true)) first
  apply hn.tabulate
  have bit := ((base.underIndex.getBit v).boolEq all).not
  exact bit.congr (fun _ => rfl) (fun k => congrArg (fun b => [b])
    (extension_eq (G k.1) (hg k.1) (d k.1) (c k.1) k.2).symm)

namespace Region
variable {T V : Type} [DecidableEq T] [DecidableEq V] [Fintype T] [Fintype V]
  (D : Instance T V) (hd : Enumerates D)

include hd in
theorem allLabels : ∀ y, y ∈ CNF.labels D :=
  CNF.labels_all D (by intro v; simp [← List.mem_toFinset,hd.wtotal])

def decode (extra : ℕ) (votes : Bits) (v : CNF.BudgetVar D) :=
  votes.getD (SatSearch.index (CNF.labels D) (allLabels D hd) extra v).val false

end Region

theorem Poly.stateVotes (extra : X → ℕ) {votes : X → Bits} (b : Option Bool)
    (h : Poly src (fun x => fullCode (G x) (hg x))) (ha : Poly src votes) :
    Poly src (fun x => List.ofFn (fun i =>
      decode (G x) (hg x) (extra x) (votes x) (.inl (boundaryEnum (G x) (hg x) i,b)))) := by
  let m := fun x => Fintype.card (W x)
  have hm : Poly src (fun x => unary (m x)) := (given G hg h).m
  apply hm.tabulate
  have ix := Poly.index (src := src) (n := m)
  have pos := ((Poly.constant _ (unary 3)).mul ix).add (Poly.constant _ (unary (stateId b)))
  refine (ha.underIndex.getD pos).congr (fun _ => rfl) (fun z => ?_)
  exact congrArg (fun i => [(votes z.1).getD i false])
    (index_inl (G z.1) (hg z.1) (allLabels (G z.1) (hg z.1)) (extra z.1) z.2 b).symm

theorem Poly.recoverSolution (J : (x : X) → Finset (H x)) (extra : X → ℕ) {votes : X → Bits}
    (h : Poly src (fun x => fullCode (G x) (hg x)))
    (hj : Poly src (fun x => mask (G x) (hg x) (J x)))
    (adj : Poly src (fun x => Stack.matrix (link (CNF.region (G x) (J x))
      (enumerates (G x) (hg x) (J x))))) (ha : Poly src votes) :
    Poly src (fun x => assignmentCode (G x) (hg x)
      (CNF.recover (G x) (J x) (decode (CNF.region (G x) (J x))
        (enumerates (G x) (hg x) (J x)) (extra x) (votes x)))) := by
  let R := fun x => CNF.region (G x) (J x)
  let r := fun x => enumerates (G x) (hg x) (J x)
  let a := fun x => decode (R x) (r x) (extra x) (votes x)
  let d := fun x => CNF.deleted (a x ∘ Sum.inl)
  let c := fun x => CNF.color (a x ∘ Sum.inl)
  have rg := Poly.region G hg J h hj
  have hd : Poly src (fun x => List.ofFn (d x ∘ bnd (G x) (hg x) (J x))) :=
    Poly.stateVotes R r extra none rg ha
  have hc : Poly src (fun x => List.ofFn (c x ∘ bnd (G x) (hg x) (J x))) :=
    Poly.stateVotes R r extra (some true) rg ha
  have ext := Poly.extendColor R r (d := d) (c := c) rg adj hd hc
  exact Region.unpack G hg J h hj hd hc ext

end OCT.Stack
