import Mathlib
import Conjectures.Bsd.ClosureShaApproxS4FlatsBridgeV1

noncomputable section

namespace Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1Aux

open Filter Topology
open scoped Pointwise Classical

abbrev OaiLay := Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout
abbrev ErhLay := ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout
abbrev OaiRaw := Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw
abbrev ErhRaw := ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw
abbrev OaiObj := Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj
abbrev ErhObj := ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj
abbrev OaiPrice := Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price
abbrev ErhPrice := ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Price

def toErhLay {S X : Type} (L : OaiLay S X) : ErhLay S X :=
  ⟨L.rel, L.equivalence, L.separate, L.glue⟩

def toOaiLay {S X : Type} (L : ErhLay S X) : OaiLay S X :=
  ⟨L.rel, L.equivalence, L.separate, L.glue⟩

@[simp] lemma toOaiLay_toErhLay {S X : Type} (L : OaiLay S X) :
    toOaiLay (toErhLay L) = L := rfl

@[simp] lemma toErhLay_toOaiLay {S X : Type} (L : ErhLay S X) :
    toErhLay (toOaiLay L) = L := rfl

lemma toErhLay_prod {S X Y : Type} (L : OaiLay S X) (M : OaiLay S Y) :
    toErhLay (L.prod M) = (toErhLay L).prod (toErhLay M) :=
  ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout.ext fun _ _ _ => Iff.rfl

lemma toErhLay_map {S S' X : Type} (L : OaiLay S X) (f : S → S') :
    toErhLay (L.map f) = (toErhLay L).map f :=
  ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout.ext fun _ _ _ => Iff.rfl

lemma toErhLay_subsingle (S X : Type) [Subsingleton X] :
    toErhLay (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S X) =
      ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout.subsingle S X :=
  ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout.ext fun _ _ _ => Iff.rfl

lemma toErhLay_wire {S : Type} (a b : S) (X : Type) :
    toErhLay (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b X) =
      ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout.wire a b X :=
  ErhDzBsd.NumberTheory.Transcendence.Tensor.Layout.ext fun _ _ _ => Iff.rfl

lemma toErhLay_res_iff {S X Y K : Type} [CommSemiring K]
    (L : OaiLay S X) (T : X → K) (M : OaiLay S Y) (U : Y → K) :
    (toErhLay L).Res T (toErhLay M) U ↔ L.Res T M U := by
  constructor <;> rintro ⟨f, ⟨s, c, g, hAt, hf⟩, hU⟩ <;> exact ⟨f, ⟨s, c, g, hAt, hf⟩, hU⟩

def toErhRaw {K S : Type} [Field K] (r : OaiRaw K S) : ErhRaw K S :=
  ⟨r.X, toErhLay r.lay, r.val⟩

def toOaiRaw {K S : Type} [Field K] (r : ErhRaw K S) : OaiRaw K S :=
  ⟨r.X, toOaiLay r.lay, r.val⟩

@[simp] lemma toOaiRaw_toErhRaw {K S : Type} [Field K] (r : OaiRaw K S) :
    toOaiRaw (toErhRaw r) = r := rfl

@[simp] lemma toErhRaw_toOaiRaw {K S : Type} [Field K] (r : ErhRaw K S) :
    toErhRaw (toOaiRaw r) = r := rfl

lemma toErhRaw_rel_iff {K S : Type} [Field K] {r s : OaiRaw K S} :
    (toErhRaw r).Rel (toErhRaw s) ↔ r.Rel s := by
  rfl

lemma toOaiRaw_rel_iff {K S : Type} [Field K] {r s : ErhRaw K S} :
    (toOaiRaw r).Rel (toOaiRaw s) ↔ r.Rel s := by
  rfl

def toErhObjFun {K S : Type} [Field K] : OaiObj K S → ErhObj K S :=
  Quotient.lift (fun r => (toErhRaw r).obj) (fun _ _ h =>
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_eq.mpr
      (toErhRaw_rel_iff.mpr h))

def toOaiObjFun {K S : Type} [Field K] : ErhObj K S → OaiObj K S :=
  Quotient.lift (fun r => (toOaiRaw r).obj) (fun _ _ h =>
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_eq.mpr
      (toOaiRaw_rel_iff.mpr h))

lemma toOaiObjFun_toErhObjFun {K S : Type} [Field K] (x : OaiObj K S) :
    toOaiObjFun (toErhObjFun x) = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rfl

lemma toErhObjFun_toOaiObjFun {K S : Type} [Field K] (x : ErhObj K S) :
    toErhObjFun (toOaiObjFun x) = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rfl

lemma toErhObjFun_mul {K S : Type} [Field K] (x y : OaiObj K S) :
    toErhObjFun (x * y) = toErhObjFun x * toErhObjFun y := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  change (toErhRaw (r.prod s)).obj = ((toErhRaw r).prod (toErhRaw s)).obj
  apply congrArg ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj
  cases r; cases s
  simp only [toErhRaw,
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.prod,
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.prod,
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of,
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of]
  congr 1

def toErhObj {K S : Type} [Field K] : OaiObj K S ≃* ErhObj K S where
  toFun := toErhObjFun
  invFun := toOaiObjFun
  left_inv := toOaiObjFun_toErhObjFun
  right_inv := toErhObjFun_toOaiObjFun
  map_mul' := toErhObjFun_mul

@[simp] lemma toErhObj_zero {K S : Type} [Field K] :
    toErhObj (0 : OaiObj K S) = 0 := by
  change (toErhRaw (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.zero K S)).obj = 0
  rw [ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_zero]
  rfl

@[simp] lemma toErhObj_eq_zero {K S : Type} [Field K] {x : OaiObj K S} :
    toErhObj x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply toErhObj.injective
    rw [h, toErhObj_zero]
  · rintro rfl; exact toErhObj_zero

lemma toErhObj_map {K S S' : Type} [Field K] (f : S → S') (x : OaiObj K S) :
    toErhObj (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map f x) =
      ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map f (toErhObj x) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  change (toErhRaw (r.map f)).obj = ((toErhRaw r).map f).obj
  apply congrArg ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj
  cases r
  simp only [toErhRaw,
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map,
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.map,
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of,
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of]
  congr 1

lemma toErhObj_res {K S : Type} [Field K] {x y : OaiObj K S} :
    (toErhObj x).Res (toErhObj y) ↔ x.Res y := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact toErhLay_res_iff r.lay r.val s.lay s.val

lemma toErhObj_edge {K S : Type} [Field K] (a b : S) (X : Type) [Finite X] :
    toErhObj (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge K a b X).obj =
      (ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge K a b X).obj := by
  change (toErhRaw (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge K a b X)).obj = _
  apply congrArg ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj
  simp only [toErhRaw,
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge,
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge,
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of,
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of]
  congr 1

lemma image_mul_equiv {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N)
    (U V : Set M) : e '' (U * V) = (e '' U) * (e '' V) := by
  ext y
  simp only [Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (map_mul e u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, map_mul e u v⟩

lemma image_pow_equiv {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N)
    (U : Set M) (n : ℕ) : e '' (U ^ n) = (e '' U) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext y
    simp only [Set.mem_image, Set.mem_one]
    constructor
    · rintro ⟨x, rfl, rfl⟩; exact map_one e
    · rintro rfl; exact ⟨1, rfl, map_one e⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, image_mul_equiv, ih]

lemma toErhObj_live {K S : Type} [Field K] {V : Set (OaiObj K S)} :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Live V →
      ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Live (toErhObj '' V) := by
  rintro ⟨x, hx, hne⟩
  exact ⟨toErhObj x, ⟨x, hx, rfl⟩, by simpa using hne⟩

lemma toErhObj_dualBound {K S : Type} [Field K]
    {A : Set (OaiObj K S)} {c b : ℝ} {x : OaiObj K S}
    (h : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound A c b x) :
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.DualBound (toErhObj '' A) c b (toErhObj x) := by
  intro X hfin L t hobj
  have hobj' : (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of (toOaiLay L) t).obj = x := by
    apply toErhObj.injective
    exact hobj
  obtain ⟨W, hWcard, hWmem, hWtest⟩ := h X (toOaiLay L) t hobj'
  refine ⟨W, hWcard, ?_, hWtest⟩
  intro w hw
  exact ⟨(Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.of (toOaiLay L) w).obj, hWmem w hw, rfl⟩

lemma toErhObj_asympSpan {K S : Type} [Field K]
    {x : OaiObj K S} {U : Set (OaiObj K S)}
    (h : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan x U) :
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan (toErhObj x) (toErhObj '' U) := by
  intro c ε hε
  obtain ⟨A, hAfin, hAsub, hAev⟩ := h c ε hε
  let A' : ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Alpha K S :=
    Prod.map id toErhObj '' A
  refine ⟨A', hAfin.image _, ?_, ?_⟩
  · rintro _ ⟨⟨m, w⟩, hmw, rfl⟩
    obtain ⟨y, hy, hres⟩ := hAsub hmw
    refine ⟨toErhObj y, ?_, toErhObj_res.mpr hres⟩
    rw [← image_pow_equiv]
    exact ⟨y, hy, rfl⟩
  · refine hAev.mono fun n hn => ?_
    have hwords :
        toErhObj '' (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Words A n) ⊆
        ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Words A' n := by
      rintro _ ⟨_, ⟨I, hI, l, w, hl, hw, hsum, rfl⟩, rfl⟩
      refine ⟨I, hI, l, fun i => toErhObj (w i), hl, ?_, hsum, (map_prod toErhObj w Finset.univ).symm⟩
      intro i
      exact ⟨(l i, w i), hw i, rfl⟩
    have hdb := toErhObj_dualBound hn
    rw [map_pow] at hdb
    intro X hfin L t hobj
    obtain ⟨W, hWcard, hWmem, hWtest⟩ := hdb X L t hobj
    exact ⟨W, hWcard, fun w hw => hwords (hWmem w hw), hWtest⟩

lemma toErhObj_asympOrder {K S : Type} [Field K]
    {U V : Set (OaiObj K S)}
    (h : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder U V) :
    ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder (toErhObj '' U) (toErhObj '' V) := by
  intro T hTfin hTne f m x' hx' s' z' hres'
  have himgU :
      ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map f '' (toErhObj '' U) =
      toErhObj '' (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map f '' U) := by
    rw [Set.image_image, Set.image_image]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, toErhObj_map f u⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (toErhObj_map f u).symm⟩
  have himgV :
      ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map f '' (toErhObj '' V) =
      toErhObj '' (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.map f '' V) := by
    rw [Set.image_image, Set.image_image]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, toErhObj_map f v⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (toErhObj_map f v).symm⟩
  rw [himgU, ← image_pow_equiv] at hx'
  rcases hx' with ⟨x, hx, rfl⟩
  let s : OaiObj K T := toErhObj.symm s'
  let z : OaiObj K T := toErhObj.symm z'
  have hs' : toErhObj s = s' := toErhObj.apply_symm_apply s'
  have hz' : toErhObj z = z' := toErhObj.apply_symm_apply z'
  have hres : (s * x).Res z := by
    apply toErhObj_res.mp
    rw [map_mul, hs', hz']
    exact hres'
  have hspan := toErhObj_asympSpan (h T f m x hx s z hres)
  rw [hz', image_mul_equiv, Set.image_singleton, hs', image_pow_equiv, ← himgV] at hspan
  exact hspan

def transportPrice {K S : Type} [Field K] (p : ErhPrice K S) : OaiPrice K S :=
  ⟨fun x => p (toErhObj x), {
    zero := by rw [toErhObj_zero]; exact p.zero
    nonneg := fun x => p.nonneg (toErhObj x)
    mul := fun hx hy => by
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (toErhObj_res.mpr h)
    tx := fun hf hl ho => by
      obtain ⟨_, ⟨y, hy, rfl⟩, hle⟩ :=
        p.tx (hf.image _) (toErhObj_live hl)
          (by simpa [Set.image_singleton] using toErhObj_asympOrder ho)
      exact ⟨y, hy, hle⟩
  }⟩

lemma transportPrice_d {K S : Type} [Field K] (p : ErhPrice K S) :
    (transportPrice p).d = p.d := by
  funext a b
  change p (toErhObj (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge K a b (Fin 2)).obj) =
    p (ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge K a b (Fin 2)).obj
  rw [toErhObj_edge]

end Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1Aux

theorem Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1 : (Conjectures.Bsd.ShaApproxS4FlatsBridgeV1.HwFlatsApiOfP443Prop) := by
  intro hLaws hAsm hInd
  refine ⟨fun k => ?_⟩
  obtain ⟨p, hp⟩ := hAsm hLaws hInd k
  exact ⟨Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1Aux.transportPrice p,
    by rw [Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1Aux.transportPrice_d, hp]⟩
