import Mathlib
import Conjectures.LanglandsBridges.V4IntegralAdjointBasisComparison
open Filter Topology TMA EnvB ITw ResearchSupport.Defs.Ramanujan
namespace TorD
noncomputable section
abbrev X (J : Type) := J → ℤ
section Definitions
variable {F I J : Type} [Field F]
def integral (V : ValuationSubring (B F)) (x : X J → (E V)ˣ) :=
  ∀ m : X J, Valued.v (R := E V) (x m).val = 1
def points (V : ValuationSubring (B F)) (L : IntermediateField F (B F))
    (a : G F →* (X J ≃ₗ[ℤ] X J)) (x : X J → (E V)ˣ) :=
  (∀ m m' : X J, x (m + m') = x m * x m') ∧
  ∀ (γ : V.decompositionSubgroup F) (m : X J), ((x m).val,(x (a γ.val m)).val) ∈
    closure (Set.range fun y : L => (coeV V y.val,coeV V (γ.val y.val)))
def rational (V : Place F → ValuationSubring (B F)) (L : IntermediateField F (B F))
    (a : G F →* (X J ≃ₗ[ℤ] X J)) (x : ∀ v, X J → (E (V v))ˣ) :=
  ∃ b : X J → Lˣ, (∀ m m' : X J, b (m + m') = b m * b m') ∧
    (∀ (g : G F) (m : X J),g (b m).val.val = (b (a g m)).val.val) ∧
    ∀ v m,(x v m).val = coeV (V v) (b m).val.val
def desc (σ : G F →* Equiv.Perm I) (b : M I (B F)) :=
  (∀ i j,IsSeparable F (b i j)) ∧ ∀ g : G F,∀ i j,b (σ g i) (σ g j) = g (b i j)
def loc (V : ValuationSubring (B F)) (σ : G F →* Equiv.Perm I) :=
  closure {x : M I (E V) | ∃ y, desc σ y ∧ ∀ i j, x i j = coeV V (y i j)}
end Definitions

section Rationality
variable {I J F : Type} [Field F] [Fintype I] [DecidableEq I]
    {V : Place F → ValuationSubring (B F)} {L : IntermediateField F (B F)}
    {σ : G F →* Equiv.Perm I} {a : G F →* (X J ≃ₗ[ℤ] X J)}
    {w : I → X J}

omit [DecidableEq I] in
lemma characterExp {R : Type} [Field R] (y : X J → Rˣ) (hy : ∀ m n, y (m+n) = y m * y n)
    {m : X J} {q : I → ℤ} (hq : ∀ j, m j = ∑ i, q i * w i j) :
    (y m).val = ∏ i, (y (w i)).val ^ q i := by
  let f : Multiplicative (X J) →* Rˣ :=
    MonoidHom.mk' (fun x => y x.toAdd) (fun x z => hy x.toAdd z.toAdd)
  have he : m = ∑ i, q i • w i := by
    ext j
    rw [hq, Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
  have eq : y m = ∏ i, y (w i) ^ q i := by
    change f (Multiplicative.ofAdd m) = _
    rw [he,ofAdd_sum,map_prod]
    simp only [ofAdd_zsmul,map_zpow]
    rfl
  rw [eq]
  simpa only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val] using
    map_prod (Units.coeHom R) (fun i => y (w i) ^ q i) Finset.univ

lemma intoField {x : B F} (hs : IsSeparable F x)
    (hf : ∀ g : G F, (∀ y : L, g y.val = y.val) → g x = x) : x ∈ L := by
  let D := separableClosure L (B F)
  let u : D := ⟨x,mem_separableClosure_iff.mpr (hs.tower_top L)⟩
  have hu : u ∈ Set.range (algebraMap L D) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=L) u).mpr
    intro a
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (B F) a
    have he : g x = x := hf (g.restrictScalars F) (fun y => g.commutes y)
    exact Subtype.ext ((AlgEquiv.restrictNormal_apply D g u).trans he)
  obtain ⟨y,hy⟩ := hu
  have e : y.val = x := congrArg Subtype.val hy
  exact e ▸ y.property

omit [DecidableEq I] in
lemma rationalToChar
    (hw : ∀ m : X J, ∃ q : I → ℤ, ∀ j, m j = ∑ i, q i * w i j)
    (hs : ∀ g i, a g (w i) = w (σ g i))
    (ha : ∀ g : G F, (∀ y : L, g y.val = y.val) → a g = 1)
    {x : ∀ v, X J → (E (V v))ˣ} (hx : ∀ v, points (V v) L a (x v))
    (y : M I (B F)) (hy : desc σ y) (hd : ∀ v i, (x v (w i)).val = coeV (V v) (y i i)) :
    rational V L a x := by
  classical
  cases isEmpty_or_nonempty (Place F) with
  | inl h =>
    exact ⟨fun _ => 1,fun _ _ => (one_mul _).symm,fun g _ => map_one g,fun v => isEmptyElim v⟩
  | inr h =>
    obtain ⟨v⟩ := h
    have hyL (i : I) : y i i ∈ L := by
      refine intoField (hy.1 i i) (fun g hg => ?_)
      apply (coeV (V v)).injective
      rw [←hy.2 g i i,←hd,←hd,←hs,ha g hg]
      rfl
    choose q hq using hw
    let z (m : X J) := ∏ i, y i i ^ q m i
    have hz (u : Place F) (m : X J) : (x u m).val = coeV (V u) (z m) := by
      rw [characterExp (x u) (hx u).1 (hq m)]
      simp only [z,hd,map_prod,map_zpow₀]
    have hzL (m) : z m ∈ L := by
      apply L.prod_mem
      intro i _
      let c : L := ⟨_,hyL i⟩
      have he : L.val (c ^ q m i) = y i i ^ q m i := map_zpow₀ L.val c _
      rw [←he]
      exact (c ^ q m i).property
    have hn (m) : z m ≠ 0 := by
      intro he
      exact (x v m).ne_zero (by rw [hz,he,map_zero])
    let b : X J → Lˣ := fun m => Units.mk0 ⟨z m,hzL m⟩
      (fun e => hn m (congrArg Subtype.val e))
    refine ⟨b,?_,?_,hz⟩
    · intro m n
      apply Units.ext
      apply Subtype.ext
      change z (m+n) = z m * z n
      apply (coeV (V v)).injective
      rw [map_mul,←hz,←hz,←hz,(hx v).1,Units.val_mul]
    intro g m
    change g (z m) = z (a g m)
    have he (j) : a g m j = ∑ i, q m i * w (σ g i) j := by
      have em : m = ∑ i, q m i • w i := by
        ext k
        rw [hq m k,Finset.sum_apply]
        simp only [Pi.smul_apply,smul_eq_mul]
      calc
        a g m j = a g (∑ i, q m i • w i) j := congrArg (fun t => a g t j) em
        _ = _ := by simp only [map_sum,map_smul,hs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply (coeV (V v)).injective
    rw [←hz,characterExp (w:=fun i => w (σ g i)) (q:=q m) (x v) (hx v).1 he]
    simp only [z,hd,hy.2,map_prod,map_zpow₀]
end Rationality
section Product
variable {I J F : Type} [Field F] [Fintype I] [DecidableEq I]
    {V : Place F → ValuationSubring (B F)} {L : IntermediateField F (B F)}
    {σ : G F →* Equiv.Perm I} {a : G F →* (X J ≃ₗ[ℤ] X J)}
    {w : I → X J}
    {H : ∀ v, Subgroup (U I (E (V v)))} {K : ∀ v, Subgroup (H v)}

abbrev AllH (H : ∀ v, Subgroup (U I (E (V v)))) (K : ∀ v, Subgroup (H v)) :=
  RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) cofinite

lemma rationalIff [FiniteDimensional F L] [IsGalois F L]
    (hw : ∀ m : X J, ∃ q : I → ℤ, ∀ j, m j = ∑ i, q i * w i j)
    (hs : ∀ g i, a g (w i) = w (σ g i))
    (ha : ∀ g : G F, (∀ y : L, g y.val = y.val) → a g = 1)
    {x : ∀ v, X J → (E (V v))ˣ} (hx : ∀ v, points (V v) L a (x v))
    (b : AllH H K)
    (hd : ∀ v i j, (b v).val.val i j = if i=j then (x v (w i)).val else 0) :
    (∃ y, desc σ y ∧ ∀ v i j, (b v).val.val i j = coeV (V v) (y i j)) ↔ rational V L a x := by
  constructor
  · rintro ⟨y,hy,he⟩
    apply rationalToChar hw hs ha hx y hy
    intro v i
    rw [←he,hd];simp
  rintro ⟨u,_,hu,he⟩
  let f := fun i => (u (w i)).val.val
  refine ⟨Matrix.diagonal f,⟨?_,?_⟩,?_⟩
  · intro i j
    rw [Matrix.diagonal_apply]
    by_cases h : i = j
    · simp only [h,↓reduceIte]
      exact (Algebra.IsSeparable.isSeparable F (u (w j)).val).map L.val L.val.injective
    · simp only [h,↓reduceIte];exact mem_separableClosure_iff.mp (zero_mem _)
  · intro g i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,f,hu,hs]
    · simp only [Matrix.diagonal_apply, (σ g).injective.ne h, h, ↓reduceIte, map_zero]
  intro v i j
  rw [hd,Matrix.diagonal_apply]
  split
  · exact he _ _
  · exact (map_zero _).symm

lemma adelic [FiniteDimensional F L] [IsGalois F L]
    (hw : ∀ m : X J, ∃ q : I → ℤ, ∀ j, m j = ∑ i, q i * w i j)
    (hs : ∀ g i, a g (w i) = w (σ g i))
    (ha : ∀ g : G F, (∀ y : L, g y.val = y.val) → a g = 1)
    {A' : Subgroup (∀ v, X J → (E (V v))ˣ)}
    (hA : ∀ x, x ∈ A' ↔
      (∀ v, points (V v) L a (x v)) ∧ Set.Finite {v | ¬integral (V v) (x v)})
    {H' : Subgroup A'} (hH : ∀ x : A', x ∈ H' ↔ rational V L a x.val)
    (e : ∀ v, H v →* (X J → (E (V v))ˣ))
    (hi : ∀ v, Function.Injective (e v))
    (hr : ∀ v x, points (V v) L a x ↔ ∃ b, e v b=x)
    (hk : ∀ v (x:H v), x∈K v ↔ integral (V v) (e v x))
    (hd : ∀ v (x:H v) i j, x.val.val i j=if i=j then (e v x (w i)).val else 0) :
    ∃ Φ : AllH H K →* A', Function.Bijective Φ ∧ (∀ x v, (Φ x).val v = e v (x v)) ∧
      ∀ x, (∃ y, desc σ y ∧ ∀ v i j, (x v).val.val i j = coeV (V v) (y i j)) ↔ Φ x ∈ H' := by
  have ok (b : AllH H K) (v) : points (V v) L a (e v (b v)) :=
    (hr _ _).mpr ⟨_,rfl⟩
  have mem (b : AllH H K) : (fun v => e v (b v)) ∈ A' := by
    refine (hA _).mpr ⟨ok b,Filter.eventually_cofinite.mp ?_⟩
    exact (RestrictedProduct.eventually _ _ b).mono fun v hv => (hk v _).mp hv
  let Φ : AllH H K →* A' := MonoidHom.mk'
    (fun x => ⟨_,mem x⟩) (fun x y => Subtype.ext (funext fun v => map_mul (e v) (x v) (y v)))
  refine ⟨Φ,⟨?_,?_⟩,fun x v => rfl,?_⟩
  · intro x y h
    exact RestrictedProduct.ext _ _ fun v => hi v (congrFun (congrArg Subtype.val h) v)
  · intro y
    have hy := (hA _).mp y.property
    choose x hx using fun v => (hr _ _).mp (hy.1 v)
    have good : ∀ᶠ v in cofinite, x v ∈ K v :=
      (Filter.eventually_cofinite.mpr hy.2).mono fun v hv => (hk v _).mpr (by rw [hx];exact hv)
    exact ⟨⟨x,good⟩,Subtype.ext (funext hx)⟩
  intro x
  rw [hH]
  exact rationalIff hw hs ha (ok x) x (fun v => hd v _)

end Product

section ExtendMatrix
open UniformSpace
lemma compDG {F : Type} [Field F] {v : Place F} {V : ValuationSubring (B F)} {g : G F} (hv : V.comap (algebraMap F (B F)) = v.val)
    (hg : ∀ z ∈ V, g z ∈ V) :
    ∃ τ : E V →+* E V, Continuous τ ∧ ∀ z, τ (coeV V z) = coeV V (g z) := by
  let j := WithVal.equiv V.valuation
  let f := (coeV V).comp (g.toRingHom.comp j.toRingHom)
  have : IsDiscreteValuationRing v.val := v.property
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have tend := genUniform v V hv t ht
  have cf : Continuous f := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at tend ⊢
    intro γ _
    obtain ⟨n,hn⟩ := (tend γ trivial).exists
    let a := algebraMap F (B F) (t.val ^ n)
    have an : a ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero n (fun e => ht.ne_zero (Subtype.ext e)))
    have ea : coeV V a = emb V t.val ^ n := map_pow (emb V) _ _
    have he : ∀ᶠ x : WithVal V.valuation in 𝓝 0, x / j.symm a ∈ ov (WithVal V.valuation) := by
      have ct : Continuous (fun x : WithVal V.valuation => x / j.symm a) :=
        continuous_id.div_const _
      apply (ct.tendsto 0).eventually
      apply (Valued.isOpen_valuationSubring _).eventually_mem
      simp only [zero_div]
      exact zero_mem _
    filter_upwards [he] with x hx
    have hv' : j x / a ∈ V := by
      have h' : V.valuation (j (x / j.symm a)) ≤ 1 := hx
      rw [map_div₀,RingEquiv.apply_symm_apply,V.valuation_le_one_iff] at h'
      exact h'
    have hs : small (O V) (emb V t.val ^ n) (f x) := by
      refine ⟨_,(memO V _).mpr (hg _ hv'),?_⟩
      change coeV V (g (j x)) = _
      rw [←ea,←map_mul,show a * g (j x / a) = g (j x) from by
        rw [map_div₀,show g a = a from g.commutes _,mul_div_cancel₀ _ an]]
    exact lt_of_le_of_lt (small_le hs) hn
  exact ⟨Completion.extensionHom f cf,Completion.continuous_extension,fun z =>
    Completion.extensionHom_coe f cf (j.symm z)⟩

end ExtendMatrix
section Equiv
variable {F J : Type} [Field F] {L : IntermediateField F (B F)}
  {v : Place F} {V : ValuationSubring (B F)}

lemma actFactor [FiniteDimensional F L] [IsGalois F L] (a : G F →* (X J ≃ₗ[ℤ] X J))
    (ha : ∀ g : G F, (∀ y : L, g y.val = y.val) → a g = 1) :
    ∃ a' : (L ≃ₐ[F] L) →* (X J ≃ₗ[ℤ] X J), ∀ g : G F, a' (g.restrictNormal L) = a g := by
  let f : G F →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  have same {x y : G F} (he : f x = f y) : a x = a y := by
    apply mul_inv_eq_one.mp
    rw [←map_inv,←map_mul]
    apply ha
    have h : f (x*y⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
    intro z
    exact (AlgEquiv.restrictNormal_apply L (x*y⁻¹) z).symm.trans
      (congrArg (fun u : L ≃ₐ[F] L => (u z).val) h)
  have sur : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective (B F)
  choose s hs using sur
  let g : (L ≃ₐ[F] L) →* (X J ≃ₗ[ℤ] X J) :=
    MonoidHom.mk' (fun x => a (s x)) (fun x y => by
      rw [←map_mul]
      exact same (by rw [hs,map_mul,hs,hs]))
  exact ⟨g,fun x => same (hs (f x))⟩

lemma compDec (hv : V.comap (algebraMap F (B F)) = v.val)
    (γ : V.decompositionSubgroup F) :
    ∃ τ : E V →+* E V, Continuous τ ∧ ∀ z, τ (coeV V z) = coeV V (γ.val z) :=
  compDG hv (fun z hz => (γ • (⟨z,hz⟩ : V)).property)
end Equiv

section MatrixChart
variable {I J F R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field F] [Field R]

def mxTile (w : I → X J) (z : X J → Rˣ) : U I R where
  val := Matrix.diagonal (fun i => (z (w i)).val)
  inv := Matrix.diagonal (fun i => (z (w i)).inv)
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

omit [Fintype J] [DecidableEq J] in
lemma mxMul (w : I → X J) (z z' : X J → Rˣ) :
    mxTile w (z * z') = mxTile w z * mxTile w z' := by
  apply Units.ext
  change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  rfl

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma mxEval (w : I → X J) (z : X J → Rˣ) (hz : ∀ v u,z (v+u)=z v*z u)
    (m : X J) (a : I → ℤ) (ha : ∀ j,m j=∑ i,a i * w i j) :
    z m = ∏ i,z (w i) ^ a i := by
  let f : X J →+ Additive Rˣ := AddMonoidHom.mk' (fun m => Additive.ofMul (z m))
    (fun u v => congrArg Additive.ofMul (hz u v))
  have hm : m = ∑ i,a i • w i := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    simpa only [zsmul_eq_mul,Int.cast_id] using ha j
  change (f m).toMul = _
  rw [hm,map_sum,toMul_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zsmul,toMul_zsmul]; rfl

omit [Fintype J] [DecidableEq J] in
lemma mxInj (w : I → X J) (hw : ∀ m:X J, ∃ a:I → ℤ, ∀ j,m j=∑ i,a i * w i j)
    {z z' : X J → Rˣ} (hz : ∀ v u,z (v+u)=z v*z u) (hz' : ∀ v u,z' (v+u)=z' v*z' u)
    (h : mxTile w z = mxTile w z') : z = z' := by
  have he (i : I) : z (w i) = z' (w i) := by
    apply Units.ext
    simpa [mxTile] using congrArg (fun a : U I R => a.val i i) h
  funext m
  obtain ⟨a,ha⟩ := hw m
  rw [mxEval w z hz _ a ha,mxEval w z' hz' _ a ha]
  simp only [he]

lemma mxCoords (z : X J → Rˣ) (hz : ∀ v u,z (v+u)=z v*z u) :
    ∀ m : X J, z m = ∏ i,z (Pi.single i 1) ^ m i := by
  intro m
  apply mxEval (fun i : J => Pi.single i 1) z hz m m
  intro j
  simp [Pi.single_apply,mul_ite]

variable {S : Set (MvPolynomial (Z I) ℤ)} {σ : G F →* Equiv.Perm I}
    {V : ValuationSubring (B F)} {L : IntermediateField F (B F)}
    {a : G F →* (X J ≃ₗ[ℤ] X J)} {H : Subgroup (U I (E V))} {K : Subgroup H}

omit [Fintype J] [DecidableEq J] in
lemma mxCont (w : I → X J) (hw : ∀ m:X J, ∃ a:I → ℤ, ∀ j,m j=∑ i,a i * w i j)
    (e : H → X J → (E V)ˣ) (he : ∀ x : H, mxTile w (e x) = x.val)
    (hz : ∀ x : H, ∀ m m', e x (m+m') = e x m * e x m') : Continuous e := by
  have hwc (i : I) : Continuous fun x : H => e x (w i) := by
    have hv : (fun x : H => (e x (w i)).val) = (fun x : H => x.val.val i i) := by
      funext x
      rw [← he x]
      simp [mxTile]
    have hi : (fun x : H => (e x (w i)).inv) = (fun x : H => x.val.inv i i) := by
      funext x
      rw [← he x]
      simp [mxTile]
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous fun x : H => (e x (w i)).val
      rw [hv]
      have h : Continuous (fun x : H => x.val.val) := Units.continuous_val.comp continuous_subtype_val
      exact (continuous_apply i).comp ((continuous_apply i).comp h)
    · change Continuous fun x : H => (e x (w i)).inv
      rw [hi]
      have h : Continuous (fun x : H => x.val.inv) := Units.continuous_coe_inv.comp continuous_subtype_val
      exact (continuous_apply i).comp ((continuous_apply i).comp h)
  apply continuous_pi
  intro m
  obtain ⟨a,ha⟩ := hw m
  rw [show (fun x => e x m) = (fun x => ∏ i,e x (w i)^a i) from
    funext fun x => mxEval w (e x) (hz x) _ a ha]
  exact continuous_finsetProd _ fun i _ => (hwc i).zpow _

omit [Fintype J] [DecidableEq J] in
lemma mxIntegral (w : I → X J) (hw : ∀ m:X J, ∃ a:I → ℤ, ∀ j,m j=∑ i,a i * w i j)
    (z : X J → (E V)ˣ) (hz : ∀ m m', z (m+m') = z m * z m') :
    (∀ i j,(mxTile w z).val i j∈O V ∧ (mxTile w z).inv i j∈O V) ↔ integral V z := by
  constructor
  · intro h
    have h1 (i : I) : Valued.v (z (w i)).val = 1 := by
      have hm := h i i
      simp only [mxTile,Matrix.diagonal_apply_eq] at hm
      rw [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val] at hm
      change Valued.v (z (w i)).val ≤ 1 ∧ Valued.v (z (w i)).val⁻¹ ≤ 1 at hm
      rw [map_inv₀,inv_le_one₀ (Valued.v.pos_iff.mpr (z (w i)).ne_zero)] at hm
      exact le_antisymm hm.1 hm.2
    intro m
    obtain ⟨e,he⟩ := hw m
    rw [mxEval w z hz _ e he,Units.coe_prod,map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [Units.val_zpow_eq_zpow_val,map_zpow₀,h1,one_zpow]
  intro h i j
  simp only [mxTile,Matrix.diagonal_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij,ite_eq_left hij,Units.inv_eq_val_inv,Units.val_inv_eq_inv_val]
    change Valued.v (z (w i)).val ≤ 1 ∧ Valued.v (z (w i)).val⁻¹ ≤ 1
    rw [map_inv₀,h (w i),inv_one]
    exact ⟨le_rfl,le_rfl⟩
  rw [ite_eq_right hij,ite_eq_right hij]
  exact ⟨zero_mem _,zero_mem _⟩

lemma matrixChart (w : I → X J) (hw : ∀ m:X J,∃ e:I → ℤ,∀ j,m j=∑ i,e i * w i j)
    (hT : ∀ g:U I (E V), ICv.good S g ↔
      ∃ t:J→(E V)ˣ, g.val=Matrix.diagonal fun i => (∏ j,t j ^ w i j).val)
    (hH : ∀ g, g∈H ↔ ICv.good S g ∧ g.val∈loc V σ)
    (hK : ∀ g:H,g∈K ↔ ∀ i j,g.val.val i j∈O V ∧ g.val.inv i j∈O V)
    (hl : ∀ x:X J→(E V)ˣ, (∀ m n,x (m+n)=x m*x n) →
      ((Matrix.diagonal fun i => (x (w i)).val) ∈ loc V σ ↔ points V L a x)) :
    ∃ e : H →* (X J → (E V)ˣ), Function.Injective e ∧ Continuous e ∧
      (∀ x, points V L a x ↔ ∃ b, e b=x) ∧
      (∀ x:H, x∈K ↔ integral V (e x)) ∧
      (∀ x:H, ∀ i j, x.val.val i j=if i=j then (e x (w i)).val else 0) := by
  have lift (g : H) : ∃ z : X J → (E V)ˣ,
      mxTile w z = g.val ∧ points V L a z := by
    obtain ⟨hg,hm⟩ := (hH _).mp g.property
    obtain ⟨t,ht⟩ := (hT _).mp hg
    let z := fun m : X J => ∏ j,t j ^ m j
    have hz (m m' : X J) : z (m+m') = z m*z m' := by
      simp only [z,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]
    rw [ht] at hm
    exact ⟨z,Units.ext ht.symm,(hl _ hz).mp hm⟩
  choose z he hz using lift
  have zm (g : H) := (hz g).1
  let e : H →* (X J → (E V)ˣ) :=
    { toFun := z
      map_one' := by
        apply mxInj w hw (zm 1) (by simp)
        rw [he]
        apply Units.ext
        simp [mxTile]
      map_mul' := by
        intro g g'
        apply mxInj w hw (zm _)
        · intro m m'
          simp only [Pi.mul_apply,zm]
          ac_rfl
        rw [mxMul,he,he,he]
        rfl }
  refine ⟨e,?_,mxCont w hw z he zm,?_,?_,?_⟩
  · intro g g' hgg
    exact Subtype.ext ((he g).symm.trans ((congrArg (mxTile w) hgg).trans (he g')))
  · intro x
    constructor
    · intro hx
      have hc : ICv.good S (mxTile w x) := by
        apply (hT _).mpr
        refine ⟨fun i => x (Pi.single i 1),?_⟩
        apply congrArg Matrix.diagonal
        exact funext fun i => congrArg Units.val (mxCoords x hx.1 (w i))
      have hm : mxTile w x ∈ H := (hH _).mpr ⟨hc,(hl x hx.1).mpr hx⟩
      let g : H := ⟨mxTile w x,hm⟩
      exact ⟨g,mxInj w hw (zm g) hx.1 (he g)⟩
    rintro ⟨g,rfl⟩
    exact hz g
  · intro g
    rw [hK,←he]
    exact mxIntegral w hw _ (zm g)
  intro g i j
  rw [←he]
  exact Matrix.diagonal_apply _ i j

end MatrixChart

section MatrixCompact
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    {S : Set (MvPolynomial (Z I) ℤ)} {σ : G F →* Equiv.Perm I}
    {v : Place F} {V : ValuationSubring (B F)}
    {H : Subgroup (U I (E V))} {K : Subgroup H}

lemma matrixKO (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] (hv : V.comap (algebraMap F (B F))=v.val)
    (hH : ∀ g,g∈H ↔ ICv.good S g ∧ g.val∈loc V σ)
    (hK : ∀ g:H,g∈K ↔ ∀ i j,g.val.val i j∈O V ∧ g.val.inv i j∈O V) :
    IsCompact (K : Set H) ∧ IsOpen (K : Set H) := by
  have eK : K = cut H (O V) := by
    ext g
    rw [hK]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  have closed : IsClosed (H : Set (U I (E V))) := by
    rw [show (H : Set (U I (E V))) =
       {x : U I (E V) | ICv.good S x} ∩ Units.val ⁻¹' loc V σ from Set.ext hH]
    exact (ICv.cl S).inter (isClosed_closure.preimage Units.continuous_val)
  have le : loc V σ ⊆ closure (source (splitD F I) σ (coeV V)) := by
    apply closure_mono
    rintro x ⟨y,⟨hy,he⟩,hx⟩
    refine ⟨y,⟨hy,?_⟩,Matrix.ext fun i j => hx i j⟩
    intro g
    change tw (splitD F I) σ g y = y
    rw [spEq]
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply,←he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  obtain ⟨T,hT,ht⟩ := compactMatrices (splitD F I) σ v V hv k 1
  rw [eK]
  apply And.symm
  apply ccut H (O V) closed (Valued.isOpen_valuationSubring _) (Valued.isClosed_valuationSubring _) T hT
  intro x hx
  have h := ht _ (le (((hH _).mp x.property).2))
  change reg (O V) (1 * x.val.val * 1) → 1 * x.val.val * 1 ∈ T at h
  rw [one_mul,mul_one] at h
  exact h hx.1
end MatrixCompact

section Polar
variable {F J : Type} [Field F] {v : Place F} {V : ValuationSubring (B F)}
  {L : IntermediateField F (B F)} {a : G F →* (X J ≃ₗ[ℤ] X J)}
  {x : X J → (E V)ˣ}

lemma val_conj (γ : V.decompositionSubgroup F) (y : B F) :
    V.valuation (γ.val y) = V.valuation y := by
  have he : V.valuation.IsEquiv (V.valuation.comap γ.val.toRingHom) := by
    apply Valuation.isEquiv_of_val_le_one
    intro z
    change V.valuation z ≤ 1 ↔ V.valuation (γ.val z) ≤ 1
    rw [V.valuation_le_one_iff,V.valuation_le_one_iff]
    constructor
    · exact fun hz => (γ • (⟨z,hz⟩ : V)).property
    · intro hz
      have h : γ.val.symm (γ.val z) ∈ V := (γ⁻¹ • (⟨_,hz⟩ : V)).property
      rwa [AlgEquiv.symm_apply_apply] at h
  obtain ⟨n,r,hn,_,er⟩ := V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R:=F) y)
  rw [← map_pow] at er
  have e : V.valuation (γ.val (y ^ n)) = V.valuation (γ.val (algebraMap F (B F) r)) :=
    he.eq_iff.mp er
  rw [map_pow,map_pow,γ.val.commutes,← er,map_pow] at e
  exact (pow_left_inj₀ zero_le zero_le hn.ne').mp e

lemma val_fixed (hx : points V L a x) (γ : V.decompositionSubgroup F) (m : X J) :
    Valued.v (R := E V) (x (a γ.val m)).val = Valued.v (R := E V) (x m).val := by
  let S (t : (E V)ˣ) := {z : E V | Valued.v.restrict z = Valued.v.restrict t.val}
  have op (t : (E V)ˣ) : IsOpen (S t) :=
    Valued.isOpen_sphere _ ((map_ne_zero _).mpr t.ne_zero)
  obtain ⟨_,⟨h,h'⟩,⟨y,rfl⟩⟩ := mem_closure_iff.mp (hx.2 γ m)
    (S (x m) ×ˢ S (x (a γ.val m))) ((op _).prod (op _)) ⟨rfl,rfl⟩
  have h1 : V.valuation y.val = Valued.v (x m).val :=
    (Valued.valuedCompletion_apply (WithVal.toVal V.valuation y.val)).symm.trans
      (Valued.v.restrict_inj.mp h)
  have h2 : V.valuation (γ.val y.val) = Valued.v (x (a γ.val m)).val :=
    (Valued.valuedCompletion_apply (WithVal.toVal V.valuation (γ.val y.val))).symm.trans
      (Valued.v.restrict_inj.mp h')
  exact h2.symm.trans ((val_conj γ _).trans h1)

lemma powloc {K : Type} [Field K] {u : PS K →+* E V}
    (hu : IntegralPS v V u) {z : E V} (hz : z ≠ 0) (hz' : ∃ f, u f = z) :
    ∃ k : ℕ, Valued.v z = Valued.v (u PowerSeries.X) ^ k := by
  obtain ⟨f,rfl⟩ := hz'
  have hf : f ≠ 0 := fun e => hz (e ▸ map_zero u)
  let w := u.codRestrict (O V) hu.mem
  have ht := (PowerSeries.isUnit_divided_by_X_pow_order hf).map w
  have hv : Valued.v (u (PowerSeries.divXPowOrder f)) = 1 :=
    (Valued.v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one).mpr
      (((O V).valuation_eq_one_iff (w _)).mp ht)
  refine ⟨f.order.toNat,?_⟩
  conv_lhs => rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f:=f)]
  rw [map_mul,map_mul,hv,mul_one,map_pow,map_pow]

lemma powinertia (p : ℕ) [Fact p.Prime] [CharP F p]
    [FiniteDimensional F L] [IsGalois F L] [Finite (IsLocalRing.ResidueField v.val)]
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (hi : ∀ γ∈V.inertiaSubgroup F,a γ.val=1)
    {u : PS (B (ZMod p)) →+* E V} (hu : IntegralPS v V u)
    (y : L) (hy : ∀ g : G F,a g=1 → g y.val=y.val) (hn : coeV V y.val ≠ 0) :
    ∃ k : ℤ, Valued.v (coeV V y.val) = Valued.v (u PowerSeries.X) ^ k := by
  let D := a.ker.map (AlgEquiv.restrictNormalHom L)
  have : D.Normal := Subgroup.Normal.map (inferInstance : a.ker.Normal)
    (AlgEquiv.restrictNormalHom L) (AlgEquiv.restrictNormalHom_surjective (B F))
  let M := (IntermediateField.fixedField a.ker) ⊓ L
  have ee : M = IntermediateField.lift (IntermediateField.fixedField D) :=
    InfiniteGalois.restrict_fixedField a.ker L
  have : FiniteDimensional F M := by
    rw [ee]
    exact Module.Finite.equiv (IntermediateField.liftAlgEquiv
      (IntermediateField.fixedField D)).toLinearEquiv
  have : IsGalois F M := by
    rw [ee]
    exact IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv
      (IntermediateField.fixedField D))
  have hM : y.val ∈ M :=
    ⟨(IntermediateField.mem_fixedField_iff _ _).mpr hy,y.property⟩
  have hI : ∀ γ∈V.inertiaSubgroup F, ∀ b∈M, γ.val b=b :=
    fun γ hg b hb => (IntermediateField.mem_fixedField_iff _ _).mp hb.1 _ (hi γ hg)
  rcases V.mem_or_inv_mem y.val with hyV | hyV
  · obtain ⟨n,he⟩ := powloc hu hn (TwistJ.inertUnram p hv hI hM hyV u hu)
    exact ⟨n,by rw [he,zpow_natCast]⟩
  · have hn' : coeV V y.val⁻¹ ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero hn
    obtain ⟨n,he⟩ := powloc hu hn' (TwistJ.inertUnram p hv hI (M.inv_mem hM) hyV u hu)
    rw [map_inv₀,map_inv₀] at he
    exact ⟨-(n : ℤ),by rw [zpow_neg,zpow_natCast,←he,inv_inv]⟩

lemma chooseParam (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (IsLocalRing.ResidueField v.val)]
    (hv : V.comap (algebraMap F (B F)) = v.val)
    {t : E V} (ht : t ∈ ground (coeV V)) (hn : t ≠ 0)
    (htv : Valued.v t < 1)
    (hb : ∀ x∈ground (coeV V), Valued.v x < 1 →
      ∃ y∈ground (coeV V), Valued.v y ≤ 1 ∧ x=t*y) :
    ∃ u : PS (B (ZMod p)) →+* E V, IntegralPS v V u ∧
      Valued.v (u PowerSeries.X) = Valued.v t := by
  let R := B (ZMod p)
  let : Algebra (ZMod p) (B F) := ZMod.algebra _ _
  let ι' : R →ₐ[ZMod p] B F := IsAlgClosed.lift
  let ι := ι'.toRingHom
  have hk : finiteOver R p := finiteOverB p
  have : CharP (E V) p :=
    CharP.of_ringHom_of_ne_zero (emb V) p (Fact.out : p.Prime).ne_zero
  have : ExpChar (O V) p := (O V).subtype.expChar (fun x y e => Subtype.ext e) p
  have : IsDiscreteValuationRing v.val := v.property
  obtain ⟨n,_,card,q,_,_⟩ := localFrob p hk ι hv
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have tend := genUniform v V hv π hπ
  obtain ⟨u,_,ux,um⟩ := getEv ((coeV V).comp ι)
    (fun z => (memO V _).mpr (cMem hk ι V z)) ((TMA.memV v V hv _).mpr π.property) tend
  obtain ⟨hu,_⟩ := basicExpansion hv hπ ux um tend card q
  refine ⟨u,hu,le_antisymm ?_ ?_⟩
  · obtain ⟨y,_,hy,he⟩ := hb _ (ux.symm ▸ memEmb V π.val) hu.ini
    rw [he,map_mul]
    exact mul_le_of_le_one_right zero_le hy
  · have nz : Valued.v.restrict t ≠ 0 := (map_ne_zero _).mpr hn
    change t ∈ closure (Set.range (emb V)) at ht
    obtain ⟨_,hz,b,rfl⟩ := mem_closure_iff.mp ht
      {z | Valued.v.restrict z = Valued.v.restrict t}
      (Valued.isOpen_sphere (E V) nz) (by exact rfl)
    have he : Valued.v (emb V b) = Valued.v t := Valued.v.restrict_inj.mp hz
    have hbn : emb V b ≠ 0 := (map_ne_zero (Valued.v (R:=E V))).mp
      (he.symm ▸ (map_ne_zero (Valued.v (R:=E V))).mpr hn)
    have hb' : b ∈ v.val := (TMA.memV v V hv b).mp (he.trans_lt htv).le
    obtain ⟨k,hk⟩ := powloc hu hbn (hu.base b hb')
    have hk0 : 1 ≤ k := by
      apply Nat.one_le_iff_ne_zero.mpr
      rintro rfl
      rw [pow_zero,he] at hk
      exact htv.ne hk
    rw [←he,hk]
    simpa only [pow_one] using pow_le_pow_of_le_one zero_le hu.ini.le hk0

lemma diagonal_point {z : E V} (hz : z ∈ ground (coeV V)) (γ : V.decompositionSubgroup F) :
    (z,z) ∈ closure (Set.range fun y:L => (coeV V y.val,coeV V (γ.val y.val))) := by
  change z ∈ closure (Set.range (emb V)) at hz
  refine map_mem_closure (f := fun y => (y,y)) (continuous_id.prodMk continuous_id) hz ?_
  rintro _ ⟨b,rfl⟩
  refine ⟨algebraMap F L b,?_⟩
  change (coeV V (algebraMap F (B F) b),coeV V (γ.val (algebraMap F (B F) b))) = _
  rw [γ.val.commutes]
  rfl

lemma split_character {t : E V} (ht : t ∈ ground (coeV V)) (hn : t ≠ 0)
    (htv : Valued.v t < 1) (hx : points V L a x)
    (h : ∀ m, ∃ k : ℤ, Valued.v (x m).val = Valued.v t ^ k) :
    ∃ μ : X J →+ ℤ, (∀ γ : V.decompositionSubgroup F, ∀ m : X J, μ (a γ.val m) = μ m) ∧
      (∀ m, Valued.v (x m).val = Valued.v t ^ μ m) ∧
      ∃ y, points V L a y ∧ ∀ m, (y m).val = t ^ μ m := by
  choose q hq using h
  have pos : 0 < Valued.v t := by simp [pos_iff_ne_zero,hn]
  have add (m n : X J) : q (m+n) = q m + q n := by
    apply (zpow_right_inj₀ pos htv.ne).mp
    rw [←hq,hx.1,Units.val_mul,map_mul,hq,hq,zpow_add₀ pos.ne']
  let μ := AddMonoidHom.mk' q add
  have inv (γ : V.decompositionSubgroup F) (m : X J) : μ (a γ.val m) = μ m := by
    change q _ = q _
    apply (zpow_right_inj₀ pos htv.ne).mp
    rw [←hq,←hq]
    exact val_fixed hx γ m
  let y := fun m => (Units.mk0 t hn) ^ (μ m)
  have yv (m) : (y m).val = t ^ μ m := Units.val_zpow_eq_zpow_val _ _
  refine ⟨μ,inv,hq,y,⟨?_,?_⟩,yv⟩
  · intro m n
    change (Units.mk0 t hn) ^ μ (m+n) = _
    rw [map_add,zpow_add]
  · intro γ m
    rw [yv,yv,inv γ]
    exact diagonal_point ((ground (coeV V)).zpow_mem ht _) γ

lemma fromApprox (p : ℕ) [Fact p.Prime] [CharP F p]
    [FiniteDimensional F L] [IsGalois F L] [Finite (IsLocalRing.ResidueField v.val)]
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (hi : ∀ γ∈V.inertiaSubgroup F,a γ.val=1)
    {u : PS (B (ZMod p)) →+* E V} (hu : IntegralPS v V u)
    {z : E V} (hn : z ≠ 0)
    (hz : z ∈ closure {r : E V | ∃ y:L, (∀g:G F, a g=1 → g y.val=y.val) ∧ r=coeV V y.val}) :
    ∃ k : ℤ, Valued.v z = Valued.v (u PowerSeries.X) ^ k := by
  have nz : Valued.v.restrict z ≠ 0 := (map_ne_zero _).mpr hn
  obtain ⟨_,h,y,hy,rfl⟩ := mem_closure_iff.mp hz
    {r | Valued.v.restrict r = Valued.v.restrict z}
    (Valued.isOpen_sphere (E V) nz) (by exact rfl)
  have he : Valued.v (coeV V y.val) = Valued.v z := Valued.v.restrict_inj.mp h
  have hbn : coeV V y.val ≠ 0 := (map_ne_zero (Valued.v (R:=E V))).mp
    (he.symm ▸ (map_ne_zero (Valued.v (R:=E V))).mpr hn)
  rw [←he]
  exact powinertia p hv hi hu y hy hbn

lemma polarAux (p : ℕ) [Fact p.Prime] [CharP F p]
    [FiniteDimensional F L] [IsGalois F L] [Finite (IsLocalRing.ResidueField v.val)]
    {H : Type} [Group H] {K : Subgroup H}
    (e : H →* (X J → (E V)ˣ)) (he : ∀ x, points V L a x ↔ ∃ b, e b = x)
    (hk : ∀ x:H,x∈K ↔ integral V (e x))
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (hi : ∀ γ∈V.inertiaSubgroup F,a γ.val=1)
    (hap : ∀ x, points V L a x → ∀ m : X J,
      (x m).val ∈ closure {r : E V | ∃ y:L, (∀g:G F, a g=1 → g y.val=y.val) ∧ r=coeV V y.val}) :
    let base := closure (Set.range fun x:F => coeV V (algebraMap F (B F) x))
    ∀ t:E V,t∈base → t≠0 →
      (∀ x∈base,Valued.v (R := E V) x < 1 ↔
        ∃ y∈base, Valued.v (R := E V) y ≤ 1 ∧ x=t*y) →
      ∀ x:H,∃! μ:X J →+ ℤ,
        (∀ (γ:V.decompositionSubgroup F) (m:X J),μ (a γ.val m)=μ m) ∧
        ∃ b:H, (∀ m:X J,(e b m).val=t ^ μ m) ∧ ∃ u∈K,x=b*u := by
  intro base t ht hn hbase x
  have htv : Valued.v t < 1 := (hbase t ht).mpr
    ⟨1,(ground (coeV V)).one_mem,(map_one _).le,(mul_one _).symm⟩
  obtain ⟨u,hu,hut⟩ := chooseParam p hv ht hn htv (fun x h => (hbase x h).mp)
  have hx : points V L a (e x) := (he _).mpr ⟨x,rfl⟩
  have hpow (m : X J) : ∃ k : ℤ, Valued.v (e x m).val = Valued.v t ^ k := by
    rw [←hut]
    exact fromApprox p hv hi hu (e x m).ne_zero (hap _ hx m)
  obtain ⟨μ,hm,hq,y,hy,hey⟩ := split_character ht hn htv hx hpow
  obtain ⟨b,rfl⟩ := (he y).mp hy
  refine ⟨μ,⟨hm,b,hey,b⁻¹*x,(hk _).mpr ?_,(mul_inv_cancel_left b x).symm⟩,?_⟩
  · intro m
    rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,Units.val_mul,Units.val_inv_eq_inv_val,
      map_mul,map_inv₀,hey,map_zpow₀,hq]
    exact inv_mul_cancel₀ (zpow_ne_zero _ ((map_ne_zero (Valued.v (R:=E V))).mpr hn))
  · rintro ν ⟨_,c,hc,d,hd,ex⟩
    have pos : 0 < Valued.v t := by simp [pos_iff_ne_zero,hn]
    apply AddMonoidHom.ext
    intro m
    apply (zpow_right_inj₀ pos htv.ne).mp
    have hd' := (hk d).mp hd m
    rw [←hq,ex,map_mul,Pi.mul_apply,Units.val_mul,map_mul,hc,hd',mul_one,map_zpow₀]

end Polar

section Separation
open TwistJ.UR IsLocalRing C3.FrobWork
open scoped Pointwise
variable {F : Type} [Field F] {V : ValuationSubring (B F)} {v : Place F}
    {L : IntermediateField F (B F)}

lemma autCycle (g : G F) (x : B F) : ∃ n : ℕ, 0 < n ∧ (g ^ n) x = x := by
  let P := minpoly F x
  let Y := {z : B F | z ∈ P.aroots (B F)}
  have : Finite Y := (P.aroots (B F)).finite_toSet
  let f : Y → Y := fun z => ⟨g z.val,by
    obtain ⟨hne,he⟩ := Polynomial.mem_aroots.mp z.property
    exact Polynomial.mem_aroots.mpr ⟨hne,by rw [Polynomial.aeval_algHom_apply,he,map_zero]⟩⟩
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  let z : Y := ⟨x,Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
    minpoly.aeval F x⟩⟩
  have he (n : ℕ) : (g ^ n) x = (f^[n] z).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,Function.iterate_succ_apply']
  obtain ⟨n,hn,eq⟩ := hin.mem_periodicPts z
  exact ⟨n,hn,(he n).trans (congrArg Subtype.val eq)⟩

lemma preservesVal {g : G F} (hg : ∀ x ∈ V, g x ∈ V) : g ∈ V.decompositionSubgroup F := by
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change g⁻¹ x ∈ V ↔ x ∈ V
  constructor
  · intro h
    simpa using hg _ h
  intro h
  obtain ⟨n,hn,e⟩ := autCycle g x
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpow (k : ℕ) : (g^k) x ∈ V := by
    induction k with
    | zero => exact h
    | succ k ih => rw [pow_succ',AlgEquiv.mul_apply]; exact hg _ ih
  rw [pow_succ',AlgEquiv.mul_apply] at e
  exact (show (g ^ n) x = g⁻¹ x from g.eq_symm_apply.mpr e) ▸ hpow n

lemma oneResiduePower (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    (z : D V) (hz : red ⊤ V z ≠ 0) :
    ∃ k : ℕ, k ≠ 0 ∧ red ⊤ V z ^ k = 1 := by
  have hp : (ringChar F).Prime := by rw [ringChar.eq F p];exact Fact.out
  obtain ⟨φ,eφ,fix⟩ := make_phi (v:=v) (A:=V) hv hp
  obtain ⟨g,hg⟩ := by_compact V φ
    (simultaneous_all V φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all V))
  let q := Nat.card (ResidueField v.val)
  let y (m : ℕ) := intoV ⊤ V (act ⊤ V (g^m) z)
  have ey (m : ℕ) : residue V (y m) = red ⊤ V z ^ q^m := by
    induction m with
    | zero => rw [pow_zero,pow_one];rfl
    | succ m ih =>
      obtain ⟨a,ha,ea⟩ := hg (y m)
      have e : y (m+1) = a := by
        apply Subtype.ext
        change (g^(m+1)) z.val = _
        rw [pow_succ',AlgEquiv.mul_apply,ha]
        rfl
      rw [e,ea,eφ,ih,pow_succ,pow_mul]
  obtain ⟨n,hn,he⟩ := autCycle g z.val
  have hq : 1 < q ^ n := one_lt_pow₀ (Finite.one_lt_card (α:=ResidueField v.val)) hn.ne'
  refine ⟨q^n - 1,by omega,?_⟩
  apply mul_right_cancel₀ hz
  rw [←pow_succ,Nat.sub_add_cancel hq.le,←ey,one_mul]
  exact congrArg (residue V) (Subtype.ext he : y n = intoV ⊤ V z)

def dGal (L : IntermediateField F (B F)) [Normal F L] (V : ValuationSubring (B F)) :=
  (V.decompositionSubgroup F).map (AlgEquiv.restrictNormalHom L)

variable [FiniteDimensional F L] [IsGalois F L]

lemma closedBad :
    IsClosed {g : G F | g.restrictNormal L ∉ dGal L V} := by
  classical
  apply isClosed_of_closure_subset
  intro g hg
  let b := Module.finBasis F L
  have ha : ∀ᶠ h in 𝓝 g, ∀ j, h (b j).val = g (b j).val :=
    eventually_all.mpr fun j => ev_agree g _
  obtain ⟨h,hh,e⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually ha).exists
  have eq : h.restrictNormal L = g.restrictNormal L := by
    have hlin : (h.restrictNormal L).toAlgHom.toLinearMap =
        (g.restrictNormal L).toAlgHom.toLinearMap := by
      apply b.ext
      intro j
      apply Subtype.ext
      change (h.restrictNormal L (b j)).val = (g.restrictNormal L (b j)).val
      rw [AlgEquiv.restrictNormal_apply,AlgEquiv.restrictNormal_apply,e]
    exact AlgEquiv.ext fun y => LinearMap.congr_fun hlin y
  exact fun ht => hh (eq.symm ▸ ht)

lemma selector₀ (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val) :
    ∃ z : D V, red ⊤ V z = 1 ∧
      ∀ g : G F, g.restrictNormal L ∉ dGal L V → red ⊤ V (act ⊤ V g z) = 0 := by
  classical
  have : CompactSpace (G F) := compact_aut F
  let T := {z : D V // red ⊤ V z ≠ 0}
  let U (z : T) := {g : G F | red ⊤ V (act ⊤ V g z.val) = 0}
  have ho (z : T) : IsOpen (U z) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro g hg
    filter_upwards [ev_agree g z.val.val] with f e
    exact (congrArg (red ⊤ V) (show act ⊤ V f z.val = act ⊤ V g z.val from Subtype.ext e)).trans hg
  have cov : {g : G F | g.restrictNormal L ∉ dGal L V} ⊆ ⋃ z, U z := by
    intro g hg
    have hit : ∃ x ∈ V, g x ∉ V := by
      by_contra! h
      exact hg ⟨g,preservesVal h,rfl⟩
    obtain ⟨x,hx,hg'⟩ := hit
    obtain ⟨y,z,hz,ey,hy,hz'⟩ := fraction_all V ⟨x,hx⟩
    let d : D V := ⟨z.val,fun σ => ⟨by simp,hz' σ⟩⟩
    let a : T := ⟨d,(hz.map (residue V)).ne_zero⟩
    apply Set.mem_iUnion.mpr
    refine ⟨a,?_⟩
    let d' := intoV ⊤ V (act ⊤ V g d)
    change residue V d' = 0
    by_contra hn
    obtain ⟨u,hu⟩ := ((residue_ne_zero_iff_isUnit d').mp hn).exists_right_inv
    have eu : g z.val * u.val = 1 := congrArg V.subtype hu
    have hxy : g y.val * u.val = g x := by
      rw [←ey]
      change g (x*z.val) * u.val = _
      rw [map_mul,mul_assoc,eu,mul_one]
    exact hg' (hxy ▸ mul_mem (hy g) u.property)
  obtain ⟨s,hs⟩ := (closedBad (L:=L) (V:=V)).isCompact.elim_finite_subcover U ho cov
  let z := ∏ a ∈ s, (a.val : D V)
  have hz : red ⊤ V z ≠ 0 := by
    unfold z
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => a.property)
  obtain ⟨k,hk,ek⟩ := oneResiduePower p hv z hz
  refine ⟨z^k,by rw [map_pow,ek],?_⟩
  intro g hg
  obtain ⟨a,ha,ea⟩ := Set.mem_iUnion₂.mp (hs hg)
  unfold z
  rw [map_pow,map_pow,map_prod,map_prod,Finset.prod_eq_zero ha ea,zero_pow hk]

lemma selectL (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val) :
    ∃ y : L, ∀ g : L ≃ₐ[F] L,
      (g ∈ dGal L V → V.valuation ((g y).val - 1) < 1) ∧
      (g ∉ dGal L V → V.valuation (g y).val < 1) := by
  classical
  obtain ⟨z,hz,hb⟩ := selector₀ p (L:=L) hv
  let w := fun _ : Unit => z
  let H := L.fixingSubgroup
  let U := tuples H w
  let t : D V := 1 - ∏ y ∈ U, (1-y ())
  have fix (s : H) : s.val t.val = t.val := by
    suffices act ⊤ V s.val t = t from congrArg Subtype.val this
    unfold t
    rw [map_sub,map_one,map_prod]
    congr 1
    refine Finset.prod_bij (fun y _ => trn s.val y) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨g,rfl⟩ := (mem_tuples _ _ _).mp hy
      exact (mem_tuples _ _ _).mpr ⟨s * g,rfl⟩
    · intro u hu v hv he
      funext i
      apply Subtype.ext
      apply s.val.injective
      exact congrArg Subtype.val (congrFun he i)
    · intro y hy
      obtain ⟨g,rfl⟩ := (mem_tuples _ _ _).mp hy
      refine ⟨_,(mem_tuples H w _).mpr ⟨s⁻¹ * g,rfl⟩,?_⟩
      change trn (s * (s⁻¹ * g)).val w = trn g.val w
      rw [mul_inv_cancel_left]
    · intro y hy
      rw [map_sub,map_one]
      rfl
  obtain ⟨k,hk⟩ := fixed_to_pow (L:=L) p t.val fix
  let y : L := ⟨_,hk⟩
  have hgood : V.valuation (y.val-1) < 1 := by
    let a := intoV ⊤ V (t ^ p^k - 1)
    have hr : residue V a = 0 := by
      change red ⊤ V (t ^ p^k - 1) = _
      rw [map_sub,map_pow,map_one]
      unfold t
      rw [map_sub,map_one,map_prod, Finset.prod_eq_zero (self_tuple H w)
        (by rw [map_sub,map_one,show red ⊤ V (w ()) = 1 from hz,sub_self]),
        sub_zero,one_pow,sub_self]
    rw [residue_eq_zero_iff,V.valuation_lt_one_iff] at hr
    exact hr
  refine ⟨y,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨f,hf,rfl⟩
    rw [AlgEquiv.restrictNormalHom_apply,←map_one f,←map_sub]
    let s : V.decompositionSubgroup F := ⟨f,hf⟩
    have hm : y.val-1 ∈ V := (V.valuation_le_one_iff _).mp hgood.le
    let b : V := ⟨_,hm⟩
    have hu : ¬ IsUnit b := (V.valuation_lt_one_iff b).mpr hgood
    have ht : ¬ IsUnit (s • b) := fun h => hu (by
      have hi := h.map (MulSemiringAction.toRingAut (V.decompositionSubgroup F) V s⁻¹)
      change IsUnit (s⁻¹ • s • b) at hi
      simpa using hi)
    exact (V.valuation_lt_one_iff _).mp ht
  intro hg
  obtain ⟨f,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=L) (B F) g
  have e (u) (hu : u ∈ U) : red ⊤ V (act ⊤ V f (u ())) = 0 := by
    obtain ⟨s,rfl⟩ := (mem_tuples _ _ _).mp hu
    apply hb (f * s.val)
    have eq : (f * s.val).restrictNormal L = f.restrictNormal L := by
      apply AlgEquiv.ext
      intro z
      apply Subtype.ext
      rw [AlgEquiv.restrictNormal_apply,AlgEquiv.restrictNormal_apply,AlgEquiv.mul_apply]
      have hs : s.val ∈ L.fixingSubgroup := s.property
      rw [IntermediateField.mem_fixingSubgroup_iff] at hs
      rw [hs _ z.property]
    rw [eq]
    exact hg
  have hz' : red ⊤ V (act ⊤ V f t) = 0 := by
    unfold t
    rw [map_sub,map_one,map_prod,map_sub,map_one,map_prod]
    rw [Finset.prod_eq_one (fun u hu => by rw [map_sub,map_one,map_sub,map_one,e u hu,sub_zero]),
      sub_self]
  let b := intoV ⊤ V (act ⊤ V f (t ^ p^k))
  have h : residue V b = 0 := by
    change red ⊤ V (act ⊤ V f (t ^ p^k)) = _
    rw [map_pow,map_pow,hz',zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  rw [residue_eq_zero_iff,V.valuation_lt_one_iff] at h
  rw [AlgEquiv.restrictNormalHom_apply]
  exact h

lemma decay (hv : V.comap (algebraMap F (B F)) = v.val) {x : B F}
    (hx : V.valuation x < 1) :
    Tendsto (fun k : ℕ => coeV V x ^ k) atTop (𝓝 0) := by
  have val (z:B F) : Valued.v (coeV V z) = V.valuation z :=
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation z)
  obtain ⟨n,r,hn,_,er⟩ := V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R:=F) x)
  have ee : Valued.v (coeV V x ^ n) = Valued.v (emb V r) := by
    rw [map_pow,val,er]
    exact (val (algebraMap F (B F) r)).symm
  have hlt : Valued.v (emb V r) < 1 := by
    rw [←ee,map_pow,val]
    exact pow_lt_one₀ zero_le hx hn.ne'
  have hr : v.val.valuation r < 1 := by
    simpa only [map_one] using (TMA.cmp v V hv r 1).mp (by simpa only [map_one] using hlt)
  let b : v.val := ⟨r,(v.val.valuation_le_one_iff _).mp hr.le⟩
  have : IsDiscreteValuationRing v.val := v.property
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have hd : π ∣ b := by
    rw [←Ideal.mem_span_singleton,←hπ.maximalIdeal_eq]
    exact (v.val.valuation_lt_one_iff b).mpr hr
  obtain ⟨c,hc⟩ := hd
  have hle : Valued.v (coeV V x ^ n) ≤ Valued.v (emb V π.val) := by
    rw [ee,show r = π.val * c.val from congrArg Subtype.val hc,map_mul,map_mul]
    exact mul_le_of_le_one_right zero_le (show Valued.v (emb V c.val) ≤ 1 from
      (TMA.memV v V hv _).mpr c.property)
  apply ITw.powRoot (m:=n) ((memO V _).mpr ((V.valuation_le_one_iff _).mp hx.le))
  have ht := genUniform v V hv π hπ
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at ht ⊢
  intro γ _
  filter_upwards [ht γ trivial] with k he
  refine lt_of_le_of_lt ?_ he
  change Valued.v.restrict ((coeV V x ^ n)^k) ≤ Valued.v.restrict (emb V π.val ^ k)
  rw [Valuation.restrict_le_iff,map_pow _ _ k,map_pow _ (emb V π.val)]
  exact pow_le_pow_left₀ zero_le hle k

lemma decayOne (p : ℕ) [Fact p.Prime] [CharP F p]
    (hv : V.comap (algebraMap F (B F)) = v.val) {x : B F}
    (hx : V.valuation (x-1) < 1) :
    Tendsto (fun k : ℕ => coeV V x ^ (p^k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => coeV V (x-1) ^ (p^k)) atTop (𝓝 0) :=
    (decay hv hx).comp (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  have hw := h.add_const 1
  have e (k : ℕ) : coeV V (x-1) ^ (p^k) + 1 = coeV V x ^ (p^k) := by
    rw [←map_pow,sub_pow_expChar_pow,one_pow,map_sub,map_one,sub_add_cancel,map_pow]
  simpa only [e,zero_add] using hw
end Separation
section Approximation
variable {F J : Type} [Field F] {v : Place F} {V : ValuationSubring (B F)}
  {L : IntermediateField F (B F)} {a : G F →* (X J ≃ₗ[ℤ] X J)}
  {x : X J → (E V)ˣ}

lemma traceWeight {R K : Type} [Field K] [Field R] [Algebra K R] [FiniteDimensional K R]
    [IsGalois K R] (T : Subgroup (R ≃ₐ[K] R)) [Fintype T] :
    ∃ c:R, ∑ g:T, g.val c = 1 := by
  let S := IntermediateField.fixedField T
  obtain ⟨c,hc⟩ := Algebra.trace_surjective S R 1
  refine ⟨c,?_⟩
  rw [←map_one (algebraMap S R),←hc,trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv (IntermediateField.subgroupEquivAlgEquiv T).toEquiv _ _ (fun _ => rfl)

def apr (V : ValuationSubring (B F)) (L : IntermediateField F (B F))
    (a : G F →* (X J ≃ₗ[ℤ] X J)) : Set (X J → E V) :=
  {z | ∃ y : X J → L, (∀ (g : G F) m, g (y m).val = (y (a g m)).val) ∧
    ∀ m, z m = coeV V (y m).val}

variable [FiniteDimensional F L] [IsGalois F L]

lemma selectSum (p : ℕ) [Fact p.Prime] [CharP F p]
    (hv : V.comap (algebraMap F (B F)) = v.val)
    [Fintype (dGal L V)] (u : (L ≃ₐ[F] L) → E V) (t : L)
    (ht : ∀ g : L ≃ₐ[F] L,
      (g ∈ dGal L V → V.valuation ((g t).val - 1) < 1) ∧
      (g ∉ dGal L V → V.valuation (g t).val < 1)) :
    Tendsto (fun k : ℕ => ∑ g : L ≃ₐ[F] L, u g * coeV V (g t).val ^ (p^k)) atTop
      (𝓝 (∑ g : dGal L V, u g.val)) := by
  classical
  have he : (∑ g : dGal L V, u g.val) =
      ∑ g : L ≃ₐ[F] L, if g ∈ dGal L V then u g else 0 := by
    rw [←Finset.sum_filter]
    exact (Finset.sum_subtype _ (p:=fun g => g ∈ dGal L V) (by simp) u).symm
  rw [he]
  apply tendsto_finsetSum
  intro g _
  by_cases hg : g ∈ dGal L V
  · rw [ite_eq_left hg]
    simpa only [mul_one] using (decayOne p hv ((ht g).1 hg)).const_mul (u g)
  rw [ite_eq_right hg]
  have h : Tendsto (fun k : ℕ => coeV V (g t).val ^ (p^k)) atTop (𝓝 0) :=
    (decay hv ((ht g).2 hg)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  simpa only [mul_zero] using h.const_mul (u g)

lemma localAverage (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (IsLocalRing.ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    [Fintype (dGal L V)] (a' : (L ≃ₐ[F] L) →* (X J ≃ₗ[ℤ] X J))
    (ha' : ∀ g : G F, a' (g.restrictNormal L) = a g) (c : L) (y : X J → L) :
    (fun m => ∑ g : dGal L V, coeV V (g.val (c * y (a' g.val⁻¹ m))).val) ∈
      closure (apr V L a) := by
  classical
  obtain ⟨t,ht⟩ := selectL p (L:=L) hv
  let b (k : ℕ) (m : X J) := ∑ g : L ≃ₐ[F] L, g ((c * y (a' g⁻¹ m)) * t ^ (p^k))
  have hb (k : ℕ) (g : G F) (m : X J) : g (b k m).val = (b k (a g m)).val := by
    rw [←AlgEquiv.restrictNormal_apply L g,←ha']
    apply congrArg Subtype.val
    unfold b
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (g.restrictNormal L)) _ _ ?_
    intro s
    change g.restrictNormal L _ = (g.restrictNormal L * s) ((c * y (a' (g.restrictNormal L * s)⁻¹ (a' (g.restrictNormal L) m))) * t ^ (p^k))
    have ee : a' (g.restrictNormal L)⁻¹ (a' (g.restrictNormal L) m) = m := by
      rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one]
      rfl
    rw [AlgEquiv.mul_apply,mul_inv_rev,map_mul a',mul_apply_eq_comp,ee]
  have htend : Tendsto (fun k : ℕ => fun m => coeV V (b k m).val) atTop
      (𝓝 fun m => ∑ g : dGal L V, coeV V (g.val (c * y (a' g.val⁻¹ m))).val) := by
    apply tendsto_pi_nhds.mpr
    intro m
    let f : L →+* E V := (coeV V).comp L.val.toRingHom
    change Tendsto (fun k => f (b k m)) _ (𝓝 (∑ g : dGal L V, f (g.val (c * y (a' g.val⁻¹ m)))))
    simpa only [b,map_sum,map_mul,map_pow] using!
      selectSum p hv (fun g => f (g (c * y (a' g⁻¹ m)))) t ht
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun k =>
    ⟨b k,hb k,fun _ => rfl⟩)


lemma simultaneous (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (IsLocalRing.ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    (ha : ∀ g : G F, (∀ y:L, g y.val = y.val) → a g = 1) (hx : points V L a x) :
    (fun m => (x m).val) ∈ closure (apr V L a) := by
  classical
  obtain ⟨a',ha'⟩ := actFactor a ha
  obtain ⟨c,hc⟩ := traceWeight (dGal L V)
  let e : L →+* E V := (coeV V).comp L.val.toRingHom
  let f (m : X J) := Filter.comap e (𝓝 (x m).val)
  have hn : (Filter.pi f).NeBot := by
    apply Filter.pi_neBot.mpr
    intro m
    apply Filter.comap_neBot_iff_frequently.mpr
    apply mem_closure_iff_frequently.mp
    exact map_mem_closure (f := Prod.fst) continuous_fst (hx.2 1 m) (by rintro _ ⟨y,rfl⟩; exact ⟨y,rfl⟩)
  have ht (m : X J) (g : dGal L V) :
      Tendsto (fun y : X J → L => e (g.val (y (a' g.val⁻¹ m))))
        (Filter.pi f) (𝓝 (x m).val) := by
    obtain ⟨s,hs,he⟩ := g.property
    let γ : V.decompositionSubgroup F := ⟨s,hs⟩
    obtain ⟨τ,hτ,eτ⟩ := compDec hv γ
    let n := a' g.val⁻¹ m
    have hm : a s n = m := by
      unfold n
      rw [←ha',show s.restrictNormal L = g.val from he,←mul_apply_eq_comp,←map_mul,
        mul_inv_cancel,map_one]
      rfl
    have hτx : τ (x n).val = (x (a s n)).val := by
      let S := {z : E V × E V | τ z.1 = z.2}
      have hS : IsClosed S := isClosed_eq (hτ.comp continuous_fst) continuous_snd
      refine closure_minimal ?_ hS (hx.2 γ n)
      rintro _ ⟨b,rfl⟩
      exact eτ b.val
    rw [hm] at hτx
    have te : Tendsto (fun y : X J → L => e (y n)) (Filter.pi f) (𝓝 (x n).val) :=
      tendsto_comap.comp (Filter.tendsto_eval_pi f n)
    have tt := (hτ.tendsto _).comp te
    rw [hτx] at tt
    refine tt.congr' (Eventually.of_forall fun y => ?_)
    change τ (coeV V (y n).val) = coeV V (g.val (y n)).val
    rw [eτ,←show s.restrictNormal L = g.val from he,AlgEquiv.restrictNormal_apply]
  let z (y : X J → L) (m : X J) := ∑ g : dGal L V, e (g.val (c * y (a' g.val⁻¹ m)))
  have tz : Tendsto z (Filter.pi f) (𝓝 fun m => (x m).val) := by
    apply tendsto_pi_nhds.mpr
    intro m
    have hs : ∑ g : dGal L V, e (g.val c) * (x m).val = (x m).val := by
      rw [←Finset.sum_mul,←map_sum,hc,map_one,one_mul]
    rw [←hs]
    apply tendsto_finsetSum
    intro g _
    simp only [map_mul]
    exact (ht m g).const_mul _
  exact isClosed_closure.mem_of_tendsto tz (Eventually.of_forall fun y =>
    localAverage p hv a' ha' c y)

lemma fixedApprox (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (IsLocalRing.ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    (ha : ∀ g : G F, (∀ y:L, g y.val = y.val) → a g = 1) (hx : points V L a x) (m : X J) :
    (x m).val ∈ closure {z : E V | ∃ y:L, (∀ g:G F, a g = 1 → g y.val = y.val) ∧
        z = coeV V y.val} := by
  refine map_mem_closure (f := fun z : X J → E V => z m) (continuous_apply m) (simultaneous p hv ha hx) ?_
  rintro z ⟨y,hy,ey⟩
  exact ⟨y m,fun g hg => (hy g m).trans (by rw [hg];rfl),ey m⟩


lemma points_to_diagonal {I : Type} [DecidableEq I]
    {σ : G F →* Equiv.Perm I} {w : I → X J}
    (p : ℕ) [Fact p.Prime] [CharP F p] [Finite (IsLocalRing.ResidueField v.val)]
    (hv : V.comap (algebraMap F (B F)) = v.val) (hs : ∀ g i, a g (w i) = w (σ g i))
    (ha : ∀ g : G F, (∀ y:L, g y.val = y.val) → a g = 1) (hx : points V L a x) :
    Matrix.diagonal (fun i => (x (w i)).val) ∈ loc V σ := by
  let f : (X J → E V) → M I (E V) := fun z => Matrix.diagonal (fun i => z (w i))
  have hf : Continuous f := (continuous_pi fun i => continuous_apply (w i)).matrix_diagonal
  refine map_mem_closure (f:=f) hf (simultaneous p hv ha hx) ?_
  rintro z ⟨y,hy,ey⟩
  refine ⟨Matrix.diagonal (fun i => (y (w i)).val),⟨?_,?_⟩,?_⟩
  · intro i j
    rw [Matrix.diagonal_apply]
    split
    · exact (Algebra.IsSeparable.isSeparable F (y (w i))).map L.val L.val.injective
    · exact mem_separableClosure_iff.mp (zero_mem _)
  · intro g i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,hy,hs]
    · simp only [Matrix.diagonal_apply,(σ g).injective.ne h,h,↓reduceIte,map_zero]
  intro i j
  simp only [f,Matrix.diagonal_apply,ey,apply_ite (coeV V),map_zero]
end Approximation

section Diagonal
variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
  {v : Place F} {V : ValuationSubring (B F)}
  {L : IntermediateField F (B F)} {a : G F →* (X J ≃ₗ[ℤ] X J)}
  {σ : G F →* Equiv.Perm I} {w : I → X J} {x : X J → (E V)ˣ}

lemma fixed_in_L (p : ℕ) [Fact p.Prime] [CharP F p] {b : B F} (hb : IsSeparable F b)
    (h : ∀ g:L.fixingSubgroup, g.val b = b) : b ∈ L := by
  have : CharP L p := charP_of_injective_ringHom (algebraMap F L).injective p
  obtain ⟨n,hn⟩ := TwistJ.UR.fixed_to_pow p b h
  have hp : ∃ k : ℕ, b ^ p ^ k ∈ (algebraMap L (B F)).range := ⟨n,⟨_,hn⟩,rfl⟩
  have hdeg := (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr hp
  have hsep := IsSeparable.tower_top L hb
  rw [hsep.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at hdeg
  obtain ⟨c,rfl⟩ := hdeg
  exact c.property

lemma field_for_desc (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F))) :
    ∃ N : IntermediateField F (B F), FiniteDimensional F N ∧ IsGalois F N ∧
      ∀ y, desc σ y → ∀ i, y i i ∈ N := by
  obtain ⟨R,hR,hr,hker⟩ := RadA.finitePart p ho
  have : Algebra.IsSeparable F R := (le_separableClosure_iff F _ _).mp
    (fun x h => mem_separableClosure_iff.mpr (hr ⟨x,h⟩))
  let N := IntermediateField.normalClosure F (↥R) (B F)
  have le : R ≤ N := IntermediateField.le_normalClosure R
  have gal : IsGalois F N := ⟨⟩
  refine ⟨N,inferInstance,gal,fun y hy i => le (fixed_in_L p (hy.1 i i) ?_)⟩
  intro g
  have e : σ g.val = 1 := hker g.property
  exact (hy.2 g.val i i).symm.trans (by rw [e];rfl)
lemma sum_fixed_in_L (p : ℕ) [Fact p.Prime] [CharP F p]
    {N : IntermediateField F (B F)} [IsGalois F N]
    (T : Subgroup (N ≃ₐ[F] N)) [Fintype T]
    (ht : ∀ g:L.fixingSubgroup, g.val.restrictNormal N ∈ T) (d:N) :
    (∑ g:T, g.val d : N).val ∈ L := by
  let z := ∑ g:T, g.val d
  have hs : IsSeparable F z.val := IsSeparable.map N.val N.val.injective
    (Algebra.IsSeparable.isSeparable F z)
  apply fixed_in_L p hs
  intro g
  let t : T := ⟨g.val.restrictNormal N,ht g⟩
  have he : t.val z = z := by
    unfold z
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)
  exact (AlgEquiv.restrictNormal_apply N g.val z).symm.trans (congrArg Subtype.val he)

lemma diagApprox (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F)))
    (hs : ∀ g i, a g (w i)=w (σ g i))
    (ha : ∀ g:G F, (∀ y:L,g y.val=y.val)→a g=1)
    (h : Matrix.diagonal (fun i => (x (w i)).val) ∈ loc V σ) (i:I) :
    (x (w i)).val ∈ closure (Set.range fun y:L => coeV V y.val) := by
  classical
  obtain ⟨N,hN,gN,hfield⟩ := field_for_desc p ho
  let T := L.fixingSubgroup.map (AlgEquiv.restrictNormalHom N)
  have : Fintype T := Fintype.ofFinite _
  have ht (g:L.fixingSubgroup) : g.val.restrictNormal N ∈ T :=
    ⟨g.val,g.property,rfl⟩
  have lifts (g:T) : ∃ r:G F, r ∈ L.fixingSubgroup ∧ r.restrictNormal N = g.val :=
    g.property
  choose r hr her using lifts
  obtain ⟨c,hc⟩ := traceWeight T
  let j := fun g:T => σ (r g) i
  let W := fun g:T => coeV V (g.val c).val
  let f := fun A:M I (E V) => ∑ g:T, W g * A (j g) (j g)
  have hf : Continuous f := by unfold f; fun_prop
  have hw (g:T) : w (j g) = w i := by
    have hga : a (r g) = 1 :=
      ha _ (fun y => (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hr g) _ y.property)
    exact (hs (r g) i).symm.trans (by rw [hga];rfl)
  have sw : ∑ g:T, W g = 1 := by
    let fN := (coeV V).comp N.val.toRingHom
    change ∑ g:T, fN (g.val c) = 1
    rw [←map_sum,hc,map_one]
  have eq : f (Matrix.diagonal (fun i => (x (w i)).val)) = (x (w i)).val := by
    simp only [f,Matrix.diagonal_apply_eq,hw,←Finset.sum_mul,sw,one_mul]
  rw [←eq]
  refine map_mem_closure hf h ?_
  rintro A ⟨b,hb,eb⟩
  let d : N := ⟨b i i,hfield _ hb i⟩
  refine ⟨⟨_,sum_fixed_in_L p T ht (c*d)⟩,?_⟩
  let fN := (coeV V).comp N.val.toRingHom
  change fN (∑ g:T, g.val (c*d)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have ed : (g.val d).val = b (j g) (j g) := by
    rw [←her,AlgEquiv.restrictNormal_apply]
    exact (hb.2 (r g) i i).symm
  rw [map_mul,map_mul,eb]
  exact congrArg (fun z => W g * coeV V z) ed
omit [DecidableEq I] in
lemma char_expand (hm : ∀ m m',x (m+m')=x m*x m') (e:I → ℤ) :
    (x (∑ i, e i • w i)).val = ∏ i, (x (w i)).val ^ e i := by
  let f : X J →+ Additive (E V)ˣ := AddMonoidHom.mk' (fun m => Additive.ofMul (x m))
    (fun m n => congrArg Additive.ofMul (hm m n))
  change Units.coeHom _ (Additive.toMul (f (∑ i, e i • w i))) = _
  rw [map_sum,toMul_sum,map_prod]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [map_zsmul,toMul_zsmul]
    exact Units.val_zpow_eq_zpow_val _ _)

lemma diagonal_to_points (p : ℕ) [Fact p.Prime] [CharP F p]
    [FiniteDimensional F L] [IsGalois F L] [Finite (IsLocalRing.ResidueField v.val)]
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (ho : IsOpen (σ.ker : Set (G F)))
    (hs : ∀ g i, a g (w i)=w (σ g i))
    (ha : ∀ g:G F, (∀ y:L,g y.val=y.val)→a g=1)
    (hw : ∀ m:X J, ∃ e:I → ℤ, ∀ j, m j=∑ i,e i*w i j)
    (x : X J → (E V)ˣ) (hm : ∀ m m',x (m+m')=x m*x m') :
    Matrix.diagonal (fun i => (x (w i)).val) ∈ loc V σ → points V L a x := by
  intro h
  refine ⟨hm,?_⟩
  intro γ m
  obtain ⟨τ,hτ,ht⟩ := compDec hv γ
  have heq (i:I) : τ (x (w i)).val = (x (a γ.val (w i))).val := by
    let A := {b:M I (E V) | τ (b i i) = b (σ γ.val i) (σ γ.val i)}
    have hc : IsClosed A := isClosed_eq (hτ.comp (by fun_prop)) (by fun_prop)
    have hh : Matrix.diagonal (fun i => (x (w i)).val) ∈ A := by
      refine closure_minimal ?_ hc h
      rintro b ⟨y,hy,ey⟩
      change τ (b i i) = b (σ γ.val i) (σ γ.val i)
      rw [ey,ey,ht,hy.2]
    rw [hs]
    simpa only [A,Set.mem_ofPred_eq,Matrix.diagonal_apply_eq] using hh
  obtain ⟨e,he⟩ := hw m
  have em : m = ∑ i, e i • w i := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    simpa only [zsmul_eq_mul,Int.cast_id] using he j
  have eq : τ (x m).val = (x (a γ.val m)).val := by
    rw [em,char_expand hm,map_prod,map_sum]
    simp only [map_zsmul]
    rw [char_expand hm]
    exact Finset.prod_congr rfl (fun i _ => by rw [map_zpow₀,heq])
  let K := ((coeV V).comp L.val.toRingHom).fieldRange.topologicalClosure
  have hb : (x m).val ∈ K := by
    rw [em,char_expand hm]
    exact K.prod_mem (fun i _ => K.zpow_mem (diagApprox p ho hs ha h i) _)
  rw [←eq]
  change (x m).val ∈ closure (Set.range fun y:L => coeV V y.val) at hb
  refine map_mem_closure (f := fun z => (z,τ z)) (continuous_id.prodMk hτ) hb ?_
  rintro _ ⟨y,rfl⟩
  exact ⟨y,Prod.ext rfl (ht _).symm⟩
end Diagonal

lemma diagonal_loc {F I J : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {v:Place F} {V:ValuationSubring (B F)} {L:IntermediateField F (B F)}
      {a:G F →* (X J ≃ₗ[ℤ] X J)} {σ : G F →* Equiv.Perm I} {w : I → X J}
      (p : ℕ) [Fact p.Prime] [CharP F p] [FiniteDimensional F L] [IsGalois F L]
      [Finite (IsLocalRing.ResidueField v.val)]
    :
      V.comap (algebraMap F (B F))=v.val → IsOpen (σ.ker : Set (G F)) →
      (∀ g i, a g (w i)=w (σ g i)) → (∀ g:G F,(∀ y:L,g y.val=y.val) → a g=1) →
      (∀ m : X J, ∃ q : I → ℤ, ∀ j, m j = ∑ i, q i * w i j) →
      ∀ x:X J→(E V)ˣ, (∀ m n,x (m+n)=x m*x n) →
      (Matrix.diagonal (fun i => (x (w i)).val) ∈ loc V σ ↔ points V L a x) := by
  intro hv ho hs ha hw x hm
  exact ⟨diagonal_to_points p hv ho hs ha hw x hm, points_to_diagonal p hv hs ha⟩
end
end TorD

open TorD
set_option maxHeartbeats 5000000 in
theorem Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent : (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R:Type => Matrix I I R
    let ev := fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w:I → X)
      (V:P → ValuationSubring B) (σ:Γ →* Equiv.Perm I)
      (L:IntermediateField F B) [FiniteDimensional F L] [IsGalois F L]
      (a:Γ →* (X ≃ₗ[ℤ] X)),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun b:M B => (∀ i j,IsSeparable F (b i j)) ∧
      ∀ g:Γ,∀ i j,b (σ g i) (σ g j)=g (b i j)
    let loc := fun v => closure {b:M (E v) | ∃ y,desc y ∧ ∀ i j,b i j=inc v (y i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    0 < n →
    (∀ {R:Type} [Field R] (g:(M R)ˣ),ringChar R=p → (eqs g ↔ ∃ t:(J → Rˣ),g.val=T w t)) →
    (∀ m:X,∃ e:I → ℤ,∀ j,m j=∑ i,e i * w i j) →
    IsOpen (σ.ker:Set Γ) →
    (∀ g i,a g (w i)=w (σ g i)) →
    (∀ g:Γ,(∀ y:L,g y.val=y.val) → a g=1) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y ∧ ∀ v i j,(x v).val.val i j=inc v (y i j)
    (∀ v g,g∈H v ↔ eqs g ∧ g.val∈loc v) →
    (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v ∧ g.val.inv i j∈O v) →
    let D := fun v:P => (V v).decompositionSubgroup F
    let Y := (v:P) → X → (E v)ˣ
    let integral := fun (v:P) (x:X → (E v)ˣ) =>
      ∀ m:X,Valued.v (R := E v) (x m).val=1
    let points := fun (v:P) (x:X → (E v)ˣ) =>
      (∀ m m':X,x (m + m')=x m * x m') ∧
      ∀ (γ:D v) (m:X),((x m).val,(x (a γ.val m)).val) ∈
        closure (Set.range fun y:L => (inc v y.val,inc v (γ.val y.val)))
    let rational := fun x:Y => ∃ b:X → Lˣ,
      (∀ m m':X,b (m + m')=b m * b m') ∧
      (∀ (g:Γ) (m:X),g (b m).val.val=(b (a g m)).val.val) ∧
      ∀ v m,(x v m).val=inc v (b m).val.val
    ∀ A':Subgroup Y,(∀ x:Y,x∈A' ↔
      (∀ v,points v (x v)) ∧ Set.Finite {v:P | ¬integral v (x v)}) →
    ∀ H':Subgroup A',(∀ x:A',x∈H' ↔ rational x.val) →
    ∃ (e:∀ v,H v →* (X → (E v)ˣ)) (Φ:A →* A'),
      (∀ v,Function.Injective (e v) ∧ Continuous (e v) ∧
        IsCompact (K v:Set (H v)) ∧ IsOpen (K v:Set (H v)) ∧
        (∀ x,points v x ↔ ∃ b,e v b=x) ∧
        (∀ x:H v,x∈K v ↔ integral v (e v x)) ∧
        (∀ (x:H v) (γ:D v) m,Valued.v (R := E v) (e v x (a γ.val m)).val =
          Valued.v (R := E v) (e v x m).val) ∧
        (∀ x:H v,∀ i j,x.val.val i j=if i=j then (e v x (w i)).val else 0)) ∧
      Function.Bijective Φ ∧ (∀ x:A,∀ v,(Φ x).val v=e v (x v)) ∧
      (∀ x:A,rat x ↔ Φ x∈H') ∧
      ∀ v, (∀ γ∈(V v).inertiaSubgroup F,a γ.val=1) →
        let base := closure (Set.range fun x:F => inc v (algebraMap F B x))
        ∀ t:E v,t∈base → t≠0 →
        (∀ x∈base,Valued.v (R := E v) x < 1 ↔
          ∃ y∈base,Valued.v (R := E v) y ≤ 1 ∧ x=t*y) →
        ∀ x:H v,∃! μ:X →+ ℤ,
          (∀ (γ:D v) (m:X),μ (a γ.val m)=μ m) ∧
          ∃ b:H v, (∀ m:X,(e v b m).val=t ^ μ m) ∧ ∃ u∈K v,x=b*u) := by
  classical
  intro p n r hp F _ _ _ I J X M ev T Z coord B Γ P S w V σ L _ _ a E O inc
    desc loc eqs hn hT hw ho hs ha hv H K A rat hH hK D Y integral points rational A' hA H' hH'
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hH₀ (v : P) : ∀ g, g ∈ H v ↔ ICv.good S g ∧ g.val ∈ TorD.loc (V v) σ := hH v
  have make (v : P) : ∃ e : H v →* (X → (E v)ˣ),
      Function.Injective e ∧ Continuous e ∧
      (∀ x, points v x ↔ ∃ b, e b=x) ∧ (∀ x:H v, x∈K v ↔ integral v (e x)) ∧
      (∀ x:H v, ∀ i j, x.val.val i j=if i=j then (e x (w i)).val else 0) := by
    have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
    have : CharP (E v) p := CharP.of_ringHom_of_ne_zero (emb (V v)) p (Fact.out : p.Prime).ne_zero
    exact matrixChart (a:=a) (L:=L) w hw (fun g => hT g (ringChar.eq (E v) p))
      (hH₀ v) (hK v) (diagonal_loc p (v:=v) (hv v) ho hs ha hw)
  choose e hei hec her hek hed using make
  obtain ⟨Φ,hb,he,hr⟩ := adelic (V:=V) (L:=L) (K:=K) (a:=a) hw hs ha hA hH' e hei her hek hed
  refine ⟨e,Φ,?_,hb,he,hr,?_⟩
  · intro v
    obtain ⟨hc,hop⟩ := matrixKO (ZMod p) (v:=v) (hv v) (hH₀ v) (hK v)
    refine ⟨hei v,hec v,hc,hop,her v,hek v,?_,hed v⟩
    intro x γ m
    have pt : TorD.points (V v) L a (e v x) := (her v _).mpr ⟨x,rfl⟩
    exact val_fixed pt γ m
  intro v hi
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  exact polarAux p (v:=v) (a:=a) (L:=L) (e v) (her v) (hek v) (hv v) hi
    (fun _ hx m => fixedApprox p (v:=v) (hv v) ha hx m)
