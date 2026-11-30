import Lib.CM.Colmez.DivisorialPoints
import Lib.CM.Colmez.FaltingsHeightExists
import Lib.CM.Colmez.FaltingsHeightChart
import Lib.CM.Colmez.HolomorphicFibreLift

/-!
# The Faltings height does not depend on the integral model

Let `A` and `B` be abelian schemes over `Spec 𝓞 K` with a common generic fibre: a group scheme
`X` over `Spec K` with `New.IsGroupBaseChange (genericBase K) p`, `p : X ⟶ A`, and the same for
`q : X ⟶ B`. Then

> `faltingsHeight A = faltingsHeight B` (`faltingsHeight_eq_of_genericFibre`).

So the Faltings height of an integral model is a function of the abelian variety over `K`: two
models over `𝓞 K` of one abelian variety over `K` have the same height. No extension of the
isomorphism of the generic fibres to the models (Néron property) is used.

The two ingredients:

* **the Lie lattices agree** (`map_genTangentEquiv_lieLattice_of_smooth`,
  `DivisorialPoints.lean`): the tangent map `f` of the correspondence through `X`, in charts `z`
  of `A` and `z'` of `B`, sends the Lie lattice of `A` onto the Lie lattice of `B`;
* **the period data correspond** (`IsPeriodDatum.of_genericFibre`): the complex points of `A`
  and of `B` over an embedding `σ` are the complex points of `X`, a family of points is
  holomorphic in `A` if and only if the corresponding family is holomorphic in `B`
  (`holomorphicAt_genPush`: both are holomorphic in the complex fibre of `X`), and the
  derivatives of the two charts along corresponding families differ by `σ(f)`
  (`fderiv_chart_genPush_eq_mulVec`). So a period datum `(P', κ)` of `(B, z')` gives the period
  datum `(P' σ(f), κ)` of `(A, z)`, with the same uniformising space, lattice and fundamental
  domain.

The degree of the Lie lattice of `A` for the periods `P' σ(f)` is the degree of its image under
`f` for the periods `P'` (`deg_ofPeriods_mul_map`), which is the degree of the Lie lattice of
`B`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField
  MeasureTheory Matrix

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsGroupBaseChange (R := O) (genericBase K) q)

/-! ### Holomorphic families of complex points -/

include hp in
/-- **Holomorphy on the generic fibre.** A family of points of `X` over the complex point `σ` of
`Spec K` is holomorphic at `w₀` as soon as its image in `A` is: the complex fibre of `X` at `σ`
is the complex fibre of `A`. -/
lemma holomorphicAt_of_comp_generic (σ : K →+* ℂ) {W : Type} [FinComplexSpace W]
    (φ : W → (Over.mk (Spec.map (ofHom σ)) ⟶ X)) (w₀ : W)
    (hφ : HolomorphicAt (fun v ↦ (φ v).left ≫ p.left) w₀) :
    HolomorphicAt (fun v ↦ (φ v).left) w₀ := by
  have h1 : IsPullback (pullback.fst X.hom (Spec.map (ofHom σ)))
      (pullback.snd X.hom (Spec.map (ofHom σ))) X.hom (Spec.map (ofHom σ)) :=
    IsPullback.of_hasPullback _ _
  have h2 := h1.paste_horiz hp.isPullback
  let ψ : W → (Spec (of ℂ) ⟶ pullback X.hom (Spec.map (ofHom σ))) := fun v ↦
    pullback.lift (φ v).left (𝟙 _) ((Over.w (φ v)).trans (Category.id_comp _).symm)
  have hψ₁ (v : W) : ψ v ≫ pullback.fst X.hom (Spec.map (ofHom σ)) = (φ v).left :=
    pullback.lift_fst _ _ _
  have hψ₂ (v : W) : ψ v ≫ pullback.snd X.hom (Spec.map (ofHom σ)) = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have hψ : HolomorphicAt ψ w₀ := by
    refine HasGermAt.of_complexFibre h2 hψ₂ ?_
    have h_eq : (fun v ↦ ψ v ≫ pullback.fst X.hom (Spec.map (ofHom σ)) ≫ p.left) =
        fun v ↦ (φ v).left ≫ p.left := by
      funext v
      rw [← Category.assoc, hψ₁]
    rw [h_eq]
    exact hφ
  have h_eq : (fun v ↦ (φ v).left) = fun v ↦ ψ v ≫ pullback.fst X.hom (Spec.map (ofHom σ)) :=
    funext fun v ↦ (hψ₁ v).symm
  rw [h_eq]
  exact hψ.comp_hom _

/-- The correspondence on the points over the complex base of an embedding `σ`. -/
abbrev complexPush (σ : K →+* ℂ) :
    (Over.mk (complexBase σ) ⟶ A) ≃+ (Over.mk (complexBase σ) ⟶ B) :=
  genPush hp hq (specMap_comp_genericBase σ)

/-- The point of `X` under a complex point of `A`. -/
abbrev complexLift (σ : K →+* ℂ) (y : Over.mk (complexBase σ) ⟶ A) :
    Over.mk (Spec.map (ofHom σ)) ⟶ X :=
  (hp.pushAddEquiv (specMap_comp_genericBase σ)).symm y

lemma complexLift_left_comp (σ : K →+* ℂ) (y : Over.mk (complexBase σ) ⟶ A) :
    (complexLift hp σ y).left ≫ p.left = y.left :=
  congrArg CommaMorphism.left (hp.pushPoint_pushAddEquiv_symm (specMap_comp_genericBase σ) y)

lemma complexPush_left (σ : K →+* ℂ) (y : Over.mk (complexBase σ) ⟶ A) :
    (complexPush hp hq σ y).left = (complexLift hp σ y).left ≫ q.left := rfl

/-- **Corresponding families are holomorphic together.** If a family of complex points of `A`
is holomorphic at `w₀`, so is the corresponding family of complex points of `B`. -/
lemma holomorphicAt_genPush (σ : K →+* ℂ) {W : Type} [FinComplexSpace W]
    (φ : W → (Over.mk (complexBase σ) ⟶ A)) (w₀ : W)
    (hφ : HolomorphicAt (fun v ↦ (φ v).left) w₀) :
    HolomorphicAt (fun v ↦ (complexPush hp hq σ (φ v)).left) w₀ := by
  have h1 : HolomorphicAt (fun v ↦ (complexLift hp σ (φ v)).left) w₀ := by
    refine holomorphicAt_of_comp_generic hp σ (fun v ↦ complexLift hp σ (φ v)) w₀ ?_
    have h_eq : (fun v ↦ (complexLift hp σ (φ v)).left ≫ p.left) = fun v ↦ (φ v).left :=
      funext fun v ↦ complexLift_left_comp hp σ (φ v)
    rw [h_eq]
    exact hφ
  exact h1.comp_hom q.left

/-! ### The chain rule -/

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
  {P : Type} [FinComplexSpace P]

/-- **The chain rule through the common generic fibre.** For a family `e` of complex points of
`A`, additive and holomorphic at `0`, the derivatives at `0` of the coordinates `z'` of `B`
along the corresponding family of points of `B` are the image under `σ` of the matrix of the
tangent map of the correspondence, applied to the derivatives of the coordinates `z` of `A`
along `e`. -/
theorem fderiv_chart_genPush_eq_mulVec [DecidableEq ι]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (σ : K →+* ℂ) (e : P →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : P) :
    (fun j ↦ fderiv ℂ
        (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (complexPush hp hq σ (e v)).left) 0 w) =
      ((LinearMap.toMatrix' (genTangentMapₗ hp hq z' hz hz' (genDualBase_eq K))).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  let e' : P →+ (Over.mk (complexBase σ) ⟶ B) := (complexPush hp hq σ).toAddMonoidHom.comp e
  have he' : HolomorphicAt (fun v ↦ (e' v).left) 0 := holomorphicAt_genPush hp hq σ (fun v ↦ e v) 0 he
  -- the family of points of `X` and its jet
  have hx : HolomorphicAt (fun v ↦ (complexLift hp σ (e v)).left) 0 := by
    refine holomorphicAt_of_comp_generic hp σ (fun v ↦ complexLift hp σ (e v)) 0 ?_
    have h_eq : (fun v ↦ (complexLift hp σ (e v)).left ≫ p.left) = fun v ↦ (e v).left :=
      funext fun v ↦ complexLift_left_comp hp σ (e v)
    rw [h_eq]
    exact he
  obtain ⟨τ, hτ⟩ := hx.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  obtain ⟨t, ht, y, h_jet, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e he w
  obtain ⟨t', ht', y', h_jet', -, h_coords'⟩ := exists_tangent_of_jet (O := O) σ e' he' w
  obtain rfl : t = t' := ht.symm.trans ht'
  -- the jets of `e` and of `e'` are the images of the jet in `X`
  have hyA : y.left = τ ≫ p.left := by
    refine h_jet.unique ?_
    have h_eq : (fun v ↦ (e v).left) = fun v ↦ (complexLift hp σ (e v)).left ≫ p.left :=
      funext fun v ↦ (complexLift_left_comp hp σ (e v)).symm
    rw [h_eq]
    exact hτ.comp_hom p.left
  have hyB : y'.left = τ ≫ q.left := h_jet'.unique (hτ.comp_hom q.left)
  have hτbase : τ ≫ X.hom = Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) := by
    have h1 := hτ.comp_base_eq (s := X.hom) (b := Spec.map (ofHom σ))
      fun v ↦ Over.w (complexLift hp σ (e v))
    rw [h1, Spec.map_comp]
  let yX : Over.mk (Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ))) ⟶ X := Over.homMk τ hτbase
  have h1 : pushPoint p ht yX = y := Over.OverMorphism.ext hyA.symm
  have h2 : pushPoint q ht yX = y' := Over.OverMorphism.ext hyB.symm
  have h_eq : y' = genPush hp hq ht y := by
    rw [← h1, genPush_pushPoint, h2]
  funext j
  have h3 := h_coords' z' hz' j
  rw [h_eq, snd_tangentCoords_genPush hp hq hz ht hy j,
    genTangentMap_eq_mulVec hp hq hz hz' ht] at h3
  rw [show (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) =
    fun i ↦ (tangentCoords z y i).snd from funext fun i ↦ (h_coords z hz i).symm]
  exact h3.symm

/-! ### Period data and the height -/

variable {z₁ : ι → Γ(B.left, V')} {m₁ : O → Matrix ι ι (of K)} [DecidableEq ι]

/-- **A period datum of `B` gives a period datum of `A`**, when `A` and `B` have the same
generic fibre: with the same uniformising space, lattice, fundamental domain and scalar, and the
period matrix multiplied by the image under `σ` of the matrix of the tangent map of the
correspondence. -/
theorem IsPeriodDatum.of_genericFibre (hz : IsLieChart A (genericBase K) V z m)
    (hz₁ : IsLieChart B (genericBase K) V' z₁ m₁) {σ : K →+* ℂ} {P' : Matrix ι ι ℂ} {κ : ℝ}
    (h : IsPeriodDatum B z₁ σ P' κ) :
    IsPeriodDatum A z σ
      (P' * (LinearMap.toMatrix' (genTangentEquiv hp hq hz hz₁ (genDualBase_eq K) :
        (ι → K) →ₗ[K] (ι → K))).map σ) κ := by
  obtain ⟨e', Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩ := h
  -- the matrix of the tangent map and of its inverse
  let G : Matrix ι ι K := LinearMap.toMatrix'
    (genTangentEquiv hp hq hz hz₁ (genDualBase_eq K) : (ι → K) →ₗ[K] (ι → K))
  let H : Matrix ι ι K := LinearMap.toMatrix'
    ((genTangentEquiv hp hq hz hz₁ (genDualBase_eq K)).symm : (ι → K) →ₗ[K] (ι → K))
  have hHG : H * G = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x : 1
    simp
  have hHGσ : H.map σ * G.map σ = 1 := by
    rw [← Matrix.map_mul, hHG, Matrix.map_one _ (map_zero σ) (map_one σ)]
  -- the family of points of `A`
  let E : (Over.mk (complexBase σ) ⟶ B) ≃+ (Over.mk (complexBase σ) ⟶ A) := complexPush hq hp σ
  let e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) := E.toAddMonoidHom.comp e'
  have hEe (v : ι → ℂ) : complexPush hp hq σ (e v) = e' v :=
    genPush_genPush hq hp (specMap_comp_genericBase σ) (e' v)
  have he_hol (w : ι → ℂ) : HolomorphicAt (fun v ↦ (e v).left) w :=
    holomorphicAt_genPush hq hp σ (fun v ↦ e' v) w (h_hol w)
  refine ⟨e, Λ, D, fun w ↦ ?_, ?_, he_hol, h_fund, h_κ, fun w i ↦ ?_, h_disc, ?_⟩
  · rw [← h_ker w]
    exact E.map_eq_zero_iff
  · exact E.surjective.comp h_surj
  · -- the chain rule and the derivative clause of `B`
    have h_chain := fderiv_chart_genPush_eq_mulVec hp hq hz hz₁ σ e (he_hol 0)
      ((P' * G.map σ).mulVec w)
    have h_left : (fun j ↦ fderiv ℂ
        (fun v ↦ PointFn.ofSection (z₁ j) (of ℂ) (complexPush hp hq σ (e v)).left) 0
          ((P' * G.map σ).mulVec w)) = (G.map σ).mulVec w := by
      funext j
      have h1 : (fun v ↦ PointFn.ofSection (z₁ j) (of ℂ) (complexPush hp hq σ (e v)).left) =
          fun v ↦ PointFn.ofSection (z₁ j) (of ℂ) (e' v).left := by
        funext v
        rw [hEe v]
      rw [h1, ← Matrix.mulVec_mulVec]
      exact h_der ((G.map σ).mulVec w) j
    rw [h_left] at h_chain
    have h_G : (LinearMap.toMatrix' (genTangentMapₗ hp hq z₁ hz hz₁ (genDualBase_eq K))) = G :=
      rfl
    rw [h_G] at h_chain
    have h3 := congrArg (H.map σ).mulVec h_chain
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHGσ, Matrix.one_mulVec,
      Matrix.one_mulVec] at h3
    exact (congrFun h3 i).symm
  · intro W _ γ hγ
    obtain ⟨F, hF⟩ := h_univ ((complexPush hp hq σ).toAddMonoidHom.comp γ)
      (holomorphicAt_genPush hp hq σ (fun v ↦ γ v) 0 hγ)
    refine ⟨F, fun v ↦ ?_⟩
    change E (e' (F v)) = γ v
    rw [hF v]
    exact genPush_genPush hp hq (specMap_comp_genericBase σ) (γ v)

include hp hq in
/-- **The Faltings height computed on `B` is the Faltings height computed on `A`**, for two
proper smooth commutative group schemes over `Spec 𝓞 K` with the same generic fibre. -/
theorem IsFaltingsHeight.of_genericFibre [UniversallyClosed A.hom] [UniversallyClosed B.hom]
    {n n' : ℕ} (hsmA : SmoothOfRelativeDimension n A.hom)
    (hsmB : SmoothOfRelativeDimension n' B.hom) (hz : IsLieChart A (genericBase K) V z m)
    (hz₁ : IsLieChart B (genericBase K) V' z₁ m₁) {x : ℝ} (h : IsFaltingsHeight B z₁ x) :
    IsFaltingsHeight A z x := by
  obtain ⟨P', hP', κ, hκ, h_per, rfl⟩ := h
  let f : (ι → K) ≃ₗ[K] (ι → K) := genTangentEquiv hp hq hz hz₁ (genDualBase_eq K)
  let G : Matrix ι ι K := LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K))
  let H : Matrix ι ι K := LinearMap.toMatrix' (f.symm : (ι → K) →ₗ[K] (ι → K))
  have hHG : H * G = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x : 1
    simp
  have hG_det (σ : K →+* ℂ) : (G.map σ).det ≠ 0 := fun h0 ↦ by
    have h1 : H.map σ * G.map σ = 1 := by
      rw [← Matrix.map_mul, hHG, Matrix.map_one _ (map_zero σ) (map_one σ)]
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hP (σ : K →+* ℂ) : (P' σ * G.map σ).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hP' σ) (hG_det σ)
  refine ⟨fun σ ↦ P' σ * G.map σ, hP, κ, hκ,
    fun σ ↦ IsPeriodDatum.of_genericFibre hp hq hz hz₁ (h_per σ), ?_⟩
  have h_mul := deg_ofPeriods_mul_map P' hP' κ hκ f hP (lieLattice_fg hsmA hz)
  have h_lat := map_genTangentEquiv_lieLattice_of_smooth hp hq hsmA hsmB hz hz₁
  simp only [faltingsHeightInChart]
  rw [h_mul, h_lat]

/-- **The Faltings height does not depend on the integral model.** Two abelian schemes over
`Spec 𝓞 K` with the same generic fibre (a group scheme `X` over `Spec K` of which both are
models: `New.IsGroupBaseChange (genericBase K)` for `p : X ⟶ A` and `q : X ⟶ B`) have the same
Faltings height. (`B` is projectively embedded, so that its height exists; nothing of the kind is
asked of `A`.) -/
theorem faltingsHeight_eq_of_genericFibre {A B : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    [IsAbelianScheme B] {X : Over (Spec (of K))} [AddObj X]
    {p : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase K) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase K) q)
    {κ : Type} [Finite κ] {N : LineBundle B.left κ} (hN : N.IsProjEmbedding B.hom)
    {d d' : ℕ} (hsmA : SmoothOfRelativeDimension d A.hom)
    (hsmB : SmoothOfRelativeDimension d' B.hom) : faltingsHeight A = faltingsHeight B := by
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := ℤ) hsmA (genericBase K)
  have hz : IsLieChart A (genericBase K) V z fun a ↦ (m a).map (𝟙 (of K)) := hm (by simp)
  obtain ⟨V', z', m', hm'⟩ := exists_isLieChart (O := ℤ) hsmB (genericBase K)
  have hz' : IsLieChart B (genericBase K) V' z' fun a ↦ (m' a).map (𝟙 (of K)) := hm' (by simp)
  obtain rfl : d = d' := by
    have h := (genTangentEquiv hp hq hz hz' (genDualBase_eq K)).finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  have hB : IsFaltingsHeight B z' (faltingsHeight B) :=
    isFaltingsHeight_faltingsHeight_of_isProjEmbedding hN hsmB hz'
  exact faltingsHeight_eq hsmA hz (IsFaltingsHeight.of_genericFibre hp hq hsmA hsmB hz hz' hB)

end New.Arakelov
