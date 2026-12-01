import Lib.CM.Colmez.BaseChangeLieLattice
import Lib.CM.Colmez.FaltingsHeight
import Lib.CM.Colmez.HolomorphicFibreLift

/-!
# Period data of the base change of a group scheme to a larger number field

Let `K ⊆ K'` be number fields, `A` a commutative group scheme over `Spec 𝓞 K` and `A'` its base
change to `Spec 𝓞 K'`. For an embedding `σ'` of `K'` and its restriction `σ` to `K`, the points
of `A'` over the complex base of `σ'` are the points of `A` over the complex base of `σ`. So a
period datum of `(A, z)` at `σ` is a period datum of `(A', z')` at `σ'`, for the pulled-back
chart `z'` (`IsPeriodDatum.baseChange`): the uniformising family, its lattice, its fundamental
domain, the period matrix and the scalar are the same.

Holomorphy of the family of points of `A'` follows from holomorphy of its image in `A` because
the complex fibre of `A'` at `σ'` is the complex fibre of `A` at `σ`
(`New.HasGermAt.of_complexFibre` on the composite of the two cartesian squares).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat NumberField MeasureTheory

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

omit [NumberField K] [NumberField K'] in
lemma complexBase_comp_intBase (σ' : K' →+* ℂ) :
    complexBase σ' ≫ intBase K K' = complexBase (σ'.comp (algebraMap K K')) := by
  rw [complexBase, intBase, complexBase, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  change σ' (algebraMap (𝓞 K') K' (algebraMap (𝓞 K) (𝓞 K') x)) =
    σ' (algebraMap K K' (algebraMap (𝓞 K) K x))
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']
  {p : (Over.map (intBase K K')).obj A' ⟶ A}

omit [NumberField K] [NumberField K'] [AddObj A] [AddObj A'] in
/-- **Holomorphy on the base change.** A family of points of `A'` over the complex base of `σ'`
is holomorphic at `w₀` as soon as its image in `A` is. -/
lemma holomorphicAt_of_comp_left (hpb : IsPullback p.left A'.hom A.hom (intBase K K'))
    (σ' : K' →+* ℂ) {W : Type} [FinComplexSpace W]
    (φ : W → (Over.mk (complexBase σ') ⟶ A')) (w₀ : W)
    (hφ : HolomorphicAt (fun v ↦ (φ v).left ≫ p.left) w₀) :
    HolomorphicAt (fun v ↦ (φ v).left) w₀ := by
  -- the complex fibre `Y` of `A'` at `σ'` is the complex fibre of `A`
  have h1 : IsPullback (pullback.fst A'.hom (complexBase σ'))
      (pullback.snd A'.hom (complexBase σ')) A'.hom (complexBase σ') :=
    IsPullback.of_hasPullback _ _
  have h2 := h1.paste_horiz hpb
  let ψ : W → (Spec (of ℂ) ⟶ pullback A'.hom (complexBase σ')) := fun v ↦
    pullback.lift (φ v).left (𝟙 _) ((Over.w (φ v)).trans (Category.id_comp _).symm)
  have hψ₁ (v : W) : ψ v ≫ pullback.fst A'.hom (complexBase σ') = (φ v).left :=
    pullback.lift_fst _ _ _
  have hψ₂ (v : W) : ψ v ≫ pullback.snd A'.hom (complexBase σ') = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have hψ : HolomorphicAt ψ w₀ := by
    refine HasGermAt.of_complexFibre h2 hψ₂ ?_
    have h_eq : (fun v ↦ ψ v ≫ pullback.fst A'.hom (complexBase σ') ≫ p.left) =
        fun v ↦ (φ v).left ≫ p.left := by
      funext v
      rw [← Category.assoc, hψ₁]
    rw [h_eq]
    exact hφ
  have h_eq : (fun v ↦ (φ v).left) = fun v ↦ ψ v ≫ pullback.fst A'.hom (complexBase σ') :=
    funext fun v ↦ (hψ₁ v).symm
  rw [h_eq]
  exact hψ.comp_hom _

variable {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}

omit [NumberField K] [NumberField K'] in
/-- **A period datum of `A` is a period datum of its base change**, at an embedding of the
larger field and its restriction, in the pulled-back chart. -/
theorem IsPeriodDatum.baseChange (h : IsGroupBaseChange (intBase K K') p) {σ' : K' →+* ℂ}
    {P : Matrix ι ι ℂ} {κ : ℝ}
    (hP : IsPeriodDatum A z (σ'.comp (algebraMap K K')) P κ) :
    IsPeriodDatum A' (pullChart p z) σ' P κ := by
  obtain ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩ := hP
  have hb := complexBase_comp_intBase (K := K) σ'
  -- the family of points of `A'` with image `e`
  let E := h.pushAddEquiv hb
  let e' : (ι → ℂ) →+ (Over.mk (complexBase σ') ⟶ A') := E.symm.toAddMonoidHom.comp e
  have he' (v : ι → ℂ) : pushPoint p hb (e' v) = e v := h.pushPoint_pushAddEquiv_symm hb (e v)
  have he'_left (v : ι → ℂ) : (e' v).left ≫ p.left = (e v).left :=
    congrArg CommaMorphism.left (he' v)
  refine ⟨e', Λ, D, fun w ↦ ?_, ?_, fun w ↦ ?_, h_fund, h_κ, fun w i ↦ ?_, h_disc, ?_⟩
  · rw [← h_ker w]
    exact E.symm.map_eq_zero_iff
  · exact E.symm.surjective.comp h_surj
  · refine holomorphicAt_of_comp_left h.isPullback σ' (fun v ↦ e' v) w ?_
    have h_eq : (fun v ↦ (e' v).left ≫ p.left) = fun v ↦ (e v).left := funext he'_left
    rw [h_eq]
    exact h_hol w
  · have h_eq : (fun v ↦ PointFn.ofSection (pullChart p z i) (of ℂ) (e' v).left) =
        fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left := by
      funext v
      rw [← he'_left v]
      exact ofSection_pull (z i) (of ℂ) (e' v).left
    rw [h_eq]
    exact h_der w i
  · intro W _ γ hγ
    obtain ⟨F, hF⟩ := h_univ (E.toAddMonoidHom.comp γ) (hγ.comp_hom p.left)
    refine ⟨F, fun v ↦ ?_⟩
    apply E.injective
    exact (E.apply_symm_apply (e (F v))).trans (hF v)

end New.Arakelov
