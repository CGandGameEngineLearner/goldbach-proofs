import Lib.Shimura.AbelianScheme.TotalSpaceIntegral

/-!
# The integral reference line of an abelian scheme over a Dedekind domain

Let `B` be an abelian scheme over a Dedekind domain `R` with fraction field `K`, and `N` a line
bundle on its generic fibre. This file produces a line bundle on `B`, rigidified along the zero
section, whose pull-back to every base change of `B` that factors through `Spec K` (for example a
complex fibre) is the pull-back of `N`. This is the form in which the integral reference line of a
model is consumed: its class on the complex fibre is that of the line given on the generic fibre.

## Main results

* `New.exists_integralLine_of_genericLine`: the rigidified integral line with prescribed generic
  fibre, and its pull-back to a base change through `Spec K`.
* `New.exists_integralLine_of_genericLine_translate`: if a class on the base change is a translate
  of the class of `N` there, it is the same translate of the class of the integral line.
* `New.exists_integralLine_complexFibre`: the same over the ring of integers of a number field, on
  the complex fibre of a complex embedding.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

namespace New

variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (B : Over (Spec (CommRingCat.of R))) [IsAbelianScheme B]
  {X' : Scheme.{0}} (π : X' ⟶ B.left) (p : X' ⟶ Spec (CommRingCat.of K))

/-- **The integral reference line.** Let `N` be a line bundle on the generic fibre `X'` of an
abelian scheme `B` over a Dedekind domain. There is a line bundle `L` on `B` with a frame along the
zero section such that, for every base change of `B` along a morphism `b` that factors through
`Spec K`, the projection of the base change to `B` factors through `X'` by a morphism `j`, and the
pull-back of `L` to the base change has the class of the pull-back of `N` along `j`. -/
theorem exists_integralLine_of_genericLine
    (h : IsPullback π p B.hom (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {J₀ : Type} (N : LineBundle X' J₀) :
    ∃ (J : Type) (L : LineBundle B.left J) (r : J → PointFn (Spec (CommRingCat.of R))),
      (L.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ B).left).IsFrame r ∧
      (L.pull π).picClass = N.picClass ∧
      ∀ {S' : Scheme.{0}} (b : S' ⟶ Spec (CommRingCat.of R)) (b' : S' ⟶ Spec (CommRingCat.of K)),
        b = b' ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) →
        ∃ j : ((Over.pullback b).obj B).left ⟶ X',
          j ≫ π = ((Over.mapPullbackAdj b).counit.app B).left ∧
          (L.pull ((Over.mapPullbackAdj b).counit.app B).left).picClass = (N.pull j).picClass := by
  obtain ⟨c, hc, hc₀⟩ := exists_pic_pull_eq_atPoint_zero_of_isPullback_dedekind B π p h N.picClass
  obtain ⟨J, L, rfl⟩ := c.exists_picClass_eq
  obtain ⟨r, hr⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero
    (L := L.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ B).left) hc₀
  refine ⟨J, L, r, hr, hc, fun {S'} b b' hb ↦ ?_⟩
  subst hb
  set b := b' ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) with hb_def
  have hw : ((Over.mapPullbackAdj b).counit.app B).left ≫ B.hom =
      (((Over.pullback b).obj B).hom ≫ b') ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Category.assoc]
    exact Over.w ((Over.mapPullbackAdj b).counit.app B)
  let j : ((Over.pullback b).obj B).left ⟶ X' :=
    h.lift ((Over.mapPullbackAdj b).counit.app B).left (((Over.pullback b).obj B).hom ≫ b') hw
  have hj : j ≫ π = ((Over.mapPullbackAdj b).counit.app B).left := h.lift_fst _ _ hw
  refine ⟨j, hj, ?_⟩
  change Pic.pull ((Over.mapPullbackAdj b).counit.app B).left L.picClass = Pic.pull j N.picClass
  rw [← hj, Pic.pull_comp]
  exact congrArg (Pic.pull j) hc

/-- **The integral reference line, up to translation.** In the situation of
`New.exists_integralLine_of_genericLine`: if on a base change through `Spec K` a class `c` is the
translate by a point `x` of the class of `N`, it is the translate by `x` of the class of the
integral line. -/
theorem exists_integralLine_of_genericLine_translate
    (h : IsPullback π p B.hom (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {J₀ : Type} (N : LineBundle X' J₀) :
    ∃ (J : Type) (L : LineBundle B.left J) (r : J → PointFn (Spec (CommRingCat.of R))),
      (L.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ B).left).IsFrame r ∧
      (L.pull π).picClass = N.picClass ∧
      ∀ {S' : Scheme.{0}} (b : S' ⟶ Spec (CommRingCat.of R)) (b' : S' ⟶ Spec (CommRingCat.of K)),
        b = b' ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) →
        ∃ j : ((Over.pullback b).obj B).left ⟶ X',
          j ≫ π = ((Over.mapPullbackAdj b).counit.app B).left ∧
          ∀ (c : Pic ((Over.pullback b).obj B).left)
            (f : ((Over.pullback b).obj B).left ⟶ ((Over.pullback b).obj B).left),
            c = Pic.pull f (N.pull j).picClass →
            c = ((L.pull ((Over.mapPullbackAdj b).counit.app B).left).pull f).picClass := by
  obtain ⟨J, L, r, hr, hπ, hb⟩ := exists_integralLine_of_genericLine B π p h N
  refine ⟨J, L, r, hr, hπ, fun {S'} b b' hbb' ↦ ?_⟩
  obtain ⟨j, hj, hL⟩ := hb b b' hbb'
  refine ⟨j, hj, fun c f hc ↦ ?_⟩
  change c = Pic.pull f (L.pull ((Over.mapPullbackAdj _).counit.app B).left).picClass
  rw [hL]
  exact hc

/-! ### Rings of integers and complex fibres -/

section NumberField

open NumberField

variable {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
  (A : Over (Spec (CommRingCat.of (𝓞 F)))) [IsAbelianScheme A]
  {Y' : Scheme.{0}} (ρ : Y' ⟶ A.left) (q : Y' ⟶ Spec (CommRingCat.of F))

/-- **The integral reference line on the complex fibre.** Let `A` be an abelian scheme over the
ring of integers of a number field `F`, `σ` a complex embedding and `N` a line bundle on the generic
fibre `Y'`. There is a line bundle `L` on `A`, with a frame along the zero section and generic
fibre `N`, such that every class on the complex fibre `A ×_σ ℂ` that is the pull-back along a
morphism `f` (for example a translation) of the class of `N` there is the pull-back along `f` of
the class of `L`. -/
theorem exists_integralLine_complexFibre
    (h : IsPullback ρ q A.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F))))
    {J₀ : Type} (N : LineBundle Y' J₀) :
    ∃ (J : Type) (L : LineBundle A.left J) (r : J → PointFn (Spec (CommRingCat.of (𝓞 F)))),
      (L.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ A).left).IsFrame r ∧
      (L.pull ρ).picClass = N.picClass ∧
      ∃ j : ((Over.pullback (specMap (σ.comp (algebraMap (𝓞 F) F)))).obj A).left ⟶ Y',
        j ≫ ρ = ((Over.mapPullbackAdj (specMap (σ.comp (algebraMap (𝓞 F) F)))).counit.app A).left ∧
        ∀ (c : Pic ((Over.pullback (specMap (σ.comp (algebraMap (𝓞 F) F)))).obj A).left)
          (f : ((Over.pullback (specMap (σ.comp (algebraMap (𝓞 F) F)))).obj A).left ⟶
            ((Over.pullback (specMap (σ.comp (algebraMap (𝓞 F) F)))).obj A).left),
          c = Pic.pull f (N.pull j).picClass →
          c = ((L.pull ((Over.mapPullbackAdj
            (specMap (σ.comp (algebraMap (𝓞 F) F)))).counit.app A).left).pull f).picClass := by
  obtain ⟨J, L, r, hr, hρ, hb⟩ := exists_integralLine_of_genericLine_translate A ρ q h N
  have h_fac : specMap (σ.comp (algebraMap (𝓞 F) F)) =
      specMap σ ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F)) :=
    Spec.map_comp (CommRingCat.ofHom (algebraMap (𝓞 F) F)) (CommRingCat.ofHom σ)
  exact ⟨J, L, r, hr, hρ, hb (specMap (σ.comp (algebraMap (𝓞 F) F))) (specMap σ) h_fac⟩

end NumberField

end New
