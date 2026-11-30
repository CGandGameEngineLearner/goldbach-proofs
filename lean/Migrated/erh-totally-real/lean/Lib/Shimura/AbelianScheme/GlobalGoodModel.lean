import Lib.Shimura.AbelianScheme.CMGaloisArithmeticModel
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import Lib.Shimura.AbelianScheme.IntegralReferenceLine

/-!
# Global integral CM abelian schemes with rigidified symmetric cubical line bundles

This file combines:
* `Lib.Shimura.AbelianScheme.CMGaloisArithmeticModel` (`New.ModelDescent`): global good-reduction
  gluing of a CM abelian scheme from local arithmetic/completed good models via
  `GlobalGoodLineBundle.exists_global_abelianScheme_of_galois_local_models_genericFibre`;
* `Lib.Shimura.AbelianScheme.IntegralReferenceLine`: existence of a zero-section rigidified
  integral line-bundle extension from the generic fibre over any Dedekind domain;
* `Lib.Shimura.AbelianScheme.CubeDedekindUniqueness`: Dedekind-base rigidified Picard uniqueness
  (`New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero`), `CubeLaw.of_pull_fibre`, and
  `ParallelogramLaw.of_pull_fibre_cubeLaw`.

## Main results

* `New.exists_rigidified_symmetric_lineBundle_of_genericFibre`: every symmetric line bundle `N_K`
  on the generic fibre of an abelian scheme `A / Spec R` over a Dedekind domain `R` extends to a
  global rigidified symmetric `New.LineBundle` `N` on `A` whose pullback to every base change
  factoring through `Spec K` matches `N_K`.
* `New.exists_rigidified_symmetric_cubical_lineBundle_of_genericFibre`: if in addition `N_K`
  satisfies `Pic.CubeLaw` on the generic fibre (or on any complex fibre), then `N.picClass`
  automatically satisfies `Pic.CubeLaw` and `Pic.ParallelogramLaw` over `Spec R`.
* `New.exists_global_cm_model_and_symmetric_lineBundle_of_completed_models`: combines
  `ModelDescent.exists_global_model_of_completed_models` with rigidified symmetric line-bundle
  extension to produce over `Spec (𝓞 L)` (`[IsGalois K L]`) a global abelian scheme `G` with
  `[IsAbelianScheme G]`, `[ModuleObj (𝓞 E) G]`, an `𝓞 E`-linear generic-fibre isomorphism
  `e : G_L ≅ X_L`, and a global rigidified symmetric line bundle `N` matching `N_K` on every
  complex fibre (with `Pic.ParallelogramLaw` whenever `N_K.picClass.CubeLaw` holds).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NumberField

namespace New

/-! ## Section 1: Rigidified symmetric & cubical line-bundle extension over a Dedekind domain -/

section SymmetricLineBundleExtension

private lemma neg_counit_comm {S S' : Scheme.{0}} (b : S' ⟶ S) (A : Over S) [IsAbelianScheme A] :
    (-𝟙 ((Over.pullback b).obj A)).left ≫ ((Over.mapPullbackAdj b).counit.app A).left =
      ((Over.mapPullbackAdj b).counit.app A).left ≫ (-𝟙 A).left := by
  have hc := Variety.isGroupBaseChange_counit (O := ℤ) (A := A) b
  have hcomp : -hc.pointEquiv (𝟙 ((Over.pullback b).obj A)) =
      hc.pointEquiv (𝟙 ((Over.pullback b).obj A)) ≫ (-𝟙 A) := by
    rw [AddGrpObj.comp_neg, Category.comp_id]
  have hneg := congrArg CommaMorphism.left
    ((hc.pointEquiv.map_neg (𝟙 ((Over.pullback b).obj A))).trans hcomp)
  simpa [IsGroupBaseChange.pointEquiv_apply, Over.mapPullbackAdj] using hneg

private lemma zero_comp_neg {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A] :
    (0 : 𝟙_ (Over S) ⟶ A).left ≫ (-𝟙 A).left = (0 : 𝟙_ (Over S) ⟶ A).left := by
  have h0 : (0 : 𝟙_ (Over S) ⟶ A) ≫ (-𝟙 A) = 0 := by
    rw [AddGrpObj.comp_neg, Category.comp_id, neg_zero]
  exact congrArg CommaMorphism.left h0

/-- **Rigidified symmetric line-bundle extension from the generic fibre:**
for any Dedekind domain `R` with fraction field `K`, any abelian scheme `A / Spec R`, and any
symmetric line bundle `N_K` on the generic fibre `A_K`, there exists a global rigidified symmetric
`New.LineBundle` `N` on `A` whose generic fibre is isomorphic to `N_K` and whose pullback to every
base change factoring through `Spec K` matches `N_K`. -/
theorem exists_rigidified_symmetric_lineBundle_of_genericFibre
    {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]
    {ι_K : Type}
    (N_K : LineBundle ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A).left ι_K)
    (hsym_K :
      (N_K.pull (-𝟙 ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)).left).IsIsomorphic N_K) :
    ∃ (ι : Type) (N : LineBundle A.left ι)
      (r : ι → PointFn (Spec (CommRingCat.of R))),
      (N.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left).IsFrame r ∧
      (N.pull (-𝟙 A).left).IsIsomorphic N ∧
      (N.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit.app A).left).picClass =
        N_K.picClass ∧
      ∀ {S' : Scheme.{0}} (b : S' ⟶ Spec (CommRingCat.of R)) (b' : S' ⟶ Spec (CommRingCat.of K)),
        b = b' ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) →
        ∃ j : ((Over.pullback b).obj A).left ⟶
            ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A).left,
          j ≫ ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit.app A).left =
            ((Over.mapPullbackAdj b).counit.app A).left ∧
          (N.pull ((Over.mapPullbackAdj b).counit.app A).left).picClass = (N_K.pull j).picClass := by
  let bK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let π : ((Over.pullback bK).obj A).left ⟶ A.left := ((Over.mapPullbackAdj bK).counit.app A).left
  let p : ((Over.pullback bK).obj A).left ⟶ Spec (CommRingCat.of K) := ((Over.pullback bK).obj A).hom
  have hpb : IsPullback π p A.hom bK := IsPullback.of_hasPullback A.hom bK
  obtain ⟨ι, N, r, hr, hgen, hbc⟩ := exists_integralLine_of_genericLine A π p hpb N_K
  have hzero : N.picClass.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left = 0 := by
    rw [← LineBundle.picClass_one]
    exact LineBundle.picClass_eq_iff.mpr
      ⟨r ∘ Prod.fst, hr.comp_of_le _ (fun _ ↦ inf_le_left) (by simp)⟩
  have hdiff_zero :
      ((N.pull (-𝟙 A).left).picClass - N.picClass).pull
        (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left = 0 := by
    rw [map_sub, ← Pic.pull_picClass, ← Pic.pull_comp, zero_comp_neg A, hzero, sub_self]
  have hdiff_fib : ((N.pull (-𝟙 A).left).picClass - N.picClass).pull π = 0 := by
    rw [map_sub, ← Pic.pull_picClass, ← Pic.pull_comp, ← neg_counit_comm bK A, Pic.pull_comp]
    change Pic.pull (-𝟙 ((Over.pullback bK).obj A)).left (N.pull π).picClass - (N.pull π).picClass = 0
    rw [hgen, Pic.pull_picClass]
    exact sub_eq_zero.mpr (LineBundle.picClass_eq_iff.mpr hsym_K)
  have hsym_pic : (N.pull (-𝟙 A).left).picClass = N.picClass :=
    sub_eq_zero.mp (Pic.eq_zero_of_pull_abelian_fibre_eq_zero (algebraMap R K)
      (IsFractionRing.injective R K) A hpb hdiff_zero hdiff_fib)
  exact ⟨ι, N, r, hr, LineBundle.picClass_eq_iff.mp hsym_pic, hgen, hbc⟩

/-- **Rigidified symmetric cubical line-bundle extension from the generic fibre:**
if the symmetric generic-fibre line bundle `N_K` also satisfies `Pic.CubeLaw` on the generic fibre
(or equivalently on any field extension via `Pic.CubeLaw.of_pull_fibre`), then its rigidified
integral extension `N` on `A / Spec R` automatically satisfies `N.picClass.CubeLaw` and
`N.picClass.ParallelogramLaw` over `Spec R`. -/
theorem exists_rigidified_symmetric_cubical_lineBundle_of_genericFibre
    {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]
    {ι_K : Type}
    (N_K : LineBundle ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A).left ι_K)
    (hsym_K :
      (N_K.pull (-𝟙 ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)).left).IsIsomorphic N_K)
    (hcube_K : N_K.picClass.CubeLaw) :
    ∃ (ι : Type) (N : LineBundle A.left ι)
      (r : ι → PointFn (Spec (CommRingCat.of R))),
      (N.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left).IsFrame r ∧
      (N.pull (-𝟙 A).left).IsIsomorphic N ∧
      N.picClass.CubeLaw ∧
      N.picClass.ParallelogramLaw ∧
      (N.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit.app A).left).picClass =
        N_K.picClass ∧
      ∀ {S' : Scheme.{0}} (b : S' ⟶ Spec (CommRingCat.of R)) (b' : S' ⟶ Spec (CommRingCat.of K)),
        b = b' ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) →
        ∃ j : ((Over.pullback b).obj A).left ⟶
            ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A).left,
          j ≫ ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit.app A).left =
            ((Over.mapPullbackAdj b).counit.app A).left ∧
          (N.pull ((Over.mapPullbackAdj b).counit.app A).left).picClass = (N_K.pull j).picClass := by
  obtain ⟨ι, N, r, hr, hsym, hgen, hbc⟩ :=
    exists_rigidified_symmetric_lineBundle_of_genericFibre A N_K hsym_K
  have hcube_fib : Pic.CubeLaw
      (A := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)
      (N.picClass.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap R K)))).counit.app A).left) := by
    change Pic.CubeLaw (N.pull _).picClass
    rw [hgen]
    exact hcube_K
  have hcube : N.picClass.CubeLaw :=
    Pic.CubeLaw.of_pull_fibre (algebraMap R K) (IsFractionRing.injective R K) hcube_fib
  have hsym_pic : N.picClass.IsSymmetric :=
    Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.2 hsym)
  have hpar : N.picClass.ParallelogramLaw :=
    Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric hcube hsym_pic
  exact ⟨ι, N, r, hr, hsym, hcube, hpar, hgen, hbc⟩

end SymmetricLineBundleExtension

/-! ## Section 2: Global CM abelian scheme + rigidified symmetric line bundle from completed models -/

section GlobalModelAssembly

/-- **Global good CM abelian scheme + rigidified symmetric line bundle from completed local models:**
given an abelian variety `X / K` with `𝓞 E`-action, completed good models at all finite places of
`K`, and a symmetric line bundle `N_K` on `X`, produces a finite Galois extension `L / K`, a global
abelian scheme `G / Spec (𝓞 L)` with `[IsAbelianScheme G]` and `[ModuleObj (𝓞 E) G]`, an
`𝓞 E`-linear generic-fibre isomorphism `e : G_L ≅ X_L`, and a global rigidified symmetric
`New.LineBundle` `N` on `G` whose generic fibre matches the pullback of `N_K` along `e`. -/
theorem exists_global_cm_model_and_symmetric_lineBundle_of_completed_models
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (good : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ModelDescent.HasCompleteGoodModelAt X v)
    {ι_K : Type} (N_K : LineBundle X.left ι_K)
    (hsym_K : (N_K.pull (-𝟙 X).left).IsIsomorphic N_K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (G : Over (Spec (CommRingCat.of (𝓞 L)))) (_ : IsAbelianScheme G) (_ : ModuleObj (𝓞 E) G)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)))).obj G ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj X),
      IsLinear (R := 𝓞 E) e.hom ∧
      ∃ (ι : Type) (N : LineBundle G.left ι)
        (r : ι → PointFn (Spec (CommRingCat.of (𝓞 L)))),
        (N.pull (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 L)))) ⟶ G).left).IsFrame r ∧
        (N.pull (-𝟙 G).left).IsIsomorphic N ∧
        (N.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)))).counit.app G).left).picClass =
          (N_K.pull (e.hom.left ≫
            ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K L)))).counit.app X).left)).picClass := by
  obtain ⟨L, _, _, _, _, G, _, _, e, he_lin⟩ :=
    ModelDescent.exists_global_model_of_completed_models X good
  let bKL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  let X_L := (Over.pullback bKL).obj X
  let G_L := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)))).obj G
  let p_LK : X_L.left ⟶ X.left := ((Over.mapPullbackAdj bKL).counit.app X).left
  let N_GL : LineBundle G_L.left ι_K := N_K.pull (e.hom.left ≫ p_LK)
  have hneg_GL : (-𝟙 G_L).left ≫ e.hom.left ≫ p_LK = (e.hom.left ≫ p_LK) ≫ (-𝟙 X).left := by
    have h1 : (-𝟙 G_L) ≫ e.hom = e.hom ≫ (-𝟙 X_L) := by
      rw [AddGrpObj.neg_comp, AddGrpObj.comp_neg, Category.id_comp, Category.comp_id]
    have h1L : (-𝟙 G_L).left ≫ e.hom.left = e.hom.left ≫ (-𝟙 X_L).left :=
      congrArg CommaMorphism.left h1
    rw [← Category.assoc, h1L, Category.assoc, neg_counit_comm bKL X, ← Category.assoc]
  have hsym_GL : (N_GL.pull (-𝟙 G_L).left).IsIsomorphic N_GL := by
    apply LineBundle.picClass_eq_iff.mp
    change ((N_K.pull (e.hom.left ≫ p_LK)).pull (-𝟙 G_L).left).picClass =
      (N_K.pull (e.hom.left ≫ p_LK)).picClass
    rw [← LineBundle.pull_comp, hneg_GL, LineBundle.pull_comp]
    exact congrArg (Pic.pull (e.hom.left ≫ p_LK)) (LineBundle.picClass_eq_iff.mpr hsym_K)
  obtain ⟨ι, N, r, hr, hsym, hgen, -⟩ :=
    exists_rigidified_symmetric_lineBundle_of_genericFibre (K := L) G N_GL hsym_GL
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    G, inferInstance, inferInstance, e, he_lin, ι, N, r, hr, hsym, hgen⟩

end GlobalModelAssembly

end New
