/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineBaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPullbackComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginLineTensorComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerP1.FiniteP1CoefficientExistence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteP1ArbitraryBaseIntegrals
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteP1CoordinateKernel
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteP1AdjunctionOfIntegrals
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Normalized.NormalizedTateLineComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.EtaleCohomology.TateTwist.Normalized
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.EtaleCohomology.Purity.Smooth.AffineSpace
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.LeftAdjointUnitTransfer

/-!
# The diagonal unit of the projective line on towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible. At every level `n`, compact support along `q` is left adjoint
to the level `n` twisted pullback `q^*(-)(1)[2]` on pro-étale constructible complexes of finite
Tor dimension with coefficients `O_E/ℓ^{n+1}`. We construct the diagonal unit
`M ⟶ q^*(Rq_{*,•} M)(1)[2]` on constructible towers, computed level by level by such
adjunctions, as the kernel unit of a diagonal kernel on towers, whose existence is still open.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelAdjunctionProjectiveLine`: the level `n`
  adjunction.
* `SpTowerCalculus.exists_towerDiagonalKernel_projectiveLine_of_bijective`: a diagonal kernel on
  towers whose level `n` kernel units are universal arrows is the diagonal kernel relative to
  given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_projectiveLine`: the
  diagonal kernel of the projective line on towers.
* `SpTowerCalculus.exists_diagonalUnit_levelAutomorphism_projectiveLine`: the tower diagonal unit
  relative to given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_diagonalUnit_projectiveLine`: the diagonal
  unit.

## Implementation details

The level `n` adjunction is the étale adjunction `Rq_* ⊣ Lq^*(- ⊗ᴸ Λ_N(1))[2]` of
`AlgebraicGeometry.Etale.finiteP1AdjunctionOfIntegrals` for `Λ = O_E/ℓ^{n+1}` and
`N = ℓ^{n+1}`, restricted to constructible complexes of finite Tor dimension and transported
along the comparison from étale to pro-étale constant coefficients, which is an equivalence on
them (`AlgebraicGeometry.ProEtale.finiteTorComparison`). Under this comparison the étale direct
image is compact support, the étale pullback is the pro-étale pullback, and the tensor product
with the finite root-of-unity line `Λ_N(1)` is the tensor product with the level `n` Tate line
(`AlgebraicGeometry.ProEtale.SpTowerP1.CoefficientCoordinates.line` and
`AlgebraicGeometry.ProEtale.SpTowerClasses.lineEvaluation`).

Any two adjunctions between the same functors differ by an automorphism of the left adjoint
(`CategoryTheory.Adjunction.ofNatIsoLeft`), so the diagonal unit only has to be the unit of the
given level adjunctions up to such automorphisms. It is the kernel unit
`M ⟶ a_* Δ_* Δ^* b^* M ⟶ (a_* b^* M)(1)[2] ≅ (q^* q_* M)(1)[2]` of a diagonal kernel
`κ_N : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `P ×_S P`, where `a, b : P ×_S P ⟶ P` are the
projections and `Δ` is the diagonal (`towerKernelUnit` in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnit`), and its levels
are computed by `levelFormula_towerKernelUnit` (in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels`).

The diagonal kernel `κ` has to be given at every level `n` by a level `n` diagonal kernel `κn`,
whose kernel pre-unit is the unit of the given level adjunction up to an automorphism of level `n`
compact support, and this automorphism has to be natural on all constructible complexes of finite
Tor dimension at level `n`. Both are formal consequences of a pointwise condition. Level `n`
evaluation has a left adjoint `L_n` with invertible unit (`spDerivedCoefficientLevelAdjunction`),
so `κ` read at the towers `L_n K` is a natural transformation `κn` at level `n`, which agrees with
the level `n` evaluation of `κ` at every tower by naturality of `κ` along the counit
`L_n (ev_n N) ⟶ N` (`CategoryTheory.Adjunction.exists_natTrans_comp_app_eq_of_isIso_unit`). Its
kernel pre-unit, followed by the inverse of base change, is natural, and it is the unit of the
given level adjunction up to an automorphism as soon as its components are universal arrows
(`CategoryTheory.ObjectProperty.exists_iso_unit_eq_of_bijective`). Base change is invertible on
level `n` extensions by zero of constructible complexes of finite Tor dimension, because these are
levels of the constructible towers `L_n K` (`isIso_levelBaseChange_app_levelOpen_projectiveLine`).
The remaining input is `exists_towerDiagonalKernel_universal_projectiveLine`: a diagonal kernel on
towers whose level `n` kernel units are universal arrows.

## TODO

Prove `exists_towerDiagonalKernel_universal_projectiveLine`. The intended kernel is the action of
the tower diagonal class `Δ_* O_E ⟶ O_E(1)[2]` (`SpTowerClasses.Diagonal`, not yet instantiated)
followed by the projection formula. Its level `n` kernel unit is then the kernel unit of the finite
diagonal class, an adjunction unit by
`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction_of_class` transported along
`AlgebraicGeometry.ProEtale.finiteTorComparison`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section ProjectiveLine

variable (S : Scheme.{u})

/-- Level `n` compact support for the projective line is left adjoint to the level `n` twisted
pullback on constructible complexes of finite Tor dimension. -/
def levelAdjunctionProjectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ) :
    projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let A := SpTowerShriek.R l E n
  let Λ := ULift.{u + 1, u} A
  let N := l ^ (n + 1)
  have hN : 0 < N := pow_pos (Fact.out : l.Prime).pos _
  have hΛ : (N : Λ) = 0 := SpTowerP1.levelAnnihilates l E n
  have hSl : IsUnit (l : Γ(S, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.2 (NeZero.ne (l : k))).map
      ((S ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have hS : IsUnit (N : Γ(S, ⊤)) := by simpa [N] using hSl.pow (n + 1)
  have hPN : IsUnit (N : Γ(P, ⊤)) := by simpa [N] using hP.pow (n + 1)
  have : HasInvertibleExponent Λ S := .of_hom (S ↘ Spec (.of k))
  have : HasInvertibleExponent Λ P := .of_hom (P ↘ S)
  have hInt := Etale.exists_arbitraryBaseFiniteP1Integrals N hN Λ hΛ
  let t := hInt.choose
  let d := hInt.choose_spec.choose
  let adj :=
    Etale.finiteP1AdjunctionOfIntegrals Λ N hN hΛ t d hInt.choose_spec.choose_spec.1 S hS _
      (Etale.finiteP1DiagonalClass_integral Λ N hΛ t d S hS (hInt.choose_spec.choose_spec.2 S hS))
  let T := Scheme.finiteEtaleTateLine P N Λ hΛ
  let DP := Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) P
  let DS := Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S
  have hL : DP ((DerivedCategory.singleFunctor _ 0).obj T) := by
    have : NeZero (ringChar Λ) := ⟨CharP.ringChar_ne_zero_of_finite Λ⟩
    let : Etale.HasTateTwist Λ := (Etale.hasKummerClass Λ).toHasTateTwist
    have : Etale.HasTateTwist.IsNormalized Λ :=
      ⟨⟨Etale.hasKummerClass Λ, rfl, Etale.hasKummerClass_isNormalized Λ⟩⟩
    obtain ⟨e⟩ := Etale.nonempty_normalizedTateLineComparison Λ N hN hΛ P hPN
    exact DP.prop_of_iso e (Etale.boundedConstructibleFiniteTor_tateObject Λ P 1)
  have hF (K) (hK : DP K) :
      DS ((Etale.lowerStar (ModuleCat.{u + 1} Λ) (P ↘ S)).rightDerivedFunctor.obj K) :=
    Etale.constructibleFiniteTor_rightDerivedLowerStar_of_isProper (k := k) Λ
      (P ↘ S ≫ S ↘ Spec (.of k)) (S ↘ Spec (.of k)) (P ↘ S) rfl hK
  have hG (K) (hK : DS K) : DP ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) (P ↘ S)) ⋙
      ((Etale.derivedTensor (ModuleCat.{u + 1} Λ) P).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj T) ⋙ shiftFunctor _ (2 : ℤ))).obj K) :=
    Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
      (Etale.constructibleFiniteTor_tensor Λ P
        (Etale.constructibleFiniteTor_leftDerivedUpperStar _ (P ↘ S) hK) hL) 2
  let Fet :=
    DS.lift (DP.ι ⋙ (Etale.lowerStar (ModuleCat.{u + 1} Λ) (P ↘ S)).rightDerivedFunctor)
      fun K ↦ hF _ K.property
  let Get := DP.lift (DS.ι ⋙ L(Etale.upperStar (ModuleCat.{u + 1} Λ) (P ↘ S)) ⋙
      ((Etale.derivedTensor (ModuleCat.{u + 1} Λ) P).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj T) ⋙ shiftFunctor _ (2 : ℤ)))
    fun K ↦ hG _ K.property
  let adjCtf : Fet ⊣ Get :=
    adj.restrictFullyFaithful DP.fullyFaithfulι DS.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  let JP := finiteTorComparison P A
  let JS := finiteTorComparison S A
  let βL : JP ⋙ projectiveLineLevelSupport l E S k b n ≅ Fet ⋙ JS :=
    ((spFiniteConstructibleTor S A).fullyFaithfulι.whiskeringRight _).preimageIso
      (finiteTorComparisonDirectImageIso A (P ↘ S))
  let := (levelTwist_exact l E hP c n).1
  let := (levelTwist_exact l E hP c n).2.1
  let := (levelTwist_exact l E hP c n).2.2
  have := lineModule_evaluation_isFiniteLocallyFreeOfRank_one l E hP c n
  let eT := finiteCoefficientIntrinsicDerivedComparisonTensorIso P A T
    (Etale.isLisseRankOneSheaf_finiteEtaleTateLine Λ N hN hΛ P hPN)
    ((SpTowerShriek.ev l E P n).obj (lineModule l E c))
    ((SpTowerP1.finiteP1CoefficientCoordinates l E n P hPN).line ≪≫
      (lineEvaluation l E c n).symm)
  let Lq := L(Etale.upperStar (ModuleCat.{u + 1} Λ) (P ↘ S))
  let Tq := (Etale.derivedTensor (ModuleCat.{u + 1} Λ) P).flip.obj
    ((DerivedCategory.singleFunctor _ 0).obj T)
  let CP := finiteCoefficientIntrinsicDerivedComparison P A
  let CS := finiteCoefficientIntrinsicDerivedComparison S A
  let lD := (levelTwist l E c n).mapDerivedCategory
  let sh := shiftFunctor (proEtaleDerivedCategory P A) (2 : ℤ)
  let e₁ : CS ⋙ levelTwistedPullback l E (P ↘ S) hP c n ≅ (Lq ⋙ CP) ⋙ (lD ⋙ sh) :=
    Functor.isoWhiskerRight
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A (P ↘ S)).symm (lD ⋙ sh)
  let e₂ : (Lq ⋙ CP) ⋙ (lD ⋙ sh) ≅ Lq ⋙ ((Tq ⋙ CP) ⋙ sh) :=
    Functor.isoWhiskerLeft Lq (Functor.isoWhiskerRight eT.symm sh)
  let e₃ : Lq ⋙ ((Tq ⋙ CP) ⋙ sh) ≅ Lq ⋙ (Tq ⋙ (shiftFunctor _ (2 : ℤ) ⋙ CP)) :=
    Functor.isoWhiskerLeft Lq (Functor.isoWhiskerLeft Tq
      ((finiteCoefficientIntrinsicComparison P A).mapDerivedCategory.commShiftIso (2 : ℤ)).symm)
  let βG : JS ⋙ levelTwistedPullbackCtf l E (P ↘ S) hP c n ≅ Get ⋙ JP :=
    ((spFiniteConstructibleTor P A).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft DS.ι (e₁ ≪≫ e₂ ≪≫ e₃))
  let eP := JP.asEquivalence
  let eS := JS.asEquivalence
  let adj₁ := (eP.symm.toAdjunction.comp adjCtf).comp eS.toAdjunction
  let isoL : projectiveLineLevelSupport l E S k b n ≅ eP.inverse ⋙ Fet ⋙ JS :=
    (eP.invFunIdAssoc _).symm ≪≫ Functor.isoWhiskerLeft eP.inverse βL
  let isoG : levelTwistedPullbackCtf l E (P ↘ S) hP c n ≅ eS.inverse ⋙ Get ⋙ JP :=
    (eS.invFunIdAssoc _).symm ≪≫ Functor.isoWhiskerLeft eS.inverse βG
  exact (adj₁.ofNatIsoLeft isoL.symm).ofNatIsoRight isoG.symm

section KernelUnit

-- Use the coefficient-universe sheafification, as `towerKernelUnit` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

/-- The level `n` base change map for `P ×_S P ⟶ P` is invertible on the level `n` extension by
zero of every constructible complex of finite Tor dimension on the projective line. -/
theorem isIso_levelBaseChange_app_levelOpen_projectiveLine
    (k : Type u) [Field k] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))] (n : ℕ)
    {K : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n)}
    (hK : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) K) :
    IsIso ((levelBaseChange l E _ (projectiveLineCompactification S) n).app
      ((levelOpen l E (projectiveLineCompactification S) b n).obj K)) := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let : P.Over (Spec (.of k)) := ⟨P ↘ S ≫ S ↘ Spec (.of k)⟩
  have : (P ↘ S).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsSeparated (P ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (P ↘ S ≫ S ↘ Spec (.of k)))
  have : LocallyOfFiniteType (P ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (P ↘ S ≫ S ↘ Spec (.of k)))
  have : QuasiCompact (P ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (P ↘ S ≫ S ↘ Spec (.of k)))
  exact isIso_levelBaseChange_app_levelOpen_of_constructible l E _ b o q k n hK

/-- A level `n` diagonal kernel `κn` of the projective line whose kernel units are universal
arrows has, as kernel pre-units, the units of a given adjunction `adj` between level `n` compact
support and the level `n` twisted pullback, followed by `G_n α` for an automorphism `α` of level
`n` compact support and by base change. -/
theorem exists_levelAutomorphism_of_bijective_projectiveLine
    (k : Type u) [Field k] [NeZero (l : k)] (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ)
    (adj : projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n)
    (κn : levelKernelSource l E (projectiveLineCompactification S) n ⟶
      levelKernelTarget l E (projectiveLineCompactification S) hP c n)
    (h :
      ∀ (K : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n))
        (hK : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S)
          (SpTowerShriek.R l E n) K)
        (N : proEtaleDerivedCategory S (SpTowerShriek.R l E n)),
        spFiniteConstructibleTor S (SpTowerShriek.R l E n) N →
        haveI := isIso_levelBaseChange_app_levelOpen_projectiveLine l E S k b o q n hK
        Function.Bijective fun β : (SpTowerShriek.finiteF l E b
            (projectiveLineCompactification S) n).obj K ⟶ N ↦
          levelKernelPreUnit l E (projectiveLineCompactification S) b hP c n κn K ≫
            inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
                (Category.id_comp (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm)).app _ ≫
              (levelTwistShift l E hP c n).map
                ((levelBaseChange l E _ (projectiveLineCompactification S) n).app
                  ((levelOpen l E (projectiveLineCompactification S) b n).obj K))) ≫
            (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map β) :
    ∃ α : projectiveLineLevelSupport l E S k b n ≅ projectiveLineLevelSupport l E S k b n,
      ∀ (K : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n))
        (hK : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S)
          (SpTowerShriek.R l E n) K),
        levelKernelPreUnit l E (projectiveLineCompactification S) b hP c n κn K =
          (adj.unit.app ⟨K, hK⟩).hom ≫
            ((levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              (α.hom.app ⟨K, hK⟩)).hom ≫
            (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
              (Category.id_comp (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm)).app _ ≫
            (levelTwistShift l E hP c n).map
              ((levelBaseChange l E _ (projectiveLineCompactification S) n).app
                ((levelOpen l E (projectiveLineCompactification S) b n).obj K)) := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let u : 𝟭 _ ⟶ levelOpen l E (projectiveLineCompactification S) b n ⋙
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (Limits.pullback.fst (projectiveLineCompactification S).g (𝟙 P ≫ P ↘ S)) ⋙
      levelKernelTarget l E (projectiveLineCompactification S) hP c n :=
    levelDiagonalUnit l E (projectiveLineCompactification S) b n ≫
      Functor.whiskerLeft (levelOpen l E (projectiveLineCompactification S) b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (Limits.pullback.fst (projectiveLineCompactification S).g (𝟙 P ≫ P ↘ S))) κn
  let ρ : SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n ⋙
      levelTwistedPullback l E (P ↘ S) hP c n ⟶
      levelOpen l E (projectiveLineCompactification S) b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (Limits.pullback.fst (projectiveLineCompactification S).g (𝟙 P ≫ P ↘ S)) ⋙
        levelKernelTarget l E (projectiveLineCompactification S) hP c n :=
    Functor.whiskerLeft _ (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
        (Category.id_comp (P ↘ S)).symm)) ≫
      Functor.whiskerLeft (levelOpen l E (projectiveLineCompactification S) b n)
        (Functor.whiskerRight (levelBaseChange l E _ (projectiveLineCompactification S) n)
          (levelTwistShift l E hP c n))
  have hρ (K) (hK : spFiniteConstructibleTor P (SpTowerShriek.R l E n) K) :
      IsIso (ρ.app K) := by
    have h₁ : IsIso ((Functor.whiskerLeft
        (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n)
        (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
          (Category.id_comp (P ↘ S)).symm))).app K) :=
      inferInstance
    have h₂ : IsIso ((Functor.whiskerLeft (levelOpen l E (projectiveLineCompactification S) b n)
        (Functor.whiskerRight (levelBaseChange l E _ (projectiveLineCompactification S) n)
          (levelTwistShift l E hP c n))).app K) := by
      have := isIso_levelBaseChange_app_levelOpen_projectiveLine l E S k b o q n hK
      exact Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  obtain ⟨α, hα⟩ := ObjectProperty.exists_iso_unit_eq_of_bijective
    (QP := spFiniteConstructibleTor P (SpTowerShriek.R l E n))
    (QS := spFiniteConstructibleTor S (SpTowerShriek.R l E n))
    (Fd := SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n)
    (Gd := levelTwistedPullback l E (P ↘ S) hP c n)
    (fun M ↦ spFiniteConstructibleTor_finiteF_projectiveLine l E S k b n M.property)
    (fun K ↦ spFiniteConstructibleTor_levelTwistedPullback l E _ hP c n K.property)
    adj u ρ hρ h
  exact ⟨α, hα⟩

/-- The diagonal kernel of the projective line on towers relative to given level adjunctions
`adj n`, from a diagonal kernel `κ` on towers whose level `n` kernel units are universal arrows:
for every level `n` diagonal kernel `κn` realizing `κ` at level `n`, every constructible complex
`K` of finite Tor dimension on `P` and every such complex `N` on `S`, the map `β ↦ u_K ≫ G_n β`
from `Rq_* K ⟶ N` to `K ⟶ G_n N` is bijective, where `u_K` is the level `n` kernel pre-unit of
`κn` at `K` followed by the inverse of base change. -/
theorem exists_towerDiagonalKernel_projectiveLine_of_bijective
    (k : Type u) [Field k] [NeZero (l : k)] (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S))
    (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n)
    (h : ∃ κ : towerKernelSource l E (projectiveLineCompactification S) b o q ⟶
        towerKernelTarget l E (projectiveLineCompactification S) b o q t,
      ∀ (n : ℕ) (κn : levelKernelSource l E (projectiveLineCompactification S) n ⟶
          levelKernelTarget l E (projectiveLineCompactification S) hP c n),
        (∀ N, (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (κ.app N) ≫
            (towerKernelTargetEvaluationIso l E (projectiveLineCompactification S) b o q hP t
              n).hom.app N =
          (towerKernelSourceEvaluationIso l E (projectiveLineCompactification S) b o q n).hom.app
              N ≫ κn.app _) →
        ∀ (K : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n))
          (hK : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S)
            (SpTowerShriek.R l E n) K)
          (N : proEtaleDerivedCategory S (SpTowerShriek.R l E n)),
          spFiniteConstructibleTor S (SpTowerShriek.R l E n) N →
          haveI := isIso_levelBaseChange_app_levelOpen_projectiveLine l E S k b o q n hK
          Function.Bijective fun β : (SpTowerShriek.finiteF l E b
              (projectiveLineCompactification S) n).obj K ⟶ N ↦
            levelKernelPreUnit l E (projectiveLineCompactification S) b hP c n κn K ≫
              inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
                  (Category.id_comp (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm)).app _ ≫
                (levelTwistShift l E hP c n).map
                  ((levelBaseChange l E _ (projectiveLineCompactification S) n).app
                    ((levelOpen l E (projectiveLineCompactification S) b n).obj K))) ≫
              (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map β) :
    ∃ κ : towerKernelSource l E (projectiveLineCompactification S) b o q ⟶
        towerKernelTarget l E (projectiveLineCompactification S) b o q t,
      ∀ n : ℕ, ∃ κn : levelKernelSource l E (projectiveLineCompactification S) n ⟶
          levelKernelTarget l E (projectiveLineCompactification S) hP c n,
        (∀ N, (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (κ.app N) ≫
            (towerKernelTargetEvaluationIso l E (projectiveLineCompactification S) b o q hP t
              n).hom.app N =
          (towerKernelSourceEvaluationIso l E (projectiveLineCompactification S) b o q n).hom.app
              N ≫ κn.app _) ∧
        ∃ α : projectiveLineLevelSupport l E S k b n ≅ projectiveLineLevelSupport l E S k b n,
          ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
            (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
            levelKernelPreUnit l E (projectiveLineCompactification S) b hP c n κn
                ((spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
                  (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj M) =
              ((adj n).unit.app ⟨_, hM.1 n⟩).hom ≫
                ((levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
                  (α.hom.app ⟨_, hM.1 n⟩)).hom ≫
                (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
                  (Category.id_comp (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm)).app _ ≫
                (levelTwistShift l E hP c n).map
                  ((levelBaseChange l E _ (projectiveLineCompactification S) n).app
                    ((levelOpen l E (projectiveLineCompactification S) b n).obj
                      ((spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
                        (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj M))) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, fun n ↦ ?_⟩
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let W := Limits.pullback (projectiveLineCompactification S).g (𝟙 P ≫ P ↘ S)
  have := spDerivedCoefficientEvaluation_isIso_unit l E W (q.abelian W)
    (spDerivedCoefficientLevelAdjunction l E W (q.abelian W) n)
  obtain ⟨κn, hκn⟩ := Adjunction.exists_natTrans_comp_app_eq_of_isIso_unit κ
    (towerKernelSourceEvaluationIso l E (projectiveLineCompactification S) b o q n)
    (towerKernelTargetEvaluationIso l E (projectiveLineCompactification S) b o q hP t n)
    (spDerivedCoefficientLevelAdjunction l E W (q.abelian W) n)
  exact ⟨κn, hκn, (exists_levelAutomorphism_of_bijective_projectiveLine l E S k b o q hP c n
    (adj n) κn (hκ n κn hκn)).imp fun α hα M hM ↦
      hα ((spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
        (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj M) (hM.1 n)⟩

end KernelUnit

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
