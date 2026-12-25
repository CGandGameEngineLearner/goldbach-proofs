import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.PatchShaAvToNumberField.M02ShortWeierstrass
import Conjectures.Bsd.PatchShaAvToNumberField.M03EllipticProj
import Conjectures.Bsd.PatchShaAvToNumberField.M04PointExt
import Conjectures.Bsd.PatchShaAvToNumberField.M05BosmaLenstra

/-!
Construction of the group scheme structure `ellGrpObj` on `ellOver K a b` via
gluing the 16 Bosma-Lenstra open charts, yielding `shortAbVar : SAV.AbVar K`
and the Galois-equivariant isomorphism `geoRep_iso_shortAbVar`.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open Conjectures.Bsd.PatchShaFaithful
open scoped Classical MonObj TensorProduct

section EllipticGroup

variable (K : Type) [Field K] (a b : K)

/-! ### Stability of `LocallyOfFiniteType` and `GeometricallyReduced` Under Fiber Products -/

lemma locallyOfFiniteType_unit :
    LocallyOfFiniteType (𝟙_ (Over (Spec (.of K)))).hom := by
  change LocallyOfFiniteType (𝟙 (Spec (.of K)))
  infer_instance

lemma geometricallyReduced_unit :
    GeometricallyReduced (𝟙_ (Over (Spec (.of K)))).hom := by
  refine ⟨?_⟩
  intro L _ y W fstW sndW hpbW
  have hfst_iso : IsIso (𝟙 (Spec (.of K))) := inferInstance
  have hsnd_iso : IsIso sndW := MorphismProperty.of_isPullback hpbW hfst_iso
  have : IsOpenImmersion sndW := inferInstance
  have : IsReduced (Spec (.of L)) := inferInstance
  exact isReduced_of_isOpenImmersion sndW

lemma locallyOfFiniteType_tensor {X Y : Over (Spec (.of K))}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType (X ⊗ Y).hom := by
  change LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)
  have : LocallyOfFiniteType (pullback.fst X.hom Y.hom) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

lemma geometricallyReduced_tensor {X Y : Over (Spec (.of K))}
    [LocallyOfFiniteType X.hom] [GeometricallyReduced X.hom]
    [LocallyOfFiniteType Y.hom] [GeometricallyReduced Y.hom] :
    GeometricallyReduced (X ⊗ Y).hom := by
  refine ⟨?_⟩
  intro L _ y W fstW sndW hpbW
  have hpbX : IsPullback (pullback.fst X.hom y) (pullback.snd X.hom y) X.hom y :=
    IsPullback.of_hasPullback X.hom y
  let m : W ⟶ pullback X.hom y :=
    pullback.lift (fstW ≫ pullback.fst X.hom Y.hom) sndW (by
      rw [Category.assoc]
      exact hpbW.w)
  have hm_fst : m ≫ pullback.fst X.hom y = fstW ≫ pullback.fst X.hom Y.hom :=
    pullback.lift_fst _ _ _
  have hm_snd : m ≫ pullback.snd X.hom y = sndW :=
    pullback.lift_snd _ _ _
  have hpb_top : IsPullback fstW m (pullback.fst X.hom Y.hom) (pullback.fst X.hom y) :=
    IsPullback.of_bot (by rwa [hm_snd]) hm_fst.symm hpbX
  have : Flat Y.hom := inferInstance
  have : Flat (pullback.fst X.hom Y.hom) := inferInstance
  have : GeometricallyReduced (pullback.fst X.hom Y.hom) := inferInstance
  have : Flat m := MorphismProperty.of_isPullback hpb_top inferInstance
  have : GeometricallyReduced m := MorphismProperty.of_isPullback hpb_top inferInstance
  have : IsReduced (pullback X.hom y) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ hpbX
  have : LocallyOfFiniteType (pullback.snd X.hom y) := inferInstance
  have : IsLocallyNoetherian (Spec (.of L)) := inferInstance
  have : IsLocallyNoetherian (pullback X.hom y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom y)
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian m

lemma isOpenImmersion_whiskerRight {X X' Y : Over (Spec (.of K))}
    (f : X ⟶ X') [IsOpenImmersion f.left] :
    IsOpenImmersion (f ▷ Y).left := by
  have hpb1 : IsPullback (pullback.fst X.hom Y.hom) (pullback.snd X.hom Y.hom) X.hom Y.hom :=
    IsPullback.of_hasPullback X.hom Y.hom
  have hpb2 : IsPullback (pullback.fst X'.hom Y.hom) (pullback.snd X'.hom Y.hom) X'.hom Y.hom :=
    IsPullback.of_hasPullback X'.hom Y.hom
  have hfst : (f ▷ Y).left ≫ pullback.fst X'.hom Y.hom = pullback.fst X.hom Y.hom ≫ f.left :=
    congrArg Over.Hom.left (whiskerRight_fst f Y)
  have hsnd : (f ▷ Y).left ≫ pullback.snd X'.hom Y.hom = pullback.snd X.hom Y.hom :=
    congrArg Over.Hom.left (whiskerRight_snd f Y)
  have hpb_top : IsPullback (pullback.fst X.hom Y.hom) (f ▷ Y).left f.left (pullback.fst X'.hom Y.hom) :=
    IsPullback.of_bot (by rw [hsnd, f.w]; exact hpb1) hfst.symm hpb2
  exact MorphismProperty.of_isPullback hpb_top inferInstance

lemma isOpenImmersion_whiskerLeft {X Y Y' : Over (Spec (.of K))}
    (g : Y ⟶ Y') [IsOpenImmersion g.left] :
    IsOpenImmersion (X ◁ g).left := by
  have hpb1 : IsPullback (pullback.snd X.hom Y.hom) (pullback.fst X.hom Y.hom) Y.hom X.hom :=
    (IsPullback.of_hasPullback X.hom Y.hom).flip
  have hpb2 : IsPullback (pullback.snd X.hom Y'.hom) (pullback.fst X.hom Y'.hom) Y'.hom X.hom :=
    (IsPullback.of_hasPullback X.hom Y'.hom).flip
  have hsnd : (X ◁ g).left ≫ pullback.snd X.hom Y'.hom = pullback.snd X.hom Y.hom ≫ g.left :=
    congrArg Over.Hom.left (whiskerLeft_snd X g)
  have hfst : (X ◁ g).left ≫ pullback.fst X.hom Y'.hom = pullback.fst X.hom Y.hom :=
    congrArg Over.Hom.left (whiskerLeft_fst X g)
  have hpb_top : IsPullback (pullback.snd X.hom Y.hom) (X ◁ g).left g.left (pullback.snd X.hom Y'.hom) :=
    IsPullback.of_bot (by rw [hfst, g.w]; exact hpb1) hsnd.symm hpb2
  exact MorphismProperty.of_isPullback hpb_top inferInstance

lemma isOpenImmersion_tensorHom {X X' Y Y' : Over (Spec (.of K))}
    (f : X ⟶ X') (g : Y ⟶ Y') [IsOpenImmersion f.left] [IsOpenImmersion g.left] :
    IsOpenImmersion (f ⊗ₘ g).left := by
  rw [MonoidalCategory.tensorHom_def, Over.comp_left]
  have : IsOpenImmersion (f ▷ Y).left := isOpenImmersion_whiskerRight K f
  have : IsOpenImmersion (X' ◁ g).left := isOpenImmersion_whiskerLeft K g
  exact IsOpenImmersion.comp _ _

/-! ### Pair Charts and Homogeneous Coordinates -/

abbrev chartAlg : Bool → Type
  | false => AZ K a b
  | true => AY K a b

instance instCommRingChartAlg : ∀ i : Bool, CommRing (chartAlg K a b i)
  | false => inferInstance
  | true => inferInstance

instance instAlgebraChartAlg : ∀ i : Bool, Algebra K (chartAlg K a b i)
  | false => inferInstance
  | true => inferInstance

abbrev chartImm : ∀ i : Bool, SAV.spec K (chartAlg K a b i) ⟶ ellOver K a b
  | false => chartImmZ K a b
  | true => chartImmY K a b

instance isOpenImmersion_chartImm (i : Bool) : IsOpenImmersion (chartImm K a b i).left := by
  cases i
  · exact isOpenImmersion_chartImmZ K a b
  · exact isOpenImmersion_chartImmY K a b

abbrev pairAlg (i j : Bool) : Type :=
  TensorProduct K (chartAlg K a b i) (chartAlg K a b j)

def pairIso (i j : Bool) :
    SAV.spec K (pairAlg K a b i j) ≅
      SAV.spec K (chartAlg K a b i) ⊗ SAV.spec K (chartAlg K a b j) :=
  Over.isoMk (pullbackSpecIso K (chartAlg K a b i) (chartAlg K a b j)).symm (by
    change (pullbackSpecIso K (chartAlg K a b i) (chartAlg K a b j)).inv ≫
        pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartAlg K a b i))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (pairAlg K a b i j)))
    rw [← pullbackSpecIso_hom_base, Iso.inv_hom_id_assoc])

lemma pairIso_hom_fst (i j : Bool) :
    (pairIso K a b i j).hom ≫ fst (SAV.spec K (chartAlg K a b i)) (SAV.spec K (chartAlg K a b j)) =
      SAV.specMap Algebra.TensorProduct.includeLeft := by
  ext1
  exact pullbackSpecIso_inv_fst K (chartAlg K a b i) (chartAlg K a b j)

lemma pairIso_hom_snd (i j : Bool) :
    (pairIso K a b i j).hom ≫ snd (SAV.spec K (chartAlg K a b i)) (SAV.spec K (chartAlg K a b j)) =
      SAV.specMap Algebra.TensorProduct.includeRight := by
  ext1
  exact pullbackSpecIso_inv_snd K (chartAlg K a b i) (chartAlg K a b j)

def pairImm (i j : Bool) : SAV.spec K (pairAlg K a b i j) ⟶ ellOver K a b ⊗ ellOver K a b :=
  (pairIso K a b i j).hom ≫ (chartImm K a b i ⊗ₘ chartImm K a b j)

instance isOpenImmersion_pairImm (i j : Bool) : IsOpenImmersion (pairImm K a b i j).left := by
  change IsOpenImmersion ((pairIso K a b i j).hom.left ≫ (chartImm K a b i ⊗ₘ chartImm K a b j).left)
  have : IsIso (pairIso K a b i j).hom.left :=
    inferInstanceAs (IsIso (pullbackSpecIso K (chartAlg K a b i) (chartAlg K a b j)).inv)
  have : IsOpenImmersion (chartImm K a b i ⊗ₘ chartImm K a b j).left :=
    isOpenImmersion_tensorHom K (chartImm K a b i) (chartImm K a b j)
  exact IsOpenImmersion.comp _ _

lemma pairImm_fst (i j : Bool) :
    pairImm K a b i j ≫ fst (ellOver K a b) (ellOver K a b) =
      SAV.specMap Algebra.TensorProduct.includeLeft ≫ chartImm K a b i := by
  unfold pairImm
  rw [Category.assoc, tensorHom_fst, ← Category.assoc, pairIso_hom_fst]

lemma pairImm_snd (i j : Bool) :
    pairImm K a b i j ≫ snd (ellOver K a b) (ellOver K a b) =
      SAV.specMap Algebra.TensorProduct.includeRight ≫ chartImm K a b j := by
  unfold pairImm
  rw [Category.assoc, tensorHom_snd, ← Category.assoc, pairIso_hom_snd]

lemma locallyOfFiniteType_pairAlg (i j : Bool) :
    LocallyOfFiniteType (SAV.spec K (pairAlg K a b i j)).hom := by
  have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
  have : LocallyOfFiniteType (ellOver K a b ⊗ ellOver K a b).hom :=
    locallyOfFiniteType_tensor K
  rw [← (pairImm K a b i j).w]
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

lemma geometricallyReduced_pairAlg (i j : Bool) :
    GeometricallyReduced (SAV.spec K (pairAlg K a b i j)).hom := by
  have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
  have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
  have : GeometricallyReduced (ellOver K a b ⊗ ellOver K a b).hom :=
    geometricallyReduced_tensor K
  rw [← (pairImm K a b i j).w]
  exact geometricallyReduced_of_isOpenImmersion (pairImm K a b i j).left
    (ellOver K a b ⊗ ellOver K a b).hom

def cX : ∀ i : Bool, chartAlg K a b i
  | false => xZ K a b
  | true => tY K a b

def cY : ∀ i : Bool, chartAlg K a b i
  | false => yZ K a b
  | true => 1

def cZ : ∀ i : Bool, chartAlg K a b i
  | false => 1
  | true => zY K a b

lemma chart_homogRep_scale [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (i : Bool) (ψ : chartAlg K a b i →ₐ[K] L) :
    let P := ptEquiv K a b hΔ L (SAV.specMap ψ ≫ chartImm K a b i)
    ∃ u : L, u ≠ 0 ∧
      ψ (cX K a b i) = u * (homogRep P).1 ∧
      ψ (cY K a b i) = u * (homogRep P).2.1 ∧
      ψ (cZ K a b i) = u * (homogRep P).2.2 := by
  dsimp only
  cases i with
  | false =>
    have hrel : ψ (yZ K a b) ^ 2 =
        ψ (xZ K a b) ^ 3 + algebraMap K L a * ψ (xZ K a b) + algebraMap K L b := by
      have h := congrArg ψ (yZ_sq K a b)
      simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using h
    have hψ : ψ = ptHomZ K a b (ψ (xZ K a b)) (ψ (yZ K a b)) hrel :=
      ptHomZ_ext K a b _ _ (ptHomZ_xZ K a b _ _ hrel).symm (ptHomZ_yZ K a b _ _ hrel).symm
    have hpt : ptEquiv K a b hΔ L (SAV.specMap ψ ≫ chartImm K a b false) =
        .some (ψ (xZ K a b)) (ψ (yZ K a b))
          (shortCurve_baseChange_nonsingular K a b hΔ L hrel) := by
      conv_lhs => rw [hψ]
      exact ptEquiv_ptSome K a b hΔ L _ _ hrel
    refine ⟨1, one_ne_zero, ?_⟩
    rw [hpt]
    simp [cX, cY, cZ, homogRep]
  | true =>
    by_cases hz : ψ (zY K a b) = 0
    · have hrel := congrArg ψ (zY_eq K a b)
      simp only [map_add, map_mul, map_pow, AlgHom.commutes, hz] at hrel
      have ht : ψ (tY K a b) = 0 :=
        eq_zero_of_pow_eq_zero (by linear_combination -hrel : ψ (tY K a b) ^ 3 = 0)
      have hpt : ptEquiv K a b hΔ L (SAV.specMap ψ ≫ chartImm K a b true) = .zero :=
        ptEquiv_chartY_of_eq_zero K a b hΔ L ψ hz
      refine ⟨1, one_ne_zero, ?_⟩
      rw [hpt]
      simp [cX, cY, cZ, homogRep, ht, hz]
    · obtain ⟨hns, hpt⟩ := ptEquiv_chartY_of_ne_zero K a b hΔ L ψ hz
      refine ⟨ψ (zY K a b), hz, ?_⟩
      rw [hpt]
      simp only [cX, cY, cZ, homogRep, map_one]
      exact ⟨(mul_div_cancel₀ _ hz).symm, (mul_one_div_cancel hz).symm, (mul_one _).symm⟩

def pX1 (i j : Bool) : pairAlg K a b i j := cX K a b i ⊗ₜ[K] 1
def pY1 (i j : Bool) : pairAlg K a b i j := cY K a b i ⊗ₜ[K] 1
def pZ1 (i j : Bool) : pairAlg K a b i j := cZ K a b i ⊗ₜ[K] 1
def pX2 (i j : Bool) : pairAlg K a b i j := 1 ⊗ₜ[K] cX K a b j
def pY2 (i j : Bool) : pairAlg K a b i j := 1 ⊗ₜ[K] cY K a b j
def pZ2 (i j : Bool) : pairAlg K a b i j := 1 ⊗ₜ[K] cZ K a b j

def pBlX (i j law : Bool) : pairAlg K a b i j :=
  blX law (algebraMap K _ a) (algebraMap K _ b)
    (pX1 K a b i j) (pY1 K a b i j) (pZ1 K a b i j)
    (pX2 K a b i j) (pY2 K a b i j) (pZ2 K a b i j)

def pBlY (i j law : Bool) : pairAlg K a b i j :=
  blY law (algebraMap K _ a) (algebraMap K _ b)
    (pX1 K a b i j) (pY1 K a b i j) (pZ1 K a b i j)
    (pX2 K a b i j) (pY2 K a b i j) (pZ2 K a b i j)

def pBlZ (i j law : Bool) : pairAlg K a b i j :=
  blZ law (algebraMap K _ a) (algebraMap K _ b)
    (pX1 K a b i j) (pY1 K a b i j) (pZ1 K a b i j)
    (pX2 K a b i j) (pY2 K a b i j) (pZ2 K a b i j)

def pDenom (i j law chart : Bool) : pairAlg K a b i j :=
  blDenom law chart (algebraMap K _ a) (algebraMap K _ b)
    (pX1 K a b i j) (pY1 K a b i j) (pZ1 K a b i j)
    (pX2 K a b i j) (pY2 K a b i j) (pZ2 K a b i j)

lemma eval_pBl_scale [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (i j law : Bool)
    (φ : pairAlg K a b i j →ₐ[K] L) :
    let P1 := ptEquiv K a b hΔ L (SAV.specMap φ ≫ pairImm K a b i j ≫ fst (ellOver K a b) (ellOver K a b))
    let P2 := ptEquiv K a b hΔ L (SAV.specMap φ ≫ pairImm K a b i j ≫ snd (ellOver K a b) (ellOver K a b))
    ∃ s : L, s ≠ 0 ∧
      φ (pBlX K a b i j law) = s * blX law (algebraMap K L a) (algebraMap K L b)
        (homogRep P1).1 (homogRep P1).2.1 (homogRep P1).2.2
        (homogRep P2).1 (homogRep P2).2.1 (homogRep P2).2.2 ∧
      φ (pBlY K a b i j law) = s * blY law (algebraMap K L a) (algebraMap K L b)
        (homogRep P1).1 (homogRep P1).2.1 (homogRep P1).2.2
        (homogRep P2).1 (homogRep P2).2.1 (homogRep P2).2.2 ∧
      φ (pBlZ K a b i j law) = s * blZ law (algebraMap K L a) (algebraMap K L b)
        (homogRep P1).1 (homogRep P1).2.1 (homogRep P1).2.2
        (homogRep P2).1 (homogRep P2).2.1 (homogRep P2).2.2 := by
  dsimp only
  let φ1 : chartAlg K a b i →ₐ[K] L := φ.comp Algebra.TensorProduct.includeLeft
  let φ2 : chartAlg K a b j →ₐ[K] L := φ.comp Algebra.TensorProduct.includeRight
  have hP1 : SAV.specMap φ ≫ pairImm K a b i j ≫ fst (ellOver K a b) (ellOver K a b) =
      SAV.specMap φ1 ≫ chartImm K a b i := by
    rw [pairImm_fst, ← Category.assoc, ← specMap_comp]
  have hP2 : SAV.specMap φ ≫ pairImm K a b i j ≫ snd (ellOver K a b) (ellOver K a b) =
      SAV.specMap φ2 ≫ chartImm K a b j := by
    rw [pairImm_snd, ← Category.assoc, ← specMap_comp]
  rw [hP1, hP2]
  obtain ⟨u, hu, huX, huY, huZ⟩ := chart_homogRep_scale K a b hΔ L i φ1
  obtain ⟨v, hv, hvX, hvY, hvZ⟩ := chart_homogRep_scale K a b hΔ L j φ2
  refine ⟨u ^ 2 * v ^ 2, mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv), ?_, ?_, ?_⟩
  · change φ.toRingHom (pBlX K a b i j law) = _
    rw [pBlX, map_blX]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    change blX law (algebraMap K L a) (algebraMap K L b)
        (φ1 (cX K a b i)) (φ1 (cY K a b i)) (φ1 (cZ K a b i))
        (φ2 (cX K a b j)) (φ2 (cY K a b j)) (φ2 (cZ K a b j)) = _
    rw [huX, huY, huZ, hvX, hvY, hvZ, blX_scale]
  · change φ.toRingHom (pBlY K a b i j law) = _
    rw [pBlY, map_blY]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    change blY law (algebraMap K L a) (algebraMap K L b)
        (φ1 (cX K a b i)) (φ1 (cY K a b i)) (φ1 (cZ K a b i))
        (φ2 (cX K a b j)) (φ2 (cY K a b j)) (φ2 (cZ K a b j)) = _
    rw [huX, huY, huZ, hvX, hvY, hvZ, blY_scale]
  · change φ.toRingHom (pBlZ K a b i j law) = _
    rw [pBlZ, map_blZ]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    change blZ law (algebraMap K L a) (algebraMap K L b)
        (φ1 (cX K a b i)) (φ1 (cY K a b i)) (φ1 (cZ K a b i))
        (φ2 (cX K a b j)) (φ2 (cY K a b j)) (φ2 (cZ K a b j)) = _
    rw [huX, huY, huZ, hvX, hvY, hvZ, blZ_scale]

lemma pBl_curve_eq [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (i j law : Bool) :
    pBlY K a b i j law ^ 2 * pBlZ K a b i j law - pBlX K a b i j law ^ 3 -
      algebraMap K (pairAlg K a b i j) a * pBlX K a b i j law * pBlZ K a b i j law ^ 2 -
      algebraMap K (pairAlg K a b i j) b * pBlZ K a b i j law ^ 3 = 0 := by
  have : LocallyOfFiniteType (SAV.spec K (pairAlg K a b i j)).hom :=
    locallyOfFiniteType_pairAlg K a b i j
  have : GeometricallyReduced (SAV.spec K (pairAlg K a b i j)).hom :=
    geometricallyReduced_pairAlg K a b i j
  apply eq_zero_of_eval_algClosure K
  intro φ
  simp only [map_sub, map_mul, map_pow, AlgHom.commutes]
  obtain ⟨s, _, hX, hY, hZ⟩ := eval_pBl_scale K a b hΔ (AlgebraicClosure K) i j law φ
  have hcurve := bosma_curve_eq a b hΔ law
    (ptEquiv K a b hΔ (AlgebraicClosure K)
      (SAV.specMap φ ≫ pairImm K a b i j ≫ fst (ellOver K a b) (ellOver K a b)))
    (ptEquiv K a b hΔ (AlgebraicClosure K)
      (SAV.specMap φ ≫ pairImm K a b i j ≫ snd (ellOver K a b) (ellOver K a b)))
  dsimp only at hcurve
  rw [hX, hY, hZ]
  linear_combination s ^ 3 * hcurve

/-! ### The 16-Chart Bosma-Lenstra Open Cover and Local Addition Morphisms -/

abbrev mulCoverChart (idx : Bool × Bool × Bool × Bool) : Type :=
  Localization.Away (pDenom K a b idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)

def mulCoverF (idx : Bool × Bool × Bool × Bool) :
    Spec (.of (mulCoverChart K a b idx)) ⟶ (ellOver K a b ⊗ ellOver K a b).left :=
  Spec.map (CommRingCat.ofHom (algebraMap (pairAlg K a b idx.1 idx.2.1) (mulCoverChart K a b idx))) ≫
    (pairImm K a b idx.1 idx.2.1).left

instance isOpenImmersion_mulCoverF (idx : Bool × Bool × Bool × Bool) :
    IsOpenImmersion (mulCoverF K a b idx) :=
  IsOpenImmersion.comp _ _

lemma mulCoverF_w (idx : Bool × Bool × Bool × Bool) :
    mulCoverF K a b idx ≫ (ellOver K a b ⊗ ellOver K a b).hom =
      (SAV.spec K (mulCoverChart K a b idx)).hom := by
  unfold mulCoverF
  rw [Category.assoc, (pairImm K a b idx.1 idx.2.1).w]
  change Spec.map (CommRingCat.ofHom (algebraMap (pairAlg K a b idx.1 idx.2.1) (mulCoverChart K a b idx))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (pairAlg K a b idx.1 idx.2.1))) =
    Spec.map (CommRingCat.ofHom (algebraMap K (mulCoverChart K a b idx)))
  rw [← Spec.map_comp]
  rfl

private lemma exists_pairImm_preimage (x : (ellOver K a b ⊗ ellOver K a b).left) :
    ∃ (i j : Bool) (w : Spec (.of (pairAlg K a b i j))), (pairImm K a b i j).left w = x := by
  let X2 := (ellOver K a b ⊗ ellOver K a b).left
  let x1 : (ellOver K a b).left := (fst (ellOver K a b) (ellOver K a b)).left x
  let x2 : (ellOver K a b).left := (snd (ellOver K a b) (ellOver K a b)).left x
  have hcover : ∀ z : (ellOver K a b).left, ∃ i : Bool, z ∈ (chartImm K a b i).left.opensRange := by
    intro z
    have htop : z ∈ Proj.basicOpen (grading K a b) (zS K a b) ⊔
        Proj.basicOpen (grading K a b) (yS K a b) := by
      rw [basicOpen_zS_sup_yS]; trivial
    rw [← opensRange_chartImmZ, ← opensRange_chartImmY] at htop
    rcases htop with hZ | hY
    · exact ⟨false, hZ⟩
    · exact ⟨true, hY⟩
  obtain ⟨i, hi⟩ := hcover x1
  obtain ⟨j, hj⟩ := hcover x2
  let pX : Spec (X2.residueField x) ⟶ X2 := X2.fromSpecResidueField x
  have hpX_pt : pX (IsLocalRing.closedPoint (X2.residueField x)) = x :=
    X2.fromSpecResidueField_apply x _
  have hsub1 : Set.range (pX ≫ (fst (ellOver K a b) (ellOver K a b)).left) ⊆
      Set.range (chartImm K a b i).left := by
    rintro _ ⟨s, rfl⟩
    have hs : s = IsLocalRing.closedPoint (X2.residueField x) :=
      Subsingleton.elim (α := PrimeSpectrum (X2.residueField x)) s _
    subst hs
    change (fst (ellOver K a b) (ellOver K a b)).left (pX _) ∈ _
    rw [hpX_pt]
    exact hi
  have hsub2 : Set.range (pX ≫ (snd (ellOver K a b) (ellOver K a b)).left) ⊆
      Set.range (chartImm K a b j).left := by
    rintro _ ⟨s, rfl⟩
    have hs : s = IsLocalRing.closedPoint (X2.residueField x) :=
      Subsingleton.elim (α := PrimeSpectrum (X2.residueField x)) s _
    subst hs
    change (snd (ellOver K a b) (ellOver K a b)).left (pX _) ∈ _
    rw [hpX_pt]
    exact hj
  let q1 : Spec (X2.residueField x) ⟶ Spec (.of (chartAlg K a b i)) :=
    IsOpenImmersion.lift (chartImm K a b i).left (pX ≫ (fst (ellOver K a b) (ellOver K a b)).left) hsub1
  let q2 : Spec (X2.residueField x) ⟶ Spec (.of (chartAlg K a b j)) :=
    IsOpenImmersion.lift (chartImm K a b j).left (pX ≫ (snd (ellOver K a b) (ellOver K a b)).left) hsub2
  have hq1 : q1 ≫ (chartImm K a b i).left = pX ≫ (fst (ellOver K a b) (ellOver K a b)).left :=
    IsOpenImmersion.lift_fac _ _ hsub1
  have hq2 : q2 ≫ (chartImm K a b j).left = pX ≫ (snd (ellOver K a b) (ellOver K a b)).left :=
    IsOpenImmersion.lift_fac _ _ hsub2
  have hcond : q1 ≫ (SAV.spec K (chartAlg K a b i)).hom = q2 ≫ (SAV.spec K (chartAlg K a b j)).hom := by
    rw [← (chartImm K a b i).w, ← (chartImm K a b j).w, ← Category.assoc, ← Category.assoc,
      hq1, hq2, Category.assoc, Category.assoc]
    exact congrArg (pX ≫ ·) (pullback.condition (f := (ellOver K a b).hom) (g := (ellOver K a b).hom))
  let q12 : Spec (X2.residueField x) ⟶
      pullback (SAV.spec K (chartAlg K a b i)).hom (SAV.spec K (chartAlg K a b j)).hom :=
    pullback.lift q1 q2 hcond
  let qP : Spec (X2.residueField x) ⟶ Spec (.of (pairAlg K a b i j)) :=
    q12 ≫ (pullbackSpecIso K (chartAlg K a b i) (chartAlg K a b j)).hom
  have hqP : qP ≫ (pairImm K a b i j).left = pX := by
    apply pullback.hom_ext
    · change qP ≫ (pairImm K a b i j).left ≫ (fst (ellOver K a b) (ellOver K a b)).left =
        pX ≫ (fst (ellOver K a b) (ellOver K a b)).left
      rw [← Over.comp_left, pairImm_fst, Over.comp_left, ← Category.assoc]
      change (q12 ≫ ((pullbackSpecIso K (chartAlg K a b i) (chartAlg K a b j)).hom ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))) ≫
          (chartImm K a b i).left = _
      rw [pullbackSpecIso_hom_fst]
      have h1 : q12 ≫ pullback.fst (SAV.spec K (chartAlg K a b i)).hom
          (SAV.spec K (chartAlg K a b j)).hom = q1 := pullback.lift_fst _ _ _
      exact (congrArg (· ≫ (chartImm K a b i).left) h1).trans hq1
    · change qP ≫ (pairImm K a b i j).left ≫ (snd (ellOver K a b) (ellOver K a b)).left =
        pX ≫ (snd (ellOver K a b) (ellOver K a b)).left
      rw [← Over.comp_left, pairImm_snd, Over.comp_left, ← Category.assoc]
      change (q12 ≫ ((pullbackSpecIso K (chartAlg K a b i) (chartAlg K a b j)).hom ≫
          Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)))) ≫
          (chartImm K a b j).left = _
      rw [pullbackSpecIso_hom_snd]
      have h2 : q12 ≫ pullback.snd (SAV.spec K (chartAlg K a b i)).hom
          (SAV.spec K (chartAlg K a b j)).hom = q2 := pullback.lift_snd _ _ _
      exact (congrArg (· ≫ (chartImm K a b j).left) h2).trans hq2
  refine ⟨i, j, qP (IsLocalRing.closedPoint (X2.residueField x)), ?_⟩
  have happ := congrArg (fun m : Spec (X2.residueField x) ⟶ X2 =>
    m (IsLocalRing.closedPoint (X2.residueField x))) hqP
  exact happ.trans hpX_pt

abbrev mulCover [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (ellOver K a b ⊗ ellOver K a b).left.OpenCover.{0} where
  I₀ := Bool × Bool × Bool × Bool
  X idx := Spec (.of (mulCoverChart K a b idx))
  f idx := mulCoverF K a b idx
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun idx => isOpenImmersion_mulCoverF K a b idx⟩
    obtain ⟨i, j, w, hw⟩ := exists_pairImm_preimage K a b x
    let Q := pairAlg K a b i j ⧸ w.asIdeal
    have : w.asIdeal.IsPrime := w.isPrime
    let L := FractionRing Q
    let φ : pairAlg K a b i j →ₐ[K] L :=
      (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K w.asIdeal)
    let P1 := ptEquiv K a b hΔ L (SAV.specMap φ ≫ pairImm K a b i j ≫ fst (ellOver K a b) (ellOver K a b))
    let P2 := ptEquiv K a b hΔ L (SAV.specMap φ ≫ pairImm K a b i j ≫ snd (ellOver K a b) (ellOver K a b))
    obtain ⟨law, chart, hne⟩ := bosma_complete a b hΔ P1 P2
    obtain ⟨s, hs, hX, hY, hZ⟩ := eval_pBl_scale K a b hΔ L i j law φ
    have hD_ne : φ (pDenom K a b i j law chart) ≠ 0 := by
      cases chart
      · change φ (pBlZ K a b i j law) ≠ 0
        rw [hZ]
        exact mul_ne_zero hs hne
      · change φ (pBlY K a b i j law) ≠ 0
        rw [hY]
        exact mul_ne_zero hs hne
    have hnotmem : pDenom K a b i j law chart ∉ w.asIdeal := by
      intro hmem
      apply hD_ne
      change algebraMap Q L (Ideal.Quotient.mk w.asIdeal (pDenom K a b i j law chart)) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem, map_zero]
    have hw_basic : w ∈ (Spec.map (CommRingCat.ofHom
        (algebraMap (pairAlg K a b i j) (mulCoverChart K a b (i, j, law, chart))))).opensRange := by
      change w ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (pairAlg K a b i j) (mulCoverChart K a b (i, j, law, chart))))
      rw [PrimeSpectrum.localization_away_comap_range
        (mulCoverChart K a b (i, j, law, chart)) (pDenom K a b i j law chart)]
      exact hnotmem
    obtain ⟨u, hu⟩ := hw_basic
    refine ⟨(i, j, law, chart), u, ?_⟩
    change (pairImm K a b i j).left (Spec.map (CommRingCat.ofHom
      (algebraMap (pairAlg K a b i j) (mulCoverChart K a b (i, j, law, chart)))) u) = x
    rw [hu, hw]

def mulAlgHomZ [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (i j law : Bool) :
    AZ K a b →ₐ[K] mulCoverChart K a b (i, j, law, false) := by
  let D := pDenom K a b i j law false
  let R := Localization.Away D
  let locMap : pairAlg K a b i j →ₐ[K] R := IsScalarTower.toAlgHom K (pairAlg K a b i j) R
  let invD : R := Localization.mk 1 ⟨D, Submonoid.mem_powers D⟩
  have hD_mul : locMap D * invD = 1 :=
    (loc_mul_mk D 1).trans (RingHom.map_one (algebraMap (pairAlg K a b i j) R))
  have hrel : (locMap (pBlY K a b i j law) * invD) ^ 2 =
      (locMap (pBlX K a b i j law) * invD) ^ 3 +
        algebraMap K R a * (locMap (pBlX K a b i j law) * invD) + algebraMap K R b := by
    have hcurve := congrArg locMap (pBl_curve_eq K a b hΔ i j law)
    simp only [map_sub, map_mul, map_pow, map_zero, AlgHom.commutes] at hcurve
    have hu : IsUnit (locMap D) := IsUnit.of_mul_eq_one invD hD_mul
    apply (hu.pow 3).mul_left_cancel
    have hZ_eq : locMap (pBlZ K a b i j law) = locMap D := rfl
    rw [hZ_eq] at hcurve
    linear_combination hcurve +
      (locMap (pBlY K a b i j law) ^ 2 * locMap D * (locMap D * invD + 1) -
        locMap (pBlX K a b i j law) ^ 3 * ((locMap D * invD) ^ 2 + locMap D * invD + 1) -
        algebraMap K R a * locMap (pBlX K a b i j law) * locMap D ^ 2) * hD_mul
  exact ptHomZ K a b (locMap (pBlX K a b i j law) * invD) (locMap (pBlY K a b i j law) * invD) hrel

def mulAlgHomY [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (i j law : Bool) :
    AY K a b →ₐ[K] mulCoverChart K a b (i, j, law, true) := by
  let D := pDenom K a b i j law true
  let R := Localization.Away D
  let locMap : pairAlg K a b i j →ₐ[K] R := IsScalarTower.toAlgHom K (pairAlg K a b i j) R
  let invD : R := Localization.mk 1 ⟨D, Submonoid.mem_powers D⟩
  have hD_mul : locMap D * invD = 1 :=
    (loc_mul_mk D 1).trans (RingHom.map_one (algebraMap (pairAlg K a b i j) R))
  have hrel : locMap (pBlZ K a b i j law) * invD =
      (locMap (pBlX K a b i j law) * invD) ^ 3 +
        algebraMap K R a * (locMap (pBlX K a b i j law) * invD) * (locMap (pBlZ K a b i j law) * invD) ^ 2 +
        algebraMap K R b * (locMap (pBlZ K a b i j law) * invD) ^ 3 := by
    have hcurve := congrArg locMap (pBl_curve_eq K a b hΔ i j law)
    simp only [map_sub, map_mul, map_pow, map_zero, AlgHom.commutes] at hcurve
    have hu : IsUnit (locMap D) := IsUnit.of_mul_eq_one invD hD_mul
    apply (hu.pow 3).mul_left_cancel
    have hY_eq : locMap (pBlY K a b i j law) = locMap D := rfl
    rw [hY_eq] at hcurve
    linear_combination hcurve +
      (locMap D ^ 2 * locMap (pBlZ K a b i j law) -
        (locMap (pBlX K a b i j law) ^ 3 +
          algebraMap K R a * locMap (pBlX K a b i j law) * locMap (pBlZ K a b i j law) ^ 2 +
          algebraMap K R b * locMap (pBlZ K a b i j law) ^ 3) *
        ((locMap D * invD) ^ 2 + locMap D * invD + 1)) * hD_mul
  exact ptHomY K a b (locMap (pBlX K a b i j law) * invD) (locMap (pBlZ K a b i j law) * invD) hrel

def mulLoc [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (idx : Bool × Bool × Bool × Bool) :
    Spec (.of (mulCoverChart K a b idx)) ⟶ (ellOver K a b).left :=
  match idx with
  | (i, j, law, false) => (SAV.specMap (mulAlgHomZ K a b hΔ i j law) ≫ chartImmZ K a b).left
  | (i, j, law, true) => (SAV.specMap (mulAlgHomY K a b hΔ i j law) ≫ chartImmY K a b).left

lemma mulLoc_w [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (idx : Bool × Bool × Bool × Bool) :
    mulLoc K a b hΔ idx ≫ (ellOver K a b).hom =
      mulCoverF K a b idx ≫ (ellOver K a b ⊗ ellOver K a b).hom := by
  rcases idx with ⟨i, j, law, chart⟩
  rw [mulCoverF_w]
  cases chart
  · exact (SAV.specMap (mulAlgHomZ K a b hΔ i j law) ≫ chartImmZ K a b).w
  · exact (SAV.specMap (mulAlgHomY K a b hΔ i j law) ≫ chartImmY K a b).w

private lemma mul_local_pt [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (idx : Bool × Bool × Bool × Bool)
    (q : Spec (.of L) ⟶ Spec (.of (mulCoverChart K a b idx)))
    (hqw : q ≫ mulCoverF K a b idx ≫ (ellOver K a b ⊗ ellOver K a b).hom = (SAV.spec K L).hom) :
    ptEquiv K a b hΔ L (Over.homMk (q ≫ mulLoc K a b hΔ idx) (by rw [Category.assoc, mulLoc_w, hqw])) =
      ptEquiv K a b hΔ L (Over.homMk (q ≫ mulCoverF K a b idx) (by rw [Category.assoc, hqw]) ≫
        fst (ellOver K a b) (ellOver K a b)) +
      ptEquiv K a b hΔ L (Over.homMk (q ≫ mulCoverF K a b idx) (by rw [Category.assoc, hqw]) ≫
        snd (ellOver K a b) (ellOver K a b)) := by
  rcases idx with ⟨i, j, law, chart⟩
  let qO : SAV.spec K L ⟶ SAV.spec K (mulCoverChart K a b (i, j, law, chart)) :=
    Over.homMk q (by rw [← mulCoverF_w, ← Category.assoc]; exact hqw)
  obtain ⟨ψ, hψ⟩ := algHom_of_spec_hom K qO
  have hq_eq : q = (SAV.specMap ψ).left := congrArg Over.Hom.left hψ
  let D := pDenom K a b i j law chart
  let locMap : pairAlg K a b i j →ₐ[K] Localization.Away D :=
    IsScalarTower.toAlgHom K (pairAlg K a b i j) (Localization.Away D)
  let invD : Localization.Away D := Localization.mk 1 ⟨D, Submonoid.mem_powers D⟩
  have hD_mul : locMap D * invD = 1 :=
    (loc_mul_mk D 1).trans (RingHom.map_one (algebraMap (pairAlg K a b i j) (Localization.Away D)))
  let φ : pairAlg K a b i j →ₐ[K] L := ψ.comp locMap
  have hφD_mul : φ D * ψ invD = 1 := by
    have h1 : ψ (locMap D) * ψ invD = 1 := by
      simpa only [map_mul, map_one] using congrArg ψ hD_mul
    exact h1
  have hφD_ne : φ D ≠ 0 := left_ne_zero_of_mul_eq_one hφD_mul
  have hψ_invD : ψ invD = (φ D)⁻¹ := eq_inv_of_mul_eq_one_right hφD_mul
  have hpair_eq : Over.homMk (q ≫ mulCoverF K a b (i, j, law, chart)) (by rw [Category.assoc, hqw]) =
      SAV.specMap φ ≫ pairImm K a b i j := by
    apply Over.OverMorphism.ext
    change q ≫ (SAV.specMap locMap).left ≫ (pairImm K a b i j).left =
      (SAV.specMap (ψ.comp locMap)).left ≫ (pairImm K a b i j).left
    rw [hq_eq, ← Category.assoc, ← Over.comp_left, ← specMap_comp]
  rw [hpair_eq]
  conv_rhs => rw [Category.assoc, Category.assoc]
  set P1 := ptEquiv K a b hΔ L (SAV.specMap φ ≫ pairImm K a b i j ≫ fst (ellOver K a b) (ellOver K a b))
  set P2 := ptEquiv K a b hΔ L (SAV.specMap φ ≫ pairImm K a b i j ≫ snd (ellOver K a b) (ellOver K a b))
  obtain ⟨s, hs, hX, hY, hZ⟩ := eval_pBl_scale K a b hΔ L i j law φ
  have hbos := bosma_eq_add a b hΔ law P1 P2
  dsimp only at hbos
  set X3 := blX law (algebraMap K L a) (algebraMap K L b)
    (homogRep P1).1 (homogRep P1).2.1 (homogRep P1).2.2
    (homogRep P2).1 (homogRep P2).2.1 (homogRep P2).2.2
  set Y3 := blY law (algebraMap K L a) (algebraMap K L b)
    (homogRep P1).1 (homogRep P1).2.1 (homogRep P1).2.2
    (homogRep P2).1 (homogRep P2).2.1 (homogRep P2).2.2
  set Z3 := blZ law (algebraMap K L a) (algebraMap K L b)
    (homogRep P1).1 (homogRep P1).2.1 (homogRep P1).2.2
    (homogRep P2).1 (homogRep P2).2.1 (homogRep P2).2.2
  cases chart with
  | false =>
    have hZ3_ne : Z3 ≠ 0 := by
      intro hz0
      apply hφD_ne
      change φ (pBlZ K a b i j law) = 0
      rw [hZ, hz0, mul_zero]
    obtain ⟨hns, hadd⟩ := hbos.2 hZ3_ne
    have heq_f : Over.homMk (q ≫ mulLoc K a b hΔ (i, j, law, false))
        (by rw [Category.assoc, mulLoc_w, hqw]) =
        SAV.specMap (ψ.comp (mulAlgHomZ K a b hΔ i j law)) ≫ chartImmZ K a b := by
      ext1
      change q ≫ (SAV.specMap (mulAlgHomZ K a b hΔ i j law)).left ≫ (chartImmZ K a b).left =
        (SAV.specMap (ψ.comp (mulAlgHomZ K a b hΔ i j law))).left ≫ (chartImmZ K a b).left
      rw [hq_eq, ← Category.assoc, ← Over.comp_left, ← specMap_comp]
    have hvalX : (ψ.comp (mulAlgHomZ K a b hΔ i j law)) (xZ K a b) = X3 / Z3 := by
      rw [AlgHom.comp_apply, mulAlgHomZ, ptHomZ_xZ, map_mul, hψ_invD]
      change φ (pBlX K a b i j law) * (φ (pBlZ K a b i j law))⁻¹ = X3 / Z3
      rw [hX, hZ, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm X3 s⁻¹,
        mul_inv_cancel_left₀ hs]
    have hvalY : (ψ.comp (mulAlgHomZ K a b hΔ i j law)) (yZ K a b) = Y3 / Z3 := by
      rw [AlgHom.comp_apply, mulAlgHomZ, ptHomZ_yZ, map_mul, hψ_invD]
      change φ (pBlY K a b i j law) * (φ (pBlZ K a b i j law))⁻¹ = Y3 / Z3
      rw [hY, hZ, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm Y3 s⁻¹,
        mul_inv_cancel_left₀ hs]
    have hrel_add : (Y3 / Z3) ^ 2 = (X3 / Z3) ^ 3 + algebraMap K L a * (X3 / Z3) + algebraMap K L b :=
      (shortCurve_baseChange_equation_iff K a b _ _).mp hns.1
    have hhom : ψ.comp (mulAlgHomZ K a b hΔ i j law) = ptHomZ K a b (X3 / Z3) (Y3 / Z3) hrel_add :=
      ptHomZ_ext K a b _ _ (hvalX.trans (ptHomZ_xZ K a b _ _ hrel_add).symm)
        (hvalY.trans (ptHomZ_yZ K a b _ _ hrel_add).symm)
    rw [heq_f, hhom]
    change ptEquiv K a b hΔ L (ptSome K a b (X3 / Z3) (Y3 / Z3) hrel_add) = P1 + P2
    rw [ptEquiv_ptSome, hadd]
  | true =>
    have hY3_ne : Y3 ≠ 0 := by
      intro hy0
      apply hφD_ne
      change φ (pBlY K a b i j law) = 0
      rw [hY, hy0, mul_zero]
    have heq_f : Over.homMk (q ≫ mulLoc K a b hΔ (i, j, law, true))
        (by rw [Category.assoc, mulLoc_w, hqw]) =
        SAV.specMap (ψ.comp (mulAlgHomY K a b hΔ i j law)) ≫ chartImmY K a b := by
      ext1
      change q ≫ (SAV.specMap (mulAlgHomY K a b hΔ i j law)).left ≫ (chartImmY K a b).left =
        (SAV.specMap (ψ.comp (mulAlgHomY K a b hΔ i j law))).left ≫ (chartImmY K a b).left
      rw [hq_eq, ← Category.assoc, ← Over.comp_left, ← specMap_comp]
    have hvalT : (ψ.comp (mulAlgHomY K a b hΔ i j law)) (tY K a b) = X3 / Y3 := by
      rw [AlgHom.comp_apply, mulAlgHomY, ptHomY_tY, map_mul, hψ_invD]
      change φ (pBlX K a b i j law) * (φ (pBlY K a b i j law))⁻¹ = X3 / Y3
      rw [hX, hY, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm X3 s⁻¹,
        mul_inv_cancel_left₀ hs]
    have hvalZ : (ψ.comp (mulAlgHomY K a b hΔ i j law)) (zY K a b) = Z3 / Y3 := by
      rw [AlgHom.comp_apply, mulAlgHomY, ptHomY_zY, map_mul, hψ_invD]
      change φ (pBlZ K a b i j law) * (φ (pBlY K a b i j law))⁻¹ = Z3 / Y3
      rw [hZ, hY, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm Z3 s⁻¹,
        mul_inv_cancel_left₀ hs]
    rw [heq_f]
    by_cases hZ3 : Z3 = 0
    · have hz0 : (ψ.comp (mulAlgHomY K a b hΔ i j law)) (zY K a b) = 0 := by
        rw [hvalZ, hZ3, zero_div]
      rw [ptEquiv_chartY_of_eq_zero K a b hΔ L _ hz0]
      exact ((hbos.1 hZ3).2 hY3_ne).symm
    · have hz_ne : (ψ.comp (mulAlgHomY K a b hΔ i j law)) (zY K a b) ≠ 0 := by
        rw [hvalZ]; exact div_ne_zero hZ3 hY3_ne
      obtain ⟨hns_y, hpt_y⟩ := ptEquiv_chartY_of_ne_zero K a b hΔ L _ hz_ne
      obtain ⟨hns_a, hadd⟩ := hbos.2 hZ3
      rw [hpt_y, hadd]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, hvalT, hvalZ]
      exact ⟨by field_simp [hY3_ne, hZ3], by field_simp [hY3_ne, hZ3]⟩

private lemma mulLoc_compat [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (idx1 idx2 : (mulCover K a b hΔ).I₀) :
    pullback.fst ((mulCover K a b hΔ).f idx1) ((mulCover K a b hΔ).f idx2) ≫ mulLoc K a b hΔ idx1 =
      pullback.snd ((mulCover K a b hΔ).f idx1) ((mulCover K a b hΔ).f idx2) ≫ mulLoc K a b hΔ idx2 := by
  have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
  have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
  have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
  have : LocallyOfFiniteType (ellOver K a b ⊗ ellOver K a b).hom :=
    locallyOfFiniteType_tensor K
  have : GeometricallyReduced (ellOver K a b ⊗ ellOver K a b).hom :=
    geometricallyReduced_tensor K
  let g12 : pullback (mulCoverF K a b idx1) (mulCoverF K a b idx2) ⟶
      (ellOver K a b ⊗ ellOver K a b).left :=
    pullback.fst (mulCoverF K a b idx1) (mulCoverF K a b idx2) ≫ mulCoverF K a b idx1
  have hg12_open : IsOpenImmersion g12 := IsOpenImmersion.comp _ _
  let P12 : Over (Spec (.of K)) := Over.mk (g12 ≫ (ellOver K a b ⊗ ellOver K a b).hom)
  have hg12_lft : LocallyOfFiniteType g12 := @locallyOfFiniteType_of_isOpenImmersion _ _ g12 hg12_open
  have : LocallyOfFiniteType P12.hom :=
    MorphismProperty.comp_mem @LocallyOfFiniteType g12 (ellOver K a b ⊗ ellOver K a b).hom
      hg12_lft (locallyOfFiniteType_tensor K)
  have : GeometricallyReduced P12.hom :=
    @geometricallyReduced_of_isOpenImmersion _ _ _ g12 hg12_open (ellOver K a b ⊗ ellOver K a b).hom inferInstance
  let m1 : P12 ⟶ ellOver K a b :=
    Over.homMk (pullback.fst (mulCoverF K a b idx1) (mulCoverF K a b idx2) ≫ mulLoc K a b hΔ idx1)
      (by rw [Category.assoc, mulLoc_w]; rfl)
  let m2 : P12 ⟶ ellOver K a b :=
    Over.homMk (pullback.snd (mulCoverF K a b idx1) (mulCoverF K a b idx2) ≫ mulLoc K a b hΔ idx2)
      (by rw [Category.assoc, mulLoc_w, ← Category.assoc, ← pullback.condition, Category.assoc]; rfl)
  suffices m1 = m2 from congrArg Over.Hom.left this
  apply ext_over_field K
  intro y
  apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
  have hy1 : (y.left ≫ pullback.fst (mulCoverF K a b idx1) (mulCoverF K a b idx2)) ≫
      mulCoverF K a b idx1 ≫ (ellOver K a b ⊗ ellOver K a b).hom =
      (SAV.spec K (AlgebraicClosure K)).hom := by
    rw [Category.assoc, ← Category.assoc (pullback.fst _ _)]
    exact y.w
  have hy2 : (y.left ≫ pullback.snd (mulCoverF K a b idx1) (mulCoverF K a b idx2)) ≫
      mulCoverF K a b idx2 ≫ (ellOver K a b ⊗ ellOver K a b).hom =
      (SAV.spec K (AlgebraicClosure K)).hom := by
    rw [Category.assoc, ← Category.assoc (pullback.snd _ _), ← pullback.condition,
      Category.assoc, ← Category.assoc y.left]
    exact hy1
  have hL := mul_local_pt K a b hΔ (AlgebraicClosure K) idx1
    (y.left ≫ pullback.fst (mulCoverF K a b idx1) (mulCoverF K a b idx2)) hy1
  have hR := mul_local_pt K a b hΔ (AlgebraicClosure K) idx2
    (y.left ≫ pullback.snd (mulCoverF K a b idx1) (mulCoverF K a b idx2)) hy2
  have hsame : (Over.homMk ((y.left ≫ pullback.fst (mulCoverF K a b idx1) (mulCoverF K a b idx2)) ≫
          mulCoverF K a b idx1) (by rw [Category.assoc, hy1]) :
        SAV.spec K (AlgebraicClosure K) ⟶ ellOver K a b ⊗ ellOver K a b) =
      Over.homMk ((y.left ≫ pullback.snd (mulCoverF K a b idx1) (mulCoverF K a b idx2)) ≫
          mulCoverF K a b idx2) (by rw [Category.assoc, hy2]) := by
    apply Over.OverMorphism.ext; simp only [Over.homMk_left, Category.assoc, pullback.condition]
  have hL' : y ≫ m1 = Over.homMk
      ((y.left ≫ pullback.fst (mulCoverF K a b idx1) (mulCoverF K a b idx2)) ≫ mulLoc K a b hΔ idx1)
      (by rw [Category.assoc, mulLoc_w, hy1]) := by ext1; simp [m1]
  have hR' : y ≫ m2 = Over.homMk
      ((y.left ≫ pullback.snd (mulCoverF K a b idx1) (mulCoverF K a b idx2)) ≫ mulLoc K a b hΔ idx2)
      (by rw [Category.assoc, mulLoc_w, hy2]) := by ext1; simp [m2]
  rw [hL', hR', hL, hR, hsame]

def ellMul [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ellOver K a b ⊗ ellOver K a b ⟶ ellOver K a b :=
  Over.homMk ((mulCover K a b hΔ).glueMorphisms (mulLoc K a b hΔ) (mulLoc_compat K a b hΔ)) (by
    apply (mulCover K a b hΔ).hom_ext
    intro idx
    rw [Scheme.Cover.ι_glueMorphisms_assoc, mulLoc_w])

lemma ptEquiv_ellMul [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (L : Type) [Field L] [Algebra K L] (p q : SAV.spec K L ⟶ ellOver K a b) :
    ptEquiv K a b hΔ L (lift p q ≫ ellMul K a b hΔ) =
      ptEquiv K a b hΔ L p + ptEquiv K a b hΔ L q := by
  let pq : SAV.spec K L ⟶ ellOver K a b ⊗ ellOver K a b := lift p q
  let qL : Spec (.of L) := IsLocalRing.closedPoint L
  obtain ⟨idx, u, hu⟩ := (mulCover K a b hΔ).exists_eq (pq.left qL)
  have hsub : Set.range pq.left ⊆ Set.range (mulCoverF K a b idx) := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum L) x qL]
    exact ⟨u, hu⟩
  let r : Spec (.of L) ⟶ Spec (.of (mulCoverChart K a b idx)) :=
    IsOpenImmersion.lift (mulCoverF K a b idx) pq.left hsub
  have hr : r ≫ mulCoverF K a b idx = pq.left := IsOpenImmersion.lift_fac _ _ hsub
  have hrw : r ≫ mulCoverF K a b idx ≫ (ellOver K a b ⊗ ellOver K a b).hom = (SAV.spec K L).hom := by
    rw [← Category.assoc, hr, pq.w]
  have h1 : pq = Over.homMk (r ≫ mulCoverF K a b idx) (by rw [Category.assoc, hrw]) := by
    apply Over.OverMorphism.ext; exact hr.symm
  have h2 : pq ≫ ellMul K a b hΔ =
      Over.homMk (r ≫ mulLoc K a b hΔ idx) (by rw [Category.assoc, mulLoc_w, hrw]) := by
    ext1
    change pq.left ≫ (ellMul K a b hΔ).left = r ≫ mulLoc K a b hΔ idx
    rw [← hr, Category.assoc]
    congr 1
    exact (mulCover K a b hΔ).ι_glueMorphisms (mulLoc K a b hΔ) (mulLoc_compat K a b hΔ) idx
  have hfst : Over.homMk (r ≫ mulCoverF K a b idx) (by rw [Category.assoc, hrw]) ≫
      fst (ellOver K a b) (ellOver K a b) = p := by
    rw [← h1]; exact lift_fst p q
  have hsnd : Over.homMk (r ≫ mulCoverF K a b idx) (by rw [Category.assoc, hrw]) ≫
      snd (ellOver K a b) (ellOver K a b) = q := by
    rw [← h1]; exact lift_snd p q
  change ptEquiv K a b hΔ L (pq ≫ ellMul K a b hΔ) = _
  rw [h2, mul_local_pt K a b hΔ L idx r hrw, hfst, hsnd]

/-! ### Group Object Structure, `shortAbVar`, and Galois Representation Isomorphism -/

abbrev ellGrpObj [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    GrpObj (ellOver K a b) where
  one := ellOne K a b
  mul := ellMul K a b hΔ
  inv := ellInv K a b hΔ
  one_mul := by
    have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
    have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
    have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
    have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of K)))).hom := locallyOfFiniteType_unit K
    have : GeometricallyReduced (𝟙_ (Over (Spec (.of K)))).hom := geometricallyReduced_unit K
    have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of K))) ⊗ ellOver K a b).hom :=
      locallyOfFiniteType_tensor K
    have : GeometricallyReduced (𝟙_ (Over (Spec (.of K))) ⊗ ellOver K a b).hom :=
      geometricallyReduced_tensor K
    apply ext_over_field K
    intro y
    apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
    have hy : y ≫ (ellOne K a b ▷ ellOver K a b) =
        lift (toUnit (SAV.spec K (AlgebraicClosure K)) ≫ ellOne K a b)
          (y ≫ snd (𝟙_ (Over (Spec (.of K)))) (ellOver K a b)) := by
      apply hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst,
          toUnit_unique (y ≫ fst _ _) (toUnit _)]
      · simp
    rw [← Category.assoc, hy, ptEquiv_ellMul, ptEquiv_ellOne]
    have hlam : y ≫ (λ_ (ellOver K a b)).hom =
        y ≫ snd (𝟙_ (Over (Spec (.of K)))) (ellOver K a b) := by
      rw [CartesianMonoidalCategory.leftUnitor_hom]
    rw [hlam]
    exact zero_add _
  mul_one := by
    have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
    have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
    have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
    have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of K)))).hom := locallyOfFiniteType_unit K
    have : GeometricallyReduced (𝟙_ (Over (Spec (.of K)))).hom := geometricallyReduced_unit K
    have : LocallyOfFiniteType (ellOver K a b ⊗ 𝟙_ (Over (Spec (.of K)))).hom :=
      locallyOfFiniteType_tensor K
    have : GeometricallyReduced (ellOver K a b ⊗ 𝟙_ (Over (Spec (.of K)))).hom :=
      geometricallyReduced_tensor K
    apply ext_over_field K
    intro y
    apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
    have hy : y ≫ (ellOver K a b ◁ ellOne K a b) =
        lift (y ≫ fst (ellOver K a b) (𝟙_ (Over (Spec (.of K)))))
          (toUnit (SAV.spec K (AlgebraicClosure K)) ≫ ellOne K a b) := by
      apply hom_ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd,
          toUnit_unique (y ≫ snd _ _) (toUnit _)]
    rw [← Category.assoc, hy, ptEquiv_ellMul, ptEquiv_ellOne]
    have hrho : y ≫ (ρ_ (ellOver K a b)).hom =
        y ≫ fst (ellOver K a b) (𝟙_ (Over (Spec (.of K)))) := by
      rw [CartesianMonoidalCategory.rightUnitor_hom]
    rw [hrho]
    exact add_zero _
  mul_assoc := by
    have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
    have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
    have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
    have : LocallyOfFiniteType (ellOver K a b ⊗ ellOver K a b).hom :=
      locallyOfFiniteType_tensor K
    have : GeometricallyReduced (ellOver K a b ⊗ ellOver K a b).hom :=
      geometricallyReduced_tensor K
    have : LocallyOfFiniteType ((ellOver K a b ⊗ ellOver K a b) ⊗ ellOver K a b).hom :=
      locallyOfFiniteType_tensor K
    have : GeometricallyReduced ((ellOver K a b ⊗ ellOver K a b) ⊗ ellOver K a b).hom :=
      geometricallyReduced_tensor K
    apply ext_over_field K
    intro y
    apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
    let p1 := y ≫ fst _ _ ≫ fst _ _
    let p2 := y ≫ fst _ _ ≫ snd _ _
    let p3 := y ≫ snd _ _
    have hL : y ≫ (ellMul K a b hΔ ▷ ellOver K a b) ≫ ellMul K a b hΔ =
        lift (lift p1 p2 ≫ ellMul K a b hΔ) p3 ≫ ellMul K a b hΔ := by
      rw [← Category.assoc]
      congr 1
      apply hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst]
        congr 1
        apply hom_ext <;> simp [p1, p2]
      · simp [p3]
    have hR : y ≫ (α_ (ellOver K a b) (ellOver K a b) (ellOver K a b)).hom ≫
        (ellOver K a b ◁ ellMul K a b hΔ) ≫ ellMul K a b hΔ =
        lift p1 (lift p2 p3 ≫ ellMul K a b hΔ) ≫ ellMul K a b hΔ := by
      have h1 : (y ≫ (α_ (ellOver K a b) (ellOver K a b) (ellOver K a b)).hom) ≫
          (ellOver K a b ◁ ellMul K a b hΔ) =
          lift p1 (lift p2 p3 ≫ ellMul K a b hΔ) := by
        apply hom_ext
        · simp [p1]
        · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd]
          congr 1
          apply hom_ext <;> simp [p2, p3]
      rw [← Category.assoc, ← Category.assoc, h1]
    rw [hL, hR, ptEquiv_ellMul, ptEquiv_ellMul, ptEquiv_ellMul, ptEquiv_ellMul]
    abel
  left_inv := by
    have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
    have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
    have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
    apply ext_over_field K
    intro y
    apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
    have hL : y ≫ lift (ellInv K a b hΔ) (𝟙 (ellOver K a b)) ≫ ellMul K a b hΔ =
        lift (y ≫ ellInv K a b hΔ) y ≫ ellMul K a b hΔ := by
      rw [← Category.assoc]
      congr 1
      apply hom_ext <;> simp
    have hR : y ≫ toUnit (ellOver K a b) ≫ ellOne K a b =
        toUnit (SAV.spec K (AlgebraicClosure K)) ≫ ellOne K a b := by
      rw [← Category.assoc, toUnit_unique (y ≫ toUnit _) (toUnit _)]
    rw [hL, hR, ptEquiv_ellMul, ptEquiv_ellInv, ptEquiv_ellOne]
    exact neg_add_cancel _
  right_inv := by
    have : LocallyOfFiniteType (ellOver K a b).hom := locallyOfFiniteType_ellOver K a b
    have : IsSeparated (ellOver K a b).hom := isSeparated_ellOver K a b
    have : GeometricallyReduced (ellOver K a b).hom := geometricallyReduced_ellOver K a b
    apply ext_over_field K
    intro y
    apply (ptEquiv K a b hΔ (AlgebraicClosure K)).injective
    have hL : y ≫ lift (𝟙 (ellOver K a b)) (ellInv K a b hΔ) ≫ ellMul K a b hΔ =
        lift y (y ≫ ellInv K a b hΔ) ≫ ellMul K a b hΔ := by
      rw [← Category.assoc]
      congr 1
      apply hom_ext <;> simp
    have hR : y ≫ toUnit (ellOver K a b) ≫ ellOne K a b =
        toUnit (SAV.spec K (AlgebraicClosure K)) ≫ ellOne K a b := by
      rw [← Category.assoc, toUnit_unique (y ≫ toUnit _) (toUnit _)]
    rw [hL, hR, ptEquiv_ellMul, ptEquiv_ellInv, ptEquiv_ellOne]
    exact add_neg_cancel _

def shortAbVar [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : SAV.AbVar K where
  sch := ellOver K a b
  proper := ellOver_isProper K a b
  integral := ellOver_geometricallyIntegral K a b
  group := ellGrpObj K a b hΔ

def geoRep_iso_shortAbVar [CharZero K] (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    geoRep K (shortCurve K a b) ≅ (shortAbVar K a b hΔ).galoisRepresentation := by
  let A := shortAbVar K a b hΔ
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  let eqv := ptEquiv K a b hΔ (AlgebraicClosure K)
  let e0 : ((shortCurve K a b).baseChange (AlgebraicClosure K)).Point ≃+
      A.Point (AlgebraicClosure K) :=
    { toFun := fun P => Additive.ofMul (eqv.symm P)
      invFun := fun Q => eqv (Additive.toMul Q)
      left_inv := fun P => eqv.apply_symm_apply P
      right_inv := fun Q => congrArg Additive.ofMul (eqv.symm_apply_apply (Additive.toMul Q))
      map_add' := fun P Q => by
        apply congrArg Additive.ofMul
        apply eqv.injective
        rw [eqv.apply_symm_apply]
        change P + Q = eqv (lift (eqv.symm P) (eqv.symm Q) ≫ ellMul K a b hΔ)
        rw [ptEquiv_ellMul, eqv.apply_symm_apply, eqv.apply_symm_apply] }
  have heq_hom : ∀ (σ : Field.absoluteGaloisGroup K)
      (P : ((shortCurve K a b).baseChange (AlgebraicClosure K)).Point),
      e0 (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) = A.map σ.toAlgHom (e0 P) := by
    intro σ P
    change Additive.ofMul (eqv.symm (WeierstrassCurve.Affine.Point.map σ.toAlgHom P)) =
      Additive.ofMul (SAV.specMap σ.toAlgHom ≫ eqv.symm P)
    apply congrArg Additive.ofMul
    apply eqv.injective
    rw [eqv.apply_symm_apply, ptEquiv_natural, eqv.apply_symm_apply]
  letI : TopologicalSpace ((shortCurve K a b).baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology ((shortCurve K a b).baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  letI : TopologicalSpace (A.Point (AlgebraicClosure K)) := ⊥
  letI : DiscreteTopology (A.Point (AlgebraicClosure K)) := ⟨rfl⟩
  let fHom : geoRep K (shortCurve K a b) ⟶ A.galoisRepresentation :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := e0.toAddMonoidHom.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ => by
          ext P
          exact heq_hom σ P }
  let gHom : A.galoisRepresentation ⟶ geoRep K (shortCurve K a b) :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := e0.symm.toAddMonoidHom.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ => by
          ext Q
          apply e0.injective
          change e0 (e0.symm (A.map σ.toAlgHom Q)) =
            e0 (WeierstrassCurve.Affine.Point.map σ.toAlgHom (e0.symm Q))
          rw [e0.apply_symm_apply, heq_hom, e0.apply_symm_apply] }
  exact
    { hom := fHom
      inv := gHom
      hom_inv_id := by
        ext P
        exact e0.symm_apply_apply P
      inv_hom_id := by
        ext Q
        exact e0.apply_symm_apply Q }

end EllipticGroup

end Conjectures.Bsd.PatchShaAvToNumberFieldProof
