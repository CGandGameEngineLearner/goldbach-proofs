import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureDelta
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSMkAffine
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRetMod
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Finite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.Module
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.GeometricFrobenius
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebra
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebraAdjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.ExchangeMate
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.LowerStarComp
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.IsoAlgebraComp

private noncomputable abbrev gouGuard_AstraTraceRationalRetract_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraShiftV
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (r : ℕ)
set_option maxHeartbeats 2000000 in
def stdIso : aff k (Fin r) ≅ AffineSpace (ULift.{0} (Fin r)) (Spec (.of k)) :=
  Scheme.Spec.mapIso (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{0} (Fin r) ≃ Fin r)).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ULift.{0} (Fin r)) (.of k)).symm
set_option maxHeartbeats 2000000 in
lemma stdCart :
    IsPullback (stdIso k r).hom (aC k (Fin r))
      (AffineSpace (ULift.{0} (Fin r)) (Spec (.of k)) ↘ Spec (.of k)) (𝟙 _) := by
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Category.comp_id]
  unfold stdIso
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, AffineSpace.SpecIso_inv_over]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (ULift.down : ULift.{0} (Fin r) → Fin r)).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext; simp
variable [IsAlgClosed k]
set_option maxHeartbeats 2000000 in
theorem shiftV (hn : (2:k) ≠ 0) (M : A₂.{0}) :
    Nonempty (R(aC k (Fin r))_![A₂.{0}].obj
      ((sing Λ₂.{0} _).obj (CF Λ₂.{0} _ M)) ≅
      (DerivedCategory.singleFunctor _ (2*(r:ℤ))).obj (CF Λ₂.{0} (Spec (.of k)) M)) := by
  let Y := Spec (.of k)
  let p := AffineSpace (ULift.{0} (Fin r)) Y ↘ Y
  let f := aC k (Fin r)
  let z := (stdIso k r).hom
  let A := A₂.{0}
  let D := (sing Λ₂.{0} Y).obj (CF Λ₂.{0} Y M)
  obtain ⟨u⟩ := wave3_affineSpace_relative_shift_mod2 k hn (𝟙 Y) r
  let sq := stdCart k r
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ₂.{0} sq
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap Λ₂.{0} sq)).app (L((p)^*[A]).obj D)
  let d := 2*(r:ℤ)
  let v : R(p)_![A].obj (L((p)^*[A]).obj D) ≅
      (DerivedCategory.singleFunctor _ d).obj (CF Λ₂.{0} Y M) :=
    u.app D ≪≫ ((DerivedCategory.singleFunctors _).shiftIso (-d) d 0 (by omega)).app _
  refine ⟨(R(f)_![A].mapIso
    (L((z)^*[A]).mapIso (pullCF Λ₂.{0} p M) ≪≫ pullCF Λ₂.{0} z M)).symm ≪≫
    e.symm ≪≫ L((𝟙 Y)^*[A]).mapIso v ≪≫
    (leftDerivedUpperStarIsoMapDerivedCategory A (𝟙 Y)).app _ ≪≫
    (((𝟙 Y)^*[A]).mapDerivedCategorySingleFunctor d).app _ ≪≫
    (DerivedCategory.singleFunctor _ d).mapIso ((constantSheafCompUpperStarIso Λ₂.{0} (𝟙 Y)).app M)⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraEdgeV
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r : ℕ)
    (K : DerivedCategory (Sheaf (aff k (Fin r)).smallEtaleTopology A₂.{0}))
    (hn : (2:k) ≠ 0)
include hn in
set_option maxHeartbeats 2000000 in
theorem edgeV (q : ℤ)
    (hc : ∀ j : ℤ, q ≤ j → Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ j).obj K)) :
    Nonempty ((DerivedCategory.homologyFunctor _ (q + 2*(r:ℤ))).obj
      (R(aC k (Fin r))_![A₂.{0}].obj K) ≅
        (origin k r)^*[A₂.{0}].obj ((DerivedCategory.homologyFunctor _ q).obj K)) := by
  let R := R(aC k (Fin r))_![A₂.{0}]
  have h := AstraEdge.edge R (2*(r:ℤ)) (geV k r Λ₂.{0}) (leV k r Λ₂.{0}) K q
  have hs (j : ℤ) (hj : q ≤ j) :
      Nonempty (R.obj ((sing Λ₂.{0} _).obj ((DerivedCategory.homologyFunctor _ j).obj K)) ≅
        (DerivedCategory.singleFunctor _ (2*(r:ℤ))).obj
          ((origin k r)^*[A₂.{0}].obj ((DerivedCategory.homologyFunctor _ j).obj K))) := by
    obtain ⟨M,⟨e⟩⟩ := (hc j hj).mem_essImage
    obtain ⟨u⟩ := shiftV k r hn M
    exact ⟨R.mapIso ((sing Λ₂.{0} _).mapIso e.symm) ≪≫ u ≪≫
      (DerivedCategory.singleFunctor _ _).mapIso
        (((constantSheafCompUpperStarIso Λ₂.{0} (origin k r)).app M).symm ≪≫
          (origin k r)^*[A₂.{0}].mapIso e)⟩
  have hac : ∀ j : ℤ, q < j → ∀ p : ℤ, p < 2*(r:ℤ) →
      IsZero ((DerivedCategory.homologyFunctor _ p).obj
        (R.obj ((sing Λ₂.{0} _).obj ((DerivedCategory.homologyFunctor _ j).obj K)))) := by
    intro j hj p hp
    obtain ⟨u⟩ := hs j hj.le
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ p).mapIso u)
    exact DerivedCategory.isZero_of_isGE _ (2*(r:ℤ)) p hp
  obtain ⟨e⟩ := h hac
  obtain ⟨u⟩ := hs q le_rfl
  exact ⟨e ≪≫ (DerivedCategory.homologyFunctor _ _).mapIso u ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ _).app _⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraU
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial AstraGWX AstraIncJ
namespace AstraHermite
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1400000 in
theorem memW (y : Spec (.of Ω) ⟶ aff k (Fin L ⊕ Fin r)) (p : Spec (.of Ω)) :
    y p ∈ W (L,r) a b D hs hb hdeg hD ↔
    badRootsFinset (L,r) a b D hs (Scheme.Spec.preimage y).unop.hom = ∅ := by
  let q := qbar_gwx_j (L,r) a b D hs 1
  let j := jI_gwx_j (L,r) a b D hs 1
  have : IsFinite q := isFinite_qbar_gwx_j (L,r) a b D hs 1 hb hdeg hD
  let e := realGWX_I1_geometricFiber_equiv_badRoots (L,r) a b D hs hb hdeg hD y
  change y p ∉ Set.range q ↔ _
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨t,ht⟩ := e.symm ⟨z,hz⟩
    exact h ⟨j (t p), congrArg (fun g : _ ⟶ aff k (Fin L ⊕ Fin r) => g p) ht⟩
  · intro h hp
    have hh : p ∈ Set.range (pullback.snd q y) := by rw [Scheme.Pullback.range_snd]; exact hp
    obtain ⟨w,-⟩ := hh
    have : Nonempty (pullback q y : Scheme) := ⟨w⟩
    obtain ⟨u,hu⟩ := (pullback.snd q y).exists_comp_eq_id_of_isAlgClosed
    have hu' : (u ≫ pullback.fst q y ≫ inv j) ≫ j ≫ q = y := by
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, pullback.condition, ← Category.assoc, hu, Category.id_comp]
    obtain ⟨z,hz⟩ := e ⟨_,hu'⟩
    rw [h] at hz
    exact Finset.notMem_empty _ hz

set_option maxHeartbeats 1400000 in
theorem memU (f : MvPolynomial (Fin L) k →+* Ω) (p : Spec (.of Ω)) :
    Spec.map (CommRingCat.ofHom f) p ∈
      (zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD) ↔
    GouGWXOnePointRealJ.badRootsFinset L a b D hs f = ∅ := by
  let y := Spec.map (CommRingCat.ofHom f) ≫ zeroMap k L r
  have eq : (Scheme.Spec.preimage y).unop.hom = AstraIncZero.slice L r f := by
    unfold y zeroMap
    rw [← Spec.map_comp]
    erw [Scheme.Spec.preimage_map]
    apply MvPolynomial.ringHom_ext <;> intro i
    · simp [AstraIncZero.slice]
    · cases i <;> simp [AstraIncZero.slice]
  change y p ∈ W (L,r) a b D hs hb hdeg hD ↔ _
  rw [memW L r a b D hs hb hdeg hD y p, eq,
    AstraIncZero.slice_finset L r a b D hs f hb hdeg hD]

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraStd
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWU
section
section
open scoped ZeroObject AlgebraicGeometry.Etale CategoryTheory.MonoidalCategory CategoryTheory.Functor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1800000 in
instance compactTotal : HasCompactification (pV k L r ≫ aC k (Fin r)) := by
  have := ftV k L r
  have := ftC k (Fin r)
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1800000 in
theorem mod2WU (hK : 2*(K+2) ≤ L)
    (hn : (2 : k) ≠ 0)
    (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ) ≤ q) :
    let O := W (L,r) a b D hs hb hdeg hD
    Nonempty ((astraH A₂.{0} (pV k L r ≫ aC k (Fin r)) (q + 2*(r:ℤ))).obj
      ((O.ι)_!open[A₂.{0}].obj (𝟙_ _)) ≅
    (astraH A₂.{0} (aC k (Fin L)) q).obj
      (((zeroMap k L r ⁻¹ᵁ O).ι)_!open[A₂.{0}].obj (𝟙_ _))) := by
  intro O
  let F := (O.ι)_!open[A₂.{0}].obj (𝟙_ _)
  let M := (sing Λ₂.{0} _).obj F
  let T := R(pV k L r)_![A₂.{0}].obj M
  obtain ⟨e⟩ := edgeV k r T hn q (fun j hj => realW k L r K a b D hs hb hdeg hD hK hn hcop j (by omega))
  obtain ⟨c⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ₂.{0} (pV k L r) (aC k (Fin r))
  exact ⟨(DerivedCategory.homologyFunctor _ (q+2*(r:ℤ))).mapIso (c.app M) ≪≫ e ≪≫
    zeroIdentification k L r O q⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHc
section
section
open scoped ZeroObject AlgebraicGeometry.Etale CategoryTheory.MonoidalCategory CategoryTheory.Functor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1800000 in
def pointHc {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f]
    (q : ℤ) (M : Sheaf X.smallEtaleTopology A₂.{0}) :
    H_c(f)[A₂.{0}](q).obj ((sing Λ₂.{0} X).obj M) ≅
      (Sheaf.Γ (Spec (.of k)).smallEtaleTopology A₂.{0}).obj
        ((astraH A₂.{0} f q).obj M) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let G := Sheaf.Γ J A₂.{0}
  let E := (constantSheaf J A₂.{0}).asEquivalence
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso
    (E.toAdjunction.rightAdjointUniq (constantSheafΓAdj J A₂.{0}))
  let T := R(f)_![A₂.{0}].obj ((sing Λ₂.{0} X).obj M)
  exact (DerivedCategory.homologyFunctor _ q).mapIso ((Functor.rightDerivedFunctorIsoMapDerivedCategory G).app T) ≪≫
    ((G.mapDerivedCategoryHomologyFunctorIso q).app T).symm
set_option maxHeartbeats 1800000 in
theorem mod2HcWU (hK : 2*(K+2) ≤ L)
    (hn : (2 : k) ≠ 0)
    (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ) ≤ q) :
    let O := W (L,r) a b D hs hb hdeg hD
    Nonempty (H_c(pV k L r ≫ aC k (Fin r))[A₂.{0}](q + 2*(r:ℤ)).obj
      ((sing Λ₂.{0} _).obj ((O.ι)_!open[A₂.{0}].obj (𝟙_ _))) ≅
    H_c(aC k (Fin L))[A₂.{0}](q).obj
      ((sing Λ₂.{0} _).obj (((zeroMap k L r ⁻¹ᵁ O).ι)_!open[A₂.{0}].obj (𝟙_ _)))) := by
  intro O
  obtain ⟨e⟩ := mod2WU k L r K a b D hs hb hdeg hD hK hn hcop q hq
  exact ⟨pointHc k _ _ _ ≪≫ (Sheaf.Γ (Spec (.of k)).smallEtaleTopology A₂.{0}).mapIso e ≪≫
     (pointHc k _ _ _).symm⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDisc
section
section
open CategoryTheory AlgebraicGeometry
open AstraGWX Polynomial AstraIncJ AstraIncD1 AstraHermite
namespace AstraK2
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
set_option maxHeartbeats 1600000 in
abbrev Coord := MvPolynomial (Fin L ⊕ Fin r) k
set_option maxHeartbeats 1600000 in
def mon (i : Fin s) : (Coord (k:=k) L r)[X] :=
  Polynomial.C (MvPolynomial.C (b i).leadingCoeff⁻¹) * FpolyBase (L,r) a b i
set_option maxHeartbeats 1600000 in
def fac (i : Fin s) : Coord (k:=k) L r :=
  let f := mon L r a b i
  let g := GpolyBase (L,r) a b i
  resultant f g f.natDegree g.natDegree
set_option maxHeartbeats 1600000 in
def disc : Coord (k:=k) L r := ∏ i, fac L r a b i
include hb hdeg in
set_option maxHeartbeats 1600000 in
theorem factor (φ : Coord (k:=k) L r →+* Ω) (i : Fin s) :
    φ (fac L r a b i) = (((mon L r a b i).map φ).roots.map
       ((GpolyBase (L,r) a b i).map φ).eval).prod := by
  have hm : (mon L r a b i).Monic := monic_scale_FpolyBase (L,r) a b i (hb i) (hdeg i)
  unfold fac
  dsimp only
  rw [← resultant_map_map,← hm.natDegree_map φ,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hm.map φ).leadingCoeff,one_pow,one_mul]
include hb hdeg hD in
set_option maxHeartbeats 1600000 in
theorem nonzero [DecidableEq Ω] (y : sp Ω ⟶ aff k (Fin L ⊕ Fin r)) (p : sp Ω)
    (hy : y p ∈ W (L,r) a b D hs hb hdeg hD) :
    ev y (disc L r a b) ≠ 0 := by
  have h := (memW L r a b D hs hb hdeg hD y p).mp hy
  unfold disc
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [factor L r a b hb hdeg]
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨t,ht,hg⟩ := Multiset.mem_map.mp e
  have hm : (mon L r a b i).Monic := monic_scale_FpolyBase (L,r) a b i (hb i) (hdeg i)
  have hf := (Polynomial.mem_roots (hm.map (ev y)).ne_zero).mp ht
  rw [IsRoot.def,mon,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C] at hf
  have hn : ev y (MvPolynomial.C (b i).leadingCoeff⁻¹) ≠ 0 :=
    (gouGuard_AstraTraceRationalRetract_map_ne_zero (ev y |>.comp MvPolynomial.C)).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hb i)))
  have bad := (mem_badRootsFinset (L,r) a b D hs (ev y) hb hdeg hD t).mpr
    (Or.inl ⟨i,(mul_eq_zero.mp hf).resolve_left hn,hg⟩)
  exact Finset.notMem_empty t (h ▸ bad)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRelativeAmp
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraHermite
namespace AstraGWX
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y : Scheme}
    (f : X ⟶ Y) [HasCompactification f] (r : ℕ)

set_option maxHeartbeats 1300000 in
abbrev geomK (t : Y) := AlgebraicClosure (Y.residueField t)
set_option maxHeartbeats 1300000 in
def affineFibers (f : X ⟶ Y) (r : ℕ) := ∀ t : Y,
    ∃ g : aff (geomK t) (Fin r) ⟶ X, IsPullback g (aC (geomK t) (Fin r)) f (Y.algClosurePoint t)
set_option maxHeartbeats 1300000 in
theorem relativeAmp (hf : affineFibers f r) (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    let K := R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj F)
    K.IsGE 0 ∧ K.IsLE (2*(r:ℤ)) := by
  constructor
  · let c := HasCompactification.compactification f
    let K := (sing Λ X).obj F
    have : (D((c.i)_!open[(ModuleCat.{1} Λ)]).obj K).IsGE 0 :=
      ((c.i)_!open[(ModuleCat.{1} Λ)]).isGE_mapDerivedCategory_obj K 0
    exact isGE_rightDerivedLowerStar_obj Λ c.g _ 0
  · rw [DerivedCategory.isLE_iff]
    intro q hq
    refine isZero_of_forall_isZero_upperStar_algClosurePoint Λ _ fun t => ?_
    obtain ⟨g,e⟩ := hf t
    obtain ⟨i⟩ := fiberObj Λ e F q
    let K := (sing Λ _).obj ((g)^*[(ModuleCat.{1} Λ)].obj F)
    have := leV (geomK t) r Λ K 0 (by infer_instance)
    exact IsZero.of_iso (DerivedCategory.isZero_of_isLE
      (R(aC (geomK t) (Fin r))_![(ModuleCat.{1} Λ)].obj K) (0+2*(r:ℤ)) q (by omega)) i

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBranchedFiber
section
section
open CategoryTheory AlgebraicGeometry AstraGWX
namespace AstraK2
noncomputable section

variable {R K : Type} [CommRing R] [Field K] (d : R) (y : sp K ⟶ sp R)
set_option maxHeartbeats 950000 in
abbrev gf := Scheme.Hom.GeometricFiber (sm (ι d)) y
set_option maxHeartbeats 950000 in
lemma gf_over (u : gf d y) : (ev u.1).comp (ι d) = ev y := by
  apply inj
  rw [sm_comp,sm_ev,sm_ev,u.2]
set_option maxHeartbeats 950000 in
lemma gf_ne [IsAlgClosed K] : Nonempty (gf d y) := by
  obtain ⟨f,h⟩ := exist d (ev y)
  exact ⟨⟨sm f,by rw [← sm_comp,h,sm_ev]⟩⟩
set_option maxHeartbeats 950000 in
lemma gf_trans (u v : gf d y) : v = u ∨ v.1 = u.1 ≫ sm (τ d) := by
  rcases trans d (ev y) _ _ (gf_over d y u) (gf_over d y v) with h|h
  · exact Or.inl (Subtype.ext ((sm_ev _).symm.trans ((congrArg sm h).trans (sm_ev _))))
  · right
    have e := congrArg sm h
    rw [sm_comp,sm_ev,sm_ev] at e
    exact e
set_option maxHeartbeats 950000 in
lemma gf_free (hn : (2:K) ≠ 0) (hd : ev y d ≠ 0) (u : gf d y) : u.1 ≠ u.1 ≫ sm (τ d) := by
  intro e
  apply free d _ hn hd _ (gf_over d y u)
  apply inj
  rw [sm_comp,sm_ev,← e]
set_option maxHeartbeats 950000 in
lemma repeated (hd : ev y d = 0) : Subsingleton (gf d y) := by
  have hz (u : gf d y) : ev u.1 (x d) = 0 :=
    sq_eq_zero_iff.mp ((valSq d _ _ (gf_over d y u)).trans hd)
  constructor
  intro u v
  have h : ev u.1 = ev v.1 := AdjoinRoot.ringHom_ext ((gf_over d y u).trans (gf_over d y v).symm)
    ((hz u).trans (hz v).symm)
  exact Subtype.ext ((sm_ev _).symm.trans ((congrArg sm h).trans (sm_ev _)))
set_option maxHeartbeats 950000 in
lemma vanishing (t : sp R) : ev ((sp R).algClosurePoint t) d = 0 ↔
    d ∈ (t : PrimeSpectrum R).asIdeal := by
  let x := (sp R).algClosurePoint t
  let p : PrimeSpectrum (geomK t) := IsLocalRing.closedPoint _
  have hx : sm (ev x) p = t := by rw [sm_ev];exact (sp R).algClosurePoint_base t p
  have h : d ∈ (t : PrimeSpectrum R).asIdeal ↔ ev x d ∈ p.asIdeal := by
    exact iff_of_eq (congrArg (fun z : PrimeSpectrum R => d ∈ z.asIdeal) hx.symm)
  refine Iff.trans ?_ h.symm
  constructor
  · intro e
    change ev x d = 0 at e
    rw [e];exact p.asIdeal.zero_mem
  · intro ht
    by_contra hn
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht (isUnit_iff_ne_zero.mpr hn))




end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceEtale
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AdjoinRoot Polynomial
namespace AstraK2
noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
set_option maxHeartbeats 1200000 in
def pushRoot (d : R) (f : R →+* S) : B d →+* B (f d) :=
  AdjoinRoot.lift (f:=pol d) ((ι (f d)).comp f) (x (f d)) (by
    simp only [pol,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,RingHom.comp_apply]
    exact sub_eq_zero.mpr (sq (f d)))
set_option maxHeartbeats 1200000 in
lemma pushι (d : R) (f : R →+* S) : (pushRoot d f).comp (ι d) = (ι (f d)).comp f :=
  lift_comp_of _
set_option maxHeartbeats 1200000 in
lemma pushx (d : R) (f : R →+* S) : pushRoot d f (x d) = x (f d) := lift_root _

set_option maxHeartbeats 1200000 in
lemma rootLift (d : R) (f : R →+* S) (g : S →+* T) (h : B d →+* T)
    (e : g.comp f = h.comp (ι d)) :
    ∃ l : B (f d) →+* T, l.comp (ι (f d)) = g ∧ l.comp (pushRoot d f) = h ∧
      ∀ m : B (f d) →+* T, m.comp (ι (f d)) = g → m.comp (pushRoot d f) = h → m = l := by
  have ht : eval₂ g (h (x d)) (pol (f d)) = 0 := by
    simp only [pol,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    rw [← map_pow,sq]
    exact sub_eq_zero.mpr (DFunLike.congr_fun e.symm d)
  let l := AdjoinRoot.lift (f:=pol (f d)) g (h (x d)) ht
  have li : l.comp (ι (f d)) = g := lift_comp_of _
  have lx : l (x (f d)) = h (x d) := lift_root _
  refine ⟨l,li,?_,?_⟩
  · apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,pushι,← RingHom.comp_assoc,li,e]
    · change l (pushRoot d f (x d)) = _
      rw [pushx]
      exact lx
  · intro m hm hm'
    apply AdjoinRoot.ringHom_ext (hm.trans li.symm)
    change m (x (f d)) = l (x (f d))
    rw [lx,← pushx d f]
    exact DFunLike.congr_fun hm' (x d)

set_option maxHeartbeats 1200000 in
lemma rootPushout (d : R) (f : R →+* S) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (ι d))
      (CommRingCat.ofHom (ι (f d))) (CommRingCat.ofHom (pushRoot d f)) := by
  let q (t : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom (ι d))) :=
    rootLift d f t.inl.hom t.inr.hom (congrArg CommRingCat.Hom.hom t.condition)
  refine ⟨⟨CommRingCat.hom_ext (pushι d f).symm⟩,⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (q t).choose) ?_ ?_ ?_⟩⟩
  · intro t; exact CommRingCat.hom_ext (q t).choose_spec.1
  · intro t; exact CommRingCat.hom_ext (q t).choose_spec.2.1
  · intro t m h₁ h₂
    exact CommRingCat.hom_ext ((q t).choose_spec.2.2 m.hom
      (congrArg CommRingCat.Hom.hom h₁) (congrArg CommRingCat.Hom.hom h₂))

set_option maxHeartbeats 1200000 in
theorem etaleFactored (d : R) (f : R →+* S) (hn : IsUnit (2:S)) (ht : IsUnit (f d))
    {Y : Scheme} (j : Y ⟶ sp S) : Etale (π d (j ≫ sm f)) := by
  have et : Etale (sm (ι (f d))) := by
    rw [sm,HasRingHomProperty.Spec_iff (P:=@Etale)]
    exact RingHom.etale_algebraMap.mpr
      (AdjoinRoot.etale_X_pow_sub_C (n:=2) (by decide) (by simpa using hn) ht)
  have h : IsPullback (sm (ι (f d))) (sm (pushRoot d f)) (sm f) (sm (ι d)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (rootPushout d f)
  have sq := (IsPullback.of_hasPullback j (sm (ι (f d)))).paste_vert h
  have e : sq.isoPullback.inv ≫ pullback.fst j (sm (ι (f d))) = π d (j ≫ sm f) := by
    exact (Iso.inv_comp_eq sq.isoPullback).mpr sq.isoPullback_hom_fst.symm
  rw [← e]
  infer_instance


set_option maxHeartbeats 1200000 in
theorem etaleAway (d : R) (hn : IsUnit (2:R)) {Y : Scheme} (j : Y ⟶ sp R)
    (h : ∀ y : Y, d ∉ (j y : PrimeSpectrum R).asIdeal) : Etale (π d j) := by
  let f := algebraMap R (Localization.Away d)
  have : IsOpenImmersion (sm f) := by unfold sm f; infer_instance
  have cov : Set.range j.base ⊆ Set.range (sm f).base := by
    rintro _ ⟨y,rfl⟩
    change j y ∈ Set.range (PrimeSpectrum.comap f)
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
    exact h y
  have et := etaleFactored d f (by simpa only [map_ofNat] using hn.map f) (IsLocalization.Away.algebraMap_isUnit d)
    (IsOpenImmersion.lift (sm f) j cov)
  rwa [IsOpenImmersion.lift_fac] at et

open AstraGWX AstraHermite
variable {k : Type} [Field k] (L r : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)
include hb hdeg hD in
set_option maxHeartbeats 1200000 in
theorem gwxEtale (hn : (2:k) ≠ 0) {Y : Scheme} (j : Y ⟶ aff k (Fin L ⊕ Fin r))
    (h : ∀ y : Y, j y ∈ W (L,r) a b D hs hb hdeg hD) :
    Etale (π (disc L r a b) j) := by
  classical
  refine etaleAway _ ?_ j ?_
  · simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map
      (MvPolynomial.C : k →+* Coord (k:=k) L r)
  · intro y
    rw [← vanishing]
    let X := aff k (Fin L ⊕ Fin r)
    let p : sp (geomK (Y:=X) (j y)) := IsLocalRing.closedPoint _
    exact nonzero L r a b D hs hb hdeg hD (X.algClosurePoint (j y)) p
      (by rw [X.algClosurePoint_base]; exact h y)


set_option maxHeartbeats 1200000 in
theorem zeroEtale (hn : (2:k) ≠ 0) :
    Etale (π (disc L r a b) ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD).ι ≫ zeroMap k L r)) :=
  gwxEtale L r a b D hs hb hdeg hD hn _ (fun y => y.2)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceField
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraGWX AstraK2 AstraIncJ AstraHermite Polynomial
namespace AstraDiff
noncomputable section


variable {k Ω : Type} [Field k] [Field Ω] (ψ : k →+* Ω)
    {s : ℕ} (L r : ℕ) (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)



set_option maxHeartbeats 1450000 in
lemma coeffMap : (((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ))).comp MvPolynomial.C = MvPolynomial.C.comp ψ := by apply RingHom.ext; intro x; simp
set_option maxHeartbeats 1450000 in
lemma mapF (i : Fin s) : (FpolyBase (L,r) a b i).map ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) = FpolyBase (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) i := by
  simp [FpolyBase,WpolyBase,Polynomial.map_map,Polynomial.map_sum]
set_option maxHeartbeats 1450000 in
lemma mapG (i : Fin s) : (GpolyBase (L,r) a b i).map ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) = GpolyBase (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) i := by
  simp [GpolyBase,← derivative_map,mapF,Polynomial.map_map,Polynomial.map_sum]
set_option maxHeartbeats 1450000 in
lemma mapMon (i : Fin s) : (mon L r a b i).map ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) = mon L r ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) i := by
  simp [mon,mapF,leadingCoeff_map_of_injective ψ.injective]
set_option maxHeartbeats 1450000 in
theorem discMap : ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) (disc L r a b) = disc L r ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) := by
  rw [disc,disc,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have inj := MvPolynomial.map_injective (σ:=Fin L ⊕ Fin r) ψ ψ.injective
  unfold fac
  dsimp only
  rw [← resultant_map_map,← natDegree_map_eq_of_injective inj,← natDegree_map_eq_of_injective inj
    (GpolyBase (L,r) a b i),mapMon,mapG]


variable (hd' : ∀ i : Fin s, (a i).map ψ = 0 ∨ ((a i).map ψ).natDegree + L ≤ ((b i).map ψ).natDegree)



set_option maxHeartbeats 1450000 in
lemma mapBad {E : Type} [Field E] [DecidableEq E] (u : Coord (k:=Ω) L r →+* E)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0) (hd' : ∀ i, (((fun i => (a i).map ψ))) i = 0 ∨ ((((fun i => (a i).map ψ))) i).natDegree + L ≤ ((((fun i => (b i).map ψ))) i).natDegree) :
    badRootsFinset (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs u = badRootsFinset (L,r) a b D hs (u.comp ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ))) := by
  ext t
  rw [mem_badRootsFinset _ _ _ _ _ _ (fun i => Polynomial.map_ne_zero (hb i)) hd'
    (Polynomial.map_ne_zero hD),mem_badRootsFinset _ _ _ _ _ _ hb hd hD]
  simp only [IsBadRoot,← mapF ψ L r a b,← mapG ψ L r a b,
    Polynomial.map_map,RingHom.comp_assoc,coeffMap]
set_option maxHeartbeats 1450000 in
theorem preW : (show aff Ω (Fin L ⊕ Fin r) ⟶ aff k (Fin L ⊕ Fin r) from sm ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ))) ⁻¹ᵁ (W (L,r) a b D hs hb hd hD) = (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD)) := by
  classical
  ext t
  let B := aff Ω (Fin L ⊕ Fin r)
  let y := B.algClosurePoint t
  let p : sp (geomK (Y:=B) t) := IsLocalRing.closedPoint _
  have e : y p = t := B.algClosurePoint_base t p
  change sm ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) t ∈ (W (L,r) a b D hs hb hd hD) ↔ t ∈ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))
  rw [← e]
  change (y ≫ sm ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ))) p ∈ (W (L,r) a b D hs hb hd hD) ↔ y p ∈ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))
  rw [memW,memW]
  have hy : ev (y ≫ sm ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ))) = (ev y).comp ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) := by apply AstraK2.inj; rw [sm_ev,sm_comp,sm_ev]
  have hx := mapBad ψ L r a b D hs (ev y) hb hd hD hd'
  rw [← hy] at hx
  exact (congrArg (fun u => u = ∅) hx).symm.to_iff

set_option maxHeartbeats 1450000 in
theorem zeroField :
    sm (MvPolynomial.map (σ:=Fin L) ψ) ≫ zeroMap k L r = zeroMap Ω L r ≫ sm ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) := by
  unfold sm zeroMap
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro t; simp
  · intro i; cases i <;> simp

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceCartesian
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraGWX AstraK2 AstraIncJ AstraHermite Polynomial
namespace AstraDiff
noncomputable section


variable {k Ω : Type} [Field k] [Field Ω] (ψ : k →+* Ω)
    {s : ℕ} (L r : ℕ) (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)



variable (hd' : ∀ i : Fin s, (a i).map ψ = 0 ∨ ((a i).map ψ).natDegree + L ≤ ((b i).map ψ).natDegree)






set_option maxHeartbeats 1450000 in
lemma preU : ((sm (MvPolynomial.map (σ:=Fin L) ψ))) ⁻¹ᵁ ((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD))) = ((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD)))) := by
  ext x
  change ((sm (MvPolynomial.map (σ:=Fin L) ψ)) ≫ zeroMap k L r) x ∈ (W (L,r) a b D hs hb hd hD) ↔ zeroMap Ω L r x ∈ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))
  rw [zeroField,← preW ψ L r a b D hs hb hd hD hd']
  rfl
set_option maxHeartbeats 1450000 in
lemma opBC {X Y : Scheme} (f : X ⟶ Y) (V : X.Opens) (U : Y.Opens)
    (h : f ⁻¹ᵁ U = V) : ∃ u : (V : Scheme) ⟶ (U : Scheme), IsPullback u V.ι U.ι f := by
  subst V
  exact ⟨_,isPullback_morphismRestrict f U⟩
set_option maxHeartbeats 1450000 in
lemma coverPull {R S : Type} [CommRing R] [CommRing S] (d : R) (f : R →+* S) (d' : S)
    (he : f d = d') {X X' : Scheme} (j : X ⟶ sp R) (j' : X' ⟶ sp S)
    (u : X' ⟶ X) (e : u ≫ j = j' ≫ sm f) :
    ∃ z, IsPullback z (π d' j') (π d j) u := by
  subst d'
  have t : IsPullback (sm (ι (f d))) (sm (pushRoot d f)) (sm f) (sm (ι d)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (rootPushout d f)
  have big := (IsPullback.of_hasPullback j' (sm (ι (f d)))).flip.paste_horiz t.flip
  rw [← e] at big
  exact ⟨_,big.of_right' (IsPullback.of_hasPullback j (sm (ι d))).flip⟩




set_option maxHeartbeats 1450000 in
theorem actualSquares :
    ∃ u z, IsPullback u (((((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))))).ι ≫ aC Ω (Fin L))) (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L))) (sm ψ) ∧ IsPullback z (π (disc L r ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ))) ((((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap Ω L r)) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) u ∧
      IsPullback z ((π (disc L r ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ))) ((((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap Ω L r)) ≫ (((((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))))).ι ≫ aC Ω (Fin L)))) ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))) (sm ψ) := by
  obtain ⟨u,su⟩ := opBC (sm (MvPolynomial.map (σ:=Fin L) ψ)) ((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD)))) ((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD))) (preU ψ L r a b D hs hb hd hD hd')
  have t : IsPullback ((sm (MvPolynomial.map (σ:=Fin L) ψ))) (aC Ω (Fin L)) (aC k (Fin L)) (sm ψ) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (AstraHermite.polyPush ψ L)).flip
  have sqU := su.paste_vert t
  obtain ⟨z,sz⟩ := coverPull (disc L r a b) ((MvPolynomial.map (σ:=Fin L ⊕ Fin r) ψ)) (disc L r ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ))) (discMap ψ L r a b)
    ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r) ((((zeroMap Ω L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ψ)) ((fun i => (b i).map ψ)) (D.map ψ) hs (fun i => Polynomial.map_ne_zero (hb i)) hd' (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap Ω L r) u
    (by rw [← Category.assoc,su.w,Category.assoc,zeroField,Category.assoc])
  exact ⟨u,z,sqU,sz,sz.paste_vert sqU⟩

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceFibres
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraGWX AstraK2 AstraIncJ AstraHermite Polynomial
namespace AstraDiff
noncomputable section


open Scheme.Hom
variable {k : Type} [Field k]
set_option maxHeartbeats 1450000 in
lemma geomModel {X Y U Z : Scheme.{0}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X)
    (h : U ⟶ Spec (.of (AlgebraicClosure k))) (p : Z ⟶ U)
    (u : U ⟶ X) (z : Z ⟶ Y) (hu : IsPullback u h f (Scheme.specAlgebraicClosure k).hom)
    (hp : IsPullback z p π u) :
    ∃ e : U ≅ f.geometricFiber, ∃ c : Z ≅ (π ≫ f).geometricFiber,
      e.hom ≫ f.geometricFiberToAlgebraicClosure = h ∧
      c.hom ≫ (π ≫ f).geometricFiberToAlgebraicClosure = p ≫ h ∧
      c.hom ≫ geometricFiberMap π (f:=π ≫ f) (g:=f) rfl = p ≫ e.hom := by
  have hz := hp.paste_vert hu
  refine ⟨hu.isoPullback,hz.isoPullback,hu.isoPullback_hom_snd,hz.isoPullback_hom_snd,?_⟩
  apply geometricFiber_hom_ext f
  · rw [Category.assoc,geometricFiberMap_comp_geometricFiberProj,Category.assoc p]
    change hz.isoPullback.hom ≫ pullback.fst _ _ ≫ π = p ≫ hu.isoPullback.hom ≫ pullback.fst _ _
    rw [← Category.assoc,hz.isoPullback_hom_fst,hu.isoPullback_hom_fst,hp.w]
  · rw [Category.assoc,geometricFiberMap_comp_geometricFiberToAlgebraicClosure,Category.assoc]
    change hz.isoPullback.hom ≫ pullback.snd _ _ = p ≫ hu.isoPullback.hom ≫ pullback.snd _ _
    rw [hz.isoPullback_hom_snd,hu.isoPullback_hom_snd]
variable {s : ℕ} (L r : ℕ) (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)


set_option maxHeartbeats 1450000 in
lemma overDegrees (h : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree) :
    ∀ i, (a i).map ((algebraMap k ((AlgebraicClosure k)))) = 0 ∨ ((a i).map ((algebraMap k ((AlgebraicClosure k))))).natDegree + L ≤ ((b i).map ((algebraMap k ((AlgebraicClosure k))))).natDegree := by
  intro i
  rcases h i with q|q
  · left; rw [q,Polynomial.map_zero]
  · right; simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using q













set_option maxHeartbeats 1450000 in
theorem actualFibres :
    ∃ e : (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD)))) : Scheme) ≅ ((((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))).geometricFiber, ∃ c : (Limits.pullback ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap ((AlgebraicClosure k)) L r) (sm (ι (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))))))) ≅ ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))).geometricFiber,
      e.hom ≫ ((((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))).geometricFiberToAlgebraicClosure = (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L))) ∧
      c.hom ≫ ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))).geometricFiberToAlgebraicClosure = (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L))) ∧
      c.hom ≫ geometricFiberMap (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) (f:=(π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))) (g:=(((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L)))) rfl = (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ e.hom := by
  obtain ⟨u,z,hu,hp,_⟩ := actualSquares ((algebraMap k ((AlgebraicClosure k)))) L r a b D hs hb hd hD ((overDegrees L a b hd))
  exact geomModel (((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ (W (L,r) a b D hs hb hd hD)))).ι ≫ zeroMap k L r)) (((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ aC ((AlgebraicClosure k)) (Fin L))) (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) ((overDegrees L a b hd)) (Polynomial.map_ne_zero hD))))).ι ≫ zeroMap ((AlgebraicClosure k)) L r)) u z hu hp

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceFinitePush
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial
open scoped AlgebraicGeometry.ProEtale
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] (L r : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

set_option maxHeartbeats 1600000 in
theorem zeroPushExact (hn : (2:k) ≠ 0) (C : Type 1) [Ring C] :
    PreservesFiniteColimits (((π (disc L r a b) ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD).ι ≫ zeroMap k L r)))_*[ModuleCat.{1} C]) := by
  haveI : Etale ((π (disc L r a b) ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD).ι ≫ zeroMap k L r))) := zeroEtale L r a b D hs hb hdeg hD hn
  exact ProEtale.preservesFiniteColimits_lowerStar_of_isFinite C ((π (disc L r a b) ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD).ι ≫ zeroMap k L r)))

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceAdicPush
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale
open AstraGWX AstraHermite Polynomial
namespace AstraK2
noncomputable section


variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [LocallyOfFinitePresentation f]

set_option maxHeartbeats 1800000 in
theorem adicFiniteExact : PreservesFiniteColimits (f)_*ᵃ[2] := by
  have := ProEtale.preservesFiniteColimits_lowerStar_of_isFinite (ULift.{1} (PadicAlgCl 2)) f
  have : PreservesFiniteColimits ((f)_*ᵃ[2] ⋙ AdicSheaf.forget Y) :=
    inferInstanceAs (PreservesFiniteColimits (AdicSheaf.forget X ⋙ (f)_*[WeilCoefficients.{0} 2]))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (AdicSheaf.forget Y)



set_option maxHeartbeats 1800000 in
noncomputable def adicFiniteSingle :
    DerivedCategory.singleFunctor (AdicSheaf 2 X) 0 ⋙ ((f)_*ᵃ[2]).rightDerivedFunctor ≅
      (f)_*ᵃ[2] ⋙ DerivedCategory.singleFunctor (AdicSheaf 2 Y) 0 := by
  have := adicFiniteExact f
  exact Functor.singleFunctorCompRightDerivedFunctorIso _

variable {k : Type} [Field k] (L r : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)








set_option maxHeartbeats 1800000 in
theorem zeroFiberAdicPush (hn : (2:k) ≠ 0) :
    Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ (((Scheme.Hom.geometricFiberMap (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) (f:=(π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) (g:=(((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) rfl))_*ᵃ[2]).rightDerivedFunctor ≅
       ((Scheme.Hom.geometricFiberMap (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) (f:=(π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) (g:=(((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) rfl))_*ᵃ[2] ⋙ DerivedCategory.singleFunctor _ 0) := by
  have : Etale ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r))) := zeroEtale L r a b D hs hb hdeg hD hn
  have : IsFinite ((Scheme.Hom.geometricFiberMap (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) (f:=(π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) (g:=(((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) rfl)) := Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange
    (P := @IsFinite) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) _ inferInstance
  have : LocallyOfFinitePresentation ((Scheme.Hom.geometricFiberMap (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) (f:=(π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) (g:=(((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) rfl)) := Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange
    (P := @LocallyOfFinitePresentation) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) _ inferInstance
  exact ⟨adicFiniteSingle (Scheme.Hom.geometricFiberMap (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) (f:=(π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) (g:=(((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))) rfl)⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceFrobPush
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
variable (g : Y ⟶ Spec (.of k))
set_option maxHeartbeats 1800000 in
abbrev rawWeil := IsoAlgebra ((g.geometricGaloisFrobenius.asIso.inv)_*ᵃ[2])
set_option maxHeartbeats 1800000 in
instance : IsGrothendieckAbelian.{1} (rawWeil g) :=
  IsoAlgebra.isGrothendieckAbelian _

variable (p : X ⟶ Y)
set_option maxHeartbeats 1800000 in
def rawPush : rawWeil (p ≫ g) ⥤ rawWeil g :=
  IsoAlgebra.mapOfNatIso (adicLowerStarGeometricFiberMapCompFrobeniusIso 2 p
    (g:=g) (f:=p ≫ g) rfl)
set_option maxHeartbeats 1800000 in
instance : (rawPush g p).Additive := IsoAlgebra.additive_mapOfNatIso _
set_option maxHeartbeats 1800000 in
instance : PreservesFiniteLimits (rawPush g p) := IsoAlgebra.preservesFiniteLimits_mapOfNatIso _
set_option maxHeartbeats 1800000 in
instance [IsFinite p] [LocallyOfFinitePresentation p] :
    PreservesFiniteColimits (rawPush g p) := by
  let q := Scheme.Hom.geometricFiberMap p (g:=g) (f:=p ≫ g) rfl
  have : IsFinite q := Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange
    (P:=@IsFinite) p rfl inferInstance
  have : LocallyOfFinitePresentation q := Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange
    (P:=@LocallyOfFinitePresentation) p rfl inferInstance
  have := adicFiniteExact q
  exact IsoAlgebra.preservesFiniteColimits_mapOfNatIso _



set_option maxHeartbeats 1800000 in
noncomputable def weilDirectSingle [IsFinite p] [LocallyOfFinitePresentation p] :
    DerivedCategory.singleFunctor _ 0 ⋙ (rawPush g p).rightDerivedFunctor ≅
    rawPush g p ⋙ DerivedCategory.singleFunctor _ 0 :=
  Functor.singleFunctorCompRightDerivedFunctorIso _

variable (L r : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)




set_option maxHeartbeats 1800000 in
theorem zeroFiberWeilPush (hn : (2:k) ≠ 0) :
    Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ (rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r))).rightDerivedFunctor ≅
    rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ⋙ DerivedCategory.singleFunctor _ 0) := by
  have : Etale ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r))) := zeroEtale L r a b D hs hb hdeg hD hn
  exact ⟨weilDirectSingle (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r))⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceFiniteGamma
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
variable (g : Y ⟶ Spec (.of k)) (p : X ⟶ Y)

set_option maxHeartbeats 2400000 in
def rawPull : rawWeil g ⥤ rawWeil (p ≫ g) :=
  IsoAlgebra.mapOfNatIso (adicUpperStarGeometricFiberMapCompFrobeniusIso 2 p
    (g:=g) (f:=p ≫ g) rfl)
set_option maxHeartbeats 2400000 in
instance : (rawPull g p).Additive := IsoAlgebra.additive_mapOfNatIso _
set_option maxHeartbeats 2400000 in
instance : PreservesFiniteLimits (rawPull g p) := IsoAlgebra.preservesFiniteLimits_mapOfNatIso _
set_option maxHeartbeats 2400000 in
instance : PreservesFiniteColimits (rawPull g p) := IsoAlgebra.preservesFiniteColimits_mapOfNatIso _
set_option maxHeartbeats 2400000 in
def rawAdj : rawPull g p ⊣ rawPush g p :=
  IsoAlgebra.mapOfNatIsoAdjunction
    (adicUpperStarLowerStarAdjunction 2 (Scheme.Hom.geometricFiberMap p (f:=p ≫ g) (g:=g) rfl))
    _ _ (mateEquiv_adicUpperStarGeometricFiberMapCompFrobeniusIso_inv 2 p (f:=p ≫ g) (g:=g) rfl)
set_option maxHeartbeats 2400000 in
instance : (rawPush g p).PreservesKInjectiveComplexes :=
  (rawAdj g p).preservesKInjectiveComplexes

set_option maxHeartbeats 2400000 in
def rawΓ : rawWeil g ⥤ rawWeil (𝟙 (Spec (.of k))) :=
  IsoAlgebra.mapOfNatIso (adicLowerStarGeometricFiberMapCompFrobeniusIso 2 g (Category.comp_id g))
set_option maxHeartbeats 2400000 in
instance : (rawΓ g).Additive := IsoAlgebra.additive_mapOfNatIso _

set_option maxHeartbeats 2400000 in
def rawPushΓ : rawPush g p ⋙ rawΓ g ≅ rawΓ (p ≫ g) :=
  IsoAlgebra.mapOfNatIsoCompIso _ _ ≪≫ IsoAlgebra.mapOfNatIsoIsoOfIso
    (adicLowerStarComp 2 _ _ ≪≫ adicLowerStarCongr 2
      (Scheme.Hom.geometricFiberMap_comp p g (f:=p ≫ g) (g:=g) rfl (Category.comp_id g)).symm) (by
      ext K : 2
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        IsoAlgebra.compCommIso_hom_app, Iso.trans_hom,
        adicLowerStarGeometricFiberMapCompFrobeniusIso, Iso.symm_hom, Category.assoc]
      exact ProEtale.adicLowerStarComp_exchange _ _ _
        (Scheme.Hom.geometricFiberMap_comp p g (f:=p ≫ g) (g:=g) rfl (Category.comp_id g)).symm _ _ _
        (Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv p (f:=p ≫ g) (g:=g) rfl)
        (Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv g (Category.comp_id g))
        (Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius_inv (p ≫ g) (Category.comp_id _)) K)

set_option maxHeartbeats 2400000 in
def finiteRΓ [IsFinite p] [LocallyOfFinitePresentation p] (M : rawWeil (p ≫ g)) :
    (rawΓ (p ≫ g)).rightDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (rawΓ g).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj ((rawPush g p).obj M)) :=
  (Functor.rightDerivedFunctorCompIso' _ _ (rawPushΓ g p)).symm.app _ ≪≫
    (rawΓ g).rightDerivedFunctor.mapIso ((weilDirectSingle g p).app M)

variable (L r : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





set_option maxHeartbeats 2400000 in
theorem zeroWeilOrdinary (hn : (2:k) ≠ 0) (M : rawWeil ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))))) :
    Nonempty ((rawΓ ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))))).rightDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (rawΓ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L)))).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj ((rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r))).obj M))) := by
  have : Etale ((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r))) := zeroEtale L r a b D hs hb hdeg hD hn
  exact ⟨finiteRΓ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hdeg hD))).ι ≫ zeroMap k L r)) M⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale
open Opposite
namespace AstraDiff
noncomputable section


variable {X Y : Scheme.{0}} (p : X ⟶ Y)
    (a : X ⟶ X) (b : Y ⟶ Y) (e : a ≫ p = p ≫ b)


set_option maxHeartbeats 1550000 in
def exc : (p)_*[(WeilCoefficients.{0} 2)].obj ((adicConstantSheaf 2) X) ⟶ (b)_*[(WeilCoefficients.{0} 2)].obj ((p)_*[(WeilCoefficients.{0} 2)].obj ((adicConstantSheaf 2) X)) :=
  (p)_*[(WeilCoefficients.{0} 2)].map (adicConstantSheafToLowerStar 2 a) ≫
    (lowerStarComp (WeilCoefficients.{0} 2) a p).hom.app ((adicConstantSheaf 2) X) ≫
    (lowerStarCongr (WeilCoefficients.{0} 2) e).hom.app ((adicConstantSheaf 2) X) ≫ (lowerStarComp (WeilCoefficients.{0} 2) p b).inv.app ((adicConstantSheaf 2) X)
set_option maxHeartbeats 1550000 in
lemma unitCongruence {f g : X ⟶ Y} (h : f = g) :
    adicConstantSheafToLowerStar 2 f ≫ (lowerStarCongr (WeilCoefficients.{0} 2) h).hom.app ((adicConstantSheaf 2) X) =
    adicConstantSheafToLowerStar 2 g := by
  subst h
  simp only [lowerStarCongr_rfl,Iso.refl_hom,NatTrans.id_app,Category.comp_id]
set_option maxHeartbeats 1550000 in
lemma exc_unit :
    adicConstantSheafToLowerStar 2 p ≫ exc p a b e =
    adicConstantSheafToLowerStar 2 b ≫ (b)_*[(WeilCoefficients.{0} 2)].map (adicConstantSheafToLowerStar 2 p) := by
  unfold exc
  rw [← cancel_mono ((lowerStarComp (WeilCoefficients.{0} 2) p b).hom.app ((adicConstantSheaf 2) X))]
  simp only [Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
  rw [← Category.assoc _ _ ((lowerStarCongr (WeilCoefficients.{0} 2) e).hom.app ((adicConstantSheaf 2) X)),
      ← Category.assoc,adicConstantSheafToLowerStar_comp,unitCongruence,adicConstantSheafToLowerStar_comp]

local instance gouTraceRationalHasPullbacks {U V : Scheme.{0}} (g : U ⟶ V) :
    MorphismProperty.HasPullbacksAlong (@WeaklyEtale : MorphismProperty Scheme.{0}) g :=
  ⟨fun f _ => inferInstance⟩

local instance gouTraceRationalStable {U V : Scheme.{0}} (g : U ⟶ V) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@WeaklyEtale : MorphismProperty Scheme.{0}) g := by
  have hstable : MorphismProperty.IsStableUnderBaseChange
      (@WeaklyEtale : MorphismProperty Scheme.{0}) := inferInstance
  exact ⟨fun pb hg => hstable.of_isPullback pb hg⟩

noncomputable local instance gouTraceRationalCategory (U : Scheme.{0}) :
    Category.{0, 1} (MorphismProperty.Over (@WeaklyEtale : MorphismProperty Scheme.{0}) ⊤ U) :=
  inferInstanceAs (Category.{0, 1} U.ProEt)

set_option maxHeartbeats 1550000 in
def xpb (V : Y.ProEt) :
    pullback (pullback.snd V.hom b) p ⟶ pullback V.hom p :=
  ((MorphismProperty.Over.pullbackComp (P:=@WeaklyEtale) (Q:=⊤) p b).inv.app V).left ≫
  ((MorphismProperty.Over.pullbackCongr (P:=@WeaklyEtale) (Q:=⊤) e).inv.app V).left ≫
  ((MorphismProperty.Over.pullbackComp (P:=@WeaklyEtale) (Q:=⊤) a p).hom.app V).left ≫
  pullback.fst (pullback.snd V.hom p) a

set_option maxHeartbeats 1550000 in
lemma xpb_fst (V : Y.ProEt) : xpb p a b e V ≫ pullback.fst V.hom p =
    pullback.fst (pullback.snd V.hom b) p ≫ pullback.fst V.hom b := by
  let pb := MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) p b
  let pc := MorphismProperty.Over.pullbackCongr (P := @WeaklyEtale) (Q := ⊤) e
  let pa := MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) a p
  have hp : (pb.hom.app V).left ≫ pullback.fst (pullback.snd V.hom b) p ≫ pullback.fst V.hom b =
      pullback.fst V.hom (p ≫ b) :=
    MorphismProperty.Over.pullbackComp_left_fst_fst (P := @WeaklyEtale) (Q := ⊤) p b V
  have hi : (pb.inv.app V).left ≫ (pb.hom.app V).left = 𝟙 _ :=
    congrArg (fun q => q.left) (pb.inv_hom_id_app V)
  have hpi : (pb.inv.app V).left ≫ pullback.fst V.hom (p ≫ b) =
      pullback.fst (pullback.snd V.hom b) p ≫ pullback.fst V.hom b :=
    (congrArg (fun q => (pb.inv.app V).left ≫ q) hp.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun q => q ≫ pullback.fst (pullback.snd V.hom b) p ≫ pullback.fst V.hom b) hi).trans
          (Category.id_comp _)))
  have hc : (pc.hom.app V).left ≫ pullback.fst V.hom (p ≫ b) = pullback.fst V.hom (a ≫ p) :=
    MorphismProperty.Over.pullbackCongr_hom_app_left_fst (P := @WeaklyEtale) (Q := ⊤) e V
  have hci₀ : (pc.inv.app V).left ≫ (pc.hom.app V).left = 𝟙 _ :=
    congrArg (fun q => q.left) (pc.inv_hom_id_app V)
  have hci : (pc.inv.app V).left ≫ pullback.fst V.hom (a ≫ p) = pullback.fst V.hom (p ≫ b) :=
    (congrArg (fun q => (pc.inv.app V).left ≫ q) hc.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun q => q ≫ pullback.fst V.hom (p ≫ b)) hci₀).trans
          (Category.id_comp _)))
  have ha : (pa.hom.app V).left ≫ pullback.fst (pullback.snd V.hom p) a ≫ pullback.fst V.hom p =
      pullback.fst V.hom (a ≫ p) :=
    MorphismProperty.Over.pullbackComp_left_fst_fst (P := @WeaklyEtale) (Q := ⊤) a p V
  simp only [xpb, Category.assoc]
  exact (congrArg (fun q => (pb.inv.app V).left ≫ (pc.inv.app V).left ≫ q) ha).trans
    ((congrArg (fun q => (pb.inv.app V).left ≫ q) hci).trans hpi)
set_option maxHeartbeats 1550000 in
lemma xpb_snd (V : Y.ProEt) : xpb p a b e V ≫ pullback.snd V.hom p =
    pullback.snd (pullback.snd V.hom b) p ≫ a := by
  let pb := MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) p b
  let pc := MorphismProperty.Over.pullbackCongr (P := @WeaklyEtale) (Q := ⊤) e
  let pa := MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) a p
  have hp : (pb.inv.app V).left ≫ pullback.snd V.hom (p ≫ b) =
      pullback.snd (pullback.snd V.hom b) p :=
    MorphismProperty.Over.w (pb.inv.app V)
  have hc : (pc.inv.app V).left ≫ pullback.snd V.hom (a ≫ p) =
      pullback.snd V.hom (p ≫ b) :=
    MorphismProperty.Over.w (pc.inv.app V)
  have ha : (pa.hom.app V).left ≫ pullback.snd (pullback.snd V.hom p) a =
      pullback.snd V.hom (a ≫ p) :=
    MorphismProperty.Over.w (pa.hom.app V)
  have hcond : pullback.fst (pullback.snd V.hom p) a ≫ pullback.snd V.hom p =
      pullback.snd (pullback.snd V.hom p) a ≫ a := pullback.condition
  simp only [xpb, Category.assoc]
  have h₁ := congrArg (fun q => (pb.inv.app V).left ≫ (pc.inv.app V).left ≫
    (pa.hom.app V).left ≫ q) hcond
  have h₂ := congrArg (fun q => (pb.inv.app V).left ≫ (pc.inv.app V).left ≫ q)
    (Category.assoc (pa.hom.app V).left (pullback.snd (pullback.snd V.hom p) a) a).symm
  have h₃ := congrArg (fun q => (pb.inv.app V).left ≫ (pc.inv.app V).left ≫ q ≫ a) ha
  have h₄ := congrArg (fun q => (pb.inv.app V).left ≫ q)
    (Category.assoc (pc.inv.app V).left (pullback.snd V.hom (a ≫ p)) a).symm
  have h₅ := congrArg (fun q => (pb.inv.app V).left ≫ q ≫ a) hc
  have h₆ := (Category.assoc (pb.inv.app V).left (pullback.snd V.hom (p ≫ b)) a).symm
  have h₇ := congrArg (fun q : pullback (pullback.snd V.hom b) p ⟶ X => q ≫ a) hp
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

set_option maxHeartbeats 1550000 in
lemma exc_component (V : Y.ProEtᵒᵖ) :
    (exc p a b e).hom.app V = (adicFunctionsPresheaf 2).map (xpb p a b e V.unop).op := by
  simp only [exc,ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,lowerStar_map_hom_app',
    lowerStarComp_hom_app_hom_app,lowerStarComp_inv_app_hom_app,
    lowerStarCongr_hom_app_hom_app,adicConstantSheaf_obj_map]
  simp only [xpb,op_comp,Functor.map_comp,Category.assoc]
  rfl

variable [IsFinite p] [Surjective p] [Etale p] (t : X ⟶ X)
    (ht : t ≫ p = p) (hs : t ≫ t = 𝟙 _) (h : DeckOverFields p t)
set_option maxHeartbeats 1550000 in
lemma exc_ret (hta : t ≫ a = a ≫ t) :
    exc p a b e ≫ (b)_*[(WeilCoefficients.{0} 2)].map (retSheaf 2 p t ht hs h) =
    retSheaf 2 p t ht hs h ≫ adicConstantSheafToLowerStar 2 b := by
  ext V : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,exc_component,lowerStar_map_hom_app']
  let u := V.unop.hom
  let v := pullback.snd u b
  have d := swap_nat p t ht u p t ht v (pullback.fst u b) a
    (xpb p a b e V.unop) (xpb_fst p a b e V.unop) (xpb_snd p a b e V.unop) hta
  ext x
  refine ULift.ext (Subtype.ext ?_)
  exact (swap_q p t ht hs h u).natural (swap_q p t ht hs h v)
    (cm (xpb p a b e V.unop)) (cm (pullback.fst u b))
    (fun y => congrArg (fun w : pullback v p ⟶ V.unop.left => w y) (xpb_fst p a b e V.unop))
    (fun y => congrArg (fun w : pullback v p ⟶ pullback u p => w y) d.symm) x.down.1

end
end AstraDiff

end
end
