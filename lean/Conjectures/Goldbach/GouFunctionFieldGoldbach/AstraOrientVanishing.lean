import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisSquare
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FundamentalGroup.GeometricFiber
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiag
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.TensorStructure
import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3ShiftProjection
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.DerivedUnbounded
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAll
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagGeom
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFullCleanDerived
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientHom

private noncomputable abbrev gouGuard_AstraOrientVanishing_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmIso
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open Polynomial AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable (k : Type) [Field k]
set_option maxHeartbeats 1400000 in
abbrev gg := sm (incl k)
set_option maxHeartbeats 1400000 in
abbrev punct := complement (b0 k)
set_option maxHeartbeats 1400000 in
abbrev jA := jG k ≫ base1 k
set_option maxHeartbeats 1400000 in
lemma punctRange : Set.range (jA k).base = Set.range (punct k).ι.base := by
  rw [Scheme.Opens.range_ι]
  change Set.range ((base1 k).base ∘ (jG k).base) =
    (Set.range ((base1 k).base ∘ (z0 k).base))ᶜ
  rw [Set.range_comp,Set.range_comp,openGm,
      Set.image_compl_eq (show Function.Bijective (base1 k).base from (base1 k).homeomorph.bijective)]
set_option maxHeartbeats 1400000 in
def punctIso := IsOpenImmersion.isoOfRangeEq (jA k) (punct k).ι (punctRange k)
set_option maxHeartbeats 1400000 in
lemma punctOver : (punctIso k).hom ≫ (punct k).ι ≫ aC k (Fin 1) = gg k := by
  rw [← Category.assoc,punctIso,IsOpenImmersion.isoOfRangeEq_hom_fac,jA,Category.assoc,base1_over,jG,← sm_comp]
  rfl
set_option maxHeartbeats 1400000 in
instance : HasCompactification ((punct k).ι ≫ aC k (Fin 1)) :=
  HasCompactification.comp_of_isOpenImmersion _ _
set_option maxHeartbeats 1400000 in
instance : HasCompactification (gg k) := by
  rw [← punctOver k]
  exact HasCompactification.comp_of_isOpenImmersion _ _
variable (Λ : Type 1) [CommRing Λ] [Finite Λ]

set_option maxHeartbeats 1400000 in
theorem punctTransport :
    Nonempty (R(gg k)_![(ModuleCat.{1} Λ)].obj ((sing Λ _).obj (𝟙_ _)) ≅
      R(aC k (Fin 1))_![(ModuleCat.{1} Λ)].obj ((sing Λ _).obj (((punct k).ι)_!open[(ModuleCat.{1} Λ)].obj (𝟙_ _)))) := by
  obtain ⟨e⟩ := isoTotal Λ ((punct k).ι ≫ aC k (Fin 1)) (gg k) (punctIso k).hom (punctOver k)
  obtain ⟨u⟩ := openTotal Λ (punct k).ι (aC k (Fin 1)) (𝟙_ _)
  exact ⟨e ≪≫ u⟩

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmSmall
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (N : ℕ)







variable (b : Spec (.of k) ⟶ aff k (Fin 1)) [IsFinite b] [Mono b] (hb : b ≫ aC k (Fin 1) = 𝟙 _)



set_option maxHeartbeats 1800000 in
def smallTwo (M : (ModuleCat.{1} (AstraPower.R N))) := Finite M ∧ Nat.card {x : M // (2:ℕ) • x = 0} ≤ 2
set_option maxHeartbeats 1800000 in
theorem smallIso {M J : (ModuleCat.{1} (AstraPower.R N))} (e : M ≅ J) (h : smallTwo N J) : smallTwo N M := by
  have := h.1
  let E := e.toLinearEquiv.toEquiv
  refine ⟨Finite.of_injective _ E.injective,?_⟩
  let i : {x : M // (2:ℕ) • x = 0} ≃ {x : J // (2:ℕ) • x = 0} :=
    Equiv.subtypeEquiv E (fun x => by
      change _ ↔ (2:ℕ) • e.toLinearEquiv x = 0
      rw [← map_nsmul,map_eq_zero_iff _ e.toLinearEquiv.injective])
  exact (Nat.card_congr i).le.trans h.2
set_option maxHeartbeats 1800000 in
theorem smallReg : smallTwo N (ModuleCat.of (AstraPower.R N) (AstraPower.R N)) := by
  refine ⟨inferInstance,?_⟩
  exact (AstraPower.twoCard N (𝟭 (ModuleCat.{1} (AstraPower.R N))) (fun _ => ⟨Equiv.refl _⟩)).le
include hb in
set_option maxHeartbeats 1800000 in
theorem gmSmall (hn : (2:k) ≠ 0) (q : ℤ) :
    smallTwo N (((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (kerH k N b q)) := by
  obtain ⟨⟨e⟩,⟨e'⟩,hz⟩ := gmH k N b hb hn
  by_cases hq : q = 1
  · subst q
    let J := ((Spec (.of k))).smallEtaleTopology
    let T := constantSheaf J (ModuleCat.{1} (AstraPower.R N))
    let eq := (T.asEquivalence.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R N))))
    exact smallIso N (((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso (e ≪≫ unitConst (AstraPower.R N) (Spec (.of k))) ≪≫ eq.symm.app (T.obj (ModuleCat.of (AstraPower.R N) (AstraPower.R N))) ≪≫
      T.asEquivalence.unitIso.symm.app (ModuleCat.of (AstraPower.R N) (AstraPower.R N))) (smallReg N)
  by_cases hq' : q = 2
  · subst q
    refine smallIso N (((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso (e' ≪≫ ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) 2).mapIso (unitConst (AstraPower.R N) (aff k (Fin 1))))) ?_
    obtain ⟨u⟩ := topRegular k 1 N hn (ModuleCat.of (AstraPower.R N) (AstraPower.R N))
    exact ⟨Finite.of_injective _ u.injective,(topTwo k 1 N hn).le⟩
  have h := ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).map_isZero (hz q hq hq')
  letI : Subsingleton (((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (kerH k N b q)) := by
    constructor
    intro x y
    have e₀ := IsZero.iff_id_eq_zero _ |>.mp h
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₀) x).trans
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₀) y).symm
  exact ⟨inferInstance,le_trans (Finite.card_le_one_iff_subsingleton.mpr inferInstance) (by decide)⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmResult
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (N : ℕ)


set_option maxHeartbeats 1600000 in
theorem punctSmall (hn : (2:k) ≠ 0) (q : ℤ) :
    smallTwo N ((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))).obj
      ((astraH (ModuleCat.{1} (AstraPower.R N)) (gg k) q).obj (𝟙_ _))) := by
  obtain ⟨e⟩ := punctTransport k (AstraPower.R N)
  let d := (DerivedCategory.homologyFunctor _ q).mapIso e ≪≫
    (astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) q).mapIso (kernelOpenAny (b0 k) (AstraPower.R N)).symm
  exact smallIso N ((Sheaf.Γ (sp k).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))).mapIso d)
    (gmSmall k N (b0 k) (b0_over k) hn q)
set_option maxHeartbeats 1600000 in
theorem oddIso (c : k) (hc : c ≠ 0) {n : ℕ} (ho : Odd n) (q : ℤ) :
    Nonempty ((astraH (ModuleCat.{1} (AstraPower.R N)) (gg k) q).obj (𝟙_ _) ≅
      (astraH (ModuleCat.{1} (AstraPower.R N)) (gg k) q).obj ((sm (ι (incl k c * (unitX k : Gm k)^n)))_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ _))) := by
  let d := incl k c * (unitX k : Gm k)^n
  obtain ⟨E,hE⟩ := gmOdd c hc ho
  let i := sm E.toRingHom
  have : IsIso i := by
    refine ⟨sm E.symm.toRingHom,?_,?_⟩
    · have e : E.toRingHom.comp E.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => E.apply_symm_apply x
      rw [show i = sm E.toRingHom from rfl,← sm_comp,e]; exact Spec.map_id _
    · have e : E.symm.toRingHom.comp E.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => E.symm_apply_apply x
      rw [show i = sm E.toRingHom from rfl,← sm_comp,e]; exact Spec.map_id _
  have hi : i ≫ sm (ι d) ≫ gg k = gg k := by
    rw [show i = sm E.toRingHom from rfl,gg,← sm_comp,← sm_comp,
      show E.toRingHom.comp ((ι d).comp (incl k)) = incl k from RingHom.ext hE]
  have : HasCompactification (sm (ι d) ≫ gg k) := by
    rw [show sm (ι d) ≫ gg k = inv i ≫ gg k from (by rw [← hi,IsIso.inv_hom_id_assoc,hi])]
    exact HasCompactification.comp_of_isOpenImmersion _ _
  obtain ⟨e⟩ := isoTotal (AstraPower.R N) (sm (ι d) ≫ gg k) (gg k) i hi
  obtain ⟨u⟩ := finTotal (AstraPower.R N) (sm (ι d)) (gg k) (𝟙_ _)
  exact ⟨(DerivedCategory.homologyFunctor _ q).mapIso (e ≪≫ u)⟩


end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmClass
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex Polynomial AstraIncD1 AstraIncJ AstraIncComplex
open scoped Etale MonoidalCategory
namespace AstraGWX
noncomputable section


variable {P X : Scheme} (b : P ⟶ X) [IsFinite b]
variable (Λ : Type 1) [CommRing Λ]
set_option maxHeartbeats 1500000 in
def kernelJ {U : Scheme} (j : U ⟶ X) [IsOpenImmersion j] (hr : Set.range j.base = Set.range (complement b).ι.base) :
    kernel (Functor.LaxMonoidal.ε (b)_*[ModuleCat.{1} Λ]) ≅
      (j)_!open[ModuleCat.{1} Λ].obj (𝟙_ _) := by
  let A := ModuleCat.{1} Λ
  let B : Unit → Sheaf X.smallEtaleTopology A := fun _ => (b)_*[A].obj (𝟙_ _)
  let e : (∏ᶜ B) ≅ B () := {
    hom := Pi.π B ()
    inv := Pi.lift (fun _ => 𝟙 _)
    hom_inv_id := by apply Pi.hom_ext; intro u; cases u; simp
    inv_hom_id := by simp }
  let Δ : ∀ _ : Unit, P ⟶ X := fun _ => b
  have hd : ∀ i : Unit, Disjoint (Set.range j.base) (Set.range (Δ i).base) := by
    intro i
    rw [hr, Scheme.Opens.range_ι]
    exact disjoint_compl_left
  let h := isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ) j (Z := fun _ => P) Δ hd
    (fun x hx => ⟨(), liftBad b x (by rw [← hr];exact hx)⟩)
  let d := multiDiagMap (Λ := Λ) (Z := fun _ => P) Δ
  let a := Functor.LaxMonoidal.ε (b)_*[A]
  have he : d ≫ e.hom = (Iso.refl _).hom ≫ a := by
    simp [d,e,multiDiagMap,a,Δ,B,A]
  exact (kernel.mapIso d a (Iso.refl _) e he).symm ≪≫
    (limit.isLimit _).conePointUniqueUpToIso h ≪≫
    ((j)_!open[A]).mapIso (Functor.Monoidal.εIso (j)^*[A]).symm
end
end AstraGWX
open AstraGWX AstraOdd AstraK2
namespace AstraOrient
noncomputable section

variable (k : Type) [Field k]


set_option maxHeartbeats 1100000 in
theorem gmSES (hn : (2:k) ≠ 0) :
    ∃ tr : (sm (ι ((unitX k : Gm k))))_*[(AstraGWX.A₂.{0})].obj (𝟙_ _) ⟶ 𝟙_ _, ∃ h : AstraTrace.ε (sm (ι ((unitX k : Gm k)))) ≫ tr = 0,
    (ShortComplex.mk _ _ h).ShortExact := by
  have : IsIso (sm (AstraK2.τ ((unitX k : Gm k)))) := ⟨sm (AstraK2.τ ((unitX k : Gm k))),order ((unitX k : Gm k)),order ((unitX k : Gm k))⟩
  refine AstraTrace.doubleSES (sm (ι ((unitX k : Gm k)))) (sm (AstraK2.τ ((unitX k : Gm k)))) (AstraK2.flip ((unitX k : Gm k))) (order ((unitX k : Gm k)))
    (fun _ => gf_ne ((unitX k : Gm k)) _) (fun _ => gf_trans ((unitX k : Gm k)) _) ?_
  intro x
  let f := ev ((sp (Gm k)).algClosurePoint x)
  have h : (2:AstraGWX.geomK x) ≠ 0 := by simpa only [map_ofNat] using (gouGuard_AstraOrientVanishing_map_ne_zero (f.comp (incl k))).mpr hn
  exact gf_free ((unitX k : Gm k)) _ h ((unitX k).isUnit.map f).ne_zero

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraActualClass
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite AstraOdd GouGWXOnePointSheafComplex
namespace AstraOrient
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]


set_option maxHeartbeats 1000000 in
theorem gmTotal :
    Nonempty (R(gg k)_![(AstraGWX.A₂.{0})].obj ((sing (Λ₂.{0}) _).obj (𝟙_ _)) ≅
      R(gg k)_![(AstraGWX.A₂.{0})].obj ((sing (Λ₂.{0}) _).obj ((sm (ι (unitX k : Gm k)))_*[(AstraGWX.A₂.{0})].obj (𝟙_ _)))) := by
  let d := (unitX k : Gm k)
  let E := gmCover k
  have hE := gmCover_c k
  let i := sm E.toRingHom
  have : IsIso i := by
    refine ⟨sm E.symm.toRingHom,?_,?_⟩
    · have e : E.toRingHom.comp E.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => E.apply_symm_apply x
      rw [show i = sm E.toRingHom from rfl,← sm_comp,e]; exact Spec.map_id _
    · have e : E.symm.toRingHom.comp E.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => E.symm_apply_apply x
      rw [show i = sm E.toRingHom from rfl,← sm_comp,e]; exact Spec.map_id _
  have hi : i ≫ sm (ι d) ≫ gg k = gg k := by
    rw [show i = sm E.toRingHom from rfl,gg,← sm_comp,← sm_comp,
      show E.toRingHom.comp ((ι d).comp (incl k)) = incl k from RingHom.ext hE]
  have : HasCompactification (sm (ι d) ≫ gg k) := by
    rw [show sm (ι d) ≫ gg k = inv i ≫ gg k from (by rw [← hi,IsIso.inv_hom_id_assoc,hi])]
    exact HasCompactification.comp_of_isOpenImmersion _ _
  obtain ⟨e⟩ := isoTotal (Λ₂.{0}) (sm (ι d) ≫ gg k) (gg k) i hi
  obtain ⟨u⟩ := finTotal (Λ₂.{0}) (sm (ι d)) (gg k) (𝟙_ _)
  exact ⟨e ≪≫ u⟩



set_option maxHeartbeats 1000000 in
theorem actualLine (hn : (2:k) ≠ 0) :
    ∃ z : (sing (Λ₂.{0}) _).obj ((b0 k)_*[(AstraGWX.A₂.{0})].obj (𝟙_ (Sheaf (sp k).smallEtaleTopology (AstraGWX.A₂.{0})))) ⟶ ((sing (Λ₂.{0}) _).obj (𝟙_ (Sheaf (aff k (Fin 1)).smallEtaleTopology (AstraGWX.A₂.{0}))))⟦(2:ℤ)⟧,
      IsIso (R(aC k (Fin 1))_![(AstraGWX.A₂.{0})].map z) := by
  let p := aC k (Fin 1)
  let j := jA k
  have hj : j ≫ p = gg k := by
    rw [show j = jG k ≫ base1 k from rfl,Category.assoc,show p = aC k (Fin 1) from rfl,base1_over,jG,← sm_comp]
    rfl
  have : HasCompactification (j ≫ p) := by rw [hj];infer_instance
  obtain ⟨m⟩ := shiftV k 1 hn (ModuleCat.of (Λ₂.{0}) (Λ₂.{0}))
  let s := DerivedCategory.singleFunctor (Sheaf (sp k).smallEtaleTopology (AstraGWX.A₂.{0})) (2:ℤ)
  let e : R(p)_![(AstraGWX.A₂.{0})].obj ((sing (Λ₂.{0}) _).obj (𝟙_ (Sheaf (aff k (Fin 1)).smallEtaleTopology (AstraGWX.A₂.{0})))) ≅ s.obj (𝟙_ (Sheaf (sp k).smallEtaleTopology (AstraGWX.A₂.{0}))) :=
    R(p)_![(AstraGWX.A₂.{0})].mapIso ((sing (Λ₂.{0}) _).mapIso (unitConst (Λ₂.{0}) _)) ≪≫ m ≪≫ s.mapIso (unitConst (Λ₂.{0}) _).symm
  obtain ⟨tr,h,hs⟩ := gmSES k hn
  refine punctClass p (b0 k) (b0_over k) j (kernelJ (b0 k) (Λ₂.{0}) j (punctRange k)) ?_ ?_ hs ?_
  · intro n h
    apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ n).mapIso e)
    rcases h.lt_or_gt with l|g
    · exact DerivedCategory.isZero_of_isGE _ 2 n l
    · exact DerivedCategory.isZero_of_isLE _ 2 n g
  · exact (DerivedCategory.homologyFunctor _ 2).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 2).app (𝟙_ (Sheaf (sp k).smallEtaleTopology (AstraGWX.A₂.{0})))
  · have h : ∀ (f : sp (Gm k) ⟶ sp k) [HasCompactification f], f = gg k →
        Nonempty (R(f)_![(AstraGWX.A₂.{0})].obj ((sing (Λ₂.{0}) _).obj (𝟙_ _)) ≅
          R(f)_![(AstraGWX.A₂.{0})].obj ((sing (Λ₂.{0}) _).obj ((sm (ι (unitX k : Gm k)))_*[(AstraGWX.A₂.{0})].obj (𝟙_ _)))) := by
      intro f _ h
      subst f
      exact gmTotal k
    exact h _ hj

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientN
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite AstraOdd GouGWXOnePointSheafComplex MvPolynomial
namespace AstraOrient
noncomputable section

variable {k T : Type} [Field k] [CommRing T] {n : ℕ}
set_option maxHeartbeats 1200000 in
instance finiteSec (v : Fin n → T) : IsClosedImmersion (sec v) := by
  apply IsClosedImmersion.spec_of_surjective
  exact fun u => ⟨C u,by simp⟩
set_option maxHeartbeats 1200000 in
instance ftbase : LocallyOfFiniteType (base T n) := by
  rw [base,sm,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType T (P T n))
set_option maxHeartbeats 1200000 in
instance compactBase : HasCompactification (base T n) := HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1200000 in
lemma restBase : sm (rest T n) ≫ base T n = base T (n+1) := by
  rw [base,base,← sm_comp]
  apply congrArg sm; ext; simp [rest]
set_option maxHeartbeats 1200000 in
lemma secSteps (v : Fin (n+1) → T) :
    sec (fun i : Fin n => v i.succ) ≫ sm (headEval n (v 0)) = sec v := by
  rw [sec,sec,← sm_comp]
  apply congrArg sm
  apply MvPolynomial.ringHom_ext
  · intro c; simp [headEval]
  · intro i; cases i using Fin.cases <;> simp [headEval]


set_option maxHeartbeats 1200000 in
theorem trSupport {X Y : Scheme} (p q : X ⟶ Y) (b c : Y ⟶ X)
    [HasCompactification p] [HasCompactification q] [IsFinite b] [IsFinite c]
    (t u : ℤ) (hp : p = q) (hb : b = c) (ht : t = u) (h : Supports (Λ₂.{0}) p b t) :
    Supports (Λ₂.{0}) q c u := by subst q; subst c; subst u; exact h
set_option maxHeartbeats 1200000 in
theorem graphZero (v : Fin 0 → T) : Supports (Λ₂.{0}) (base T 0) (sec v) (2*(0:ℤ)) := by
  have e : sec v ≫ base T 0 = 𝟙 _ := by
    rw [sec,base,← sm_comp,show (eval v).comp C = RingHom.id _ from (by ext; simp)]
    exact Spec.map_id _
  have : IsIso (base T 0) := by
    refine ⟨sec v,?_,e⟩
    rw [sec,base,← sm_comp,show C.comp (eval v) = RingHom.id _ from (by
      apply MvPolynomial.ringHom_ext
      · intro x; simp
      · intro i; exact Fin.elim0 i)]
    exact Spec.map_id _
  have h : Supports (Λ₂.{0}) (𝟙 (sp T)) (𝟙 _) (2*(0:ℤ)) := by
    rw [mul_zero]
    let i := (sing (Λ₂.{0}) (sp T)).mapIso ((lowerStarId (AstraGWX.A₂.{0}) (sp T)).app (𝟙_ _)) ≪≫
      (shiftFunctorZero _ ℤ).symm.app _
    exact ⟨i.hom, inferInstance⟩
  have hp : IsPullback (base T 0) (base T 0) (𝟙 _) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  have hb : IsPullback (𝟙 _) (sec v) (𝟙 _) (base T 0) :=
    IsPullback.of_horiz_isIso ⟨by rw [e,Category.comp_id]⟩
  exact pull (Λ₂.{0}) hp hb h
variable [IsAlgClosed k]
set_option maxHeartbeats 1200000 in
theorem graph (σ : k →+* T) (hn : (2:k) ≠ 0) (n : ℕ) (v : Fin n → T) :
    Supports (Λ₂.{0}) (base T n) (sec v) (2*(n:ℤ)) := by
  induction n with
  | zero => exact graphZero v
  | succ n ih =>
    let a := v 0
    have h : IsPullback (sm (coord n σ a)) (sm (rest T n)) (aC k (Fin 1))
        (sm ((C : T →+* P T n).comp σ)) := by
      apply isPullback_SpecMap_of_isPushout
      exact (headPush σ a).flip
    have : IsFinite (sm (headEval n a)) := MorphismProperty.of_isPullback (headSquare σ a) inferInstance
    have : LocallyOfFiniteType (sm (rest T n) ≫ base T n) := by rw [restBase]; infer_instance
    have : LocallyOfFiniteType (sm (rest T n)) := locallyOfFiniteType_of_comp _ (base T n)
    have : HasCompactification (sm (rest T n)) := HasCompactification.of_isQuasiAffine _
    have : HasCompactification (sm (rest T n) ≫ base T n) := by rw [restBase]; infer_instance
    have ht := pull (Λ₂.{0}) h (headSquare σ a) (n:=2) (actualLine k hn)
    have hw := tower (Λ₂.{0}) (head_retract a) ht (ih (fun i => v i.succ))
    exact trSupport _ _ _ _ _ _ restBase (secSteps v) (by omega) hw

end
end AstraOrient


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientPair
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraK2 GouGWXOnePointSheafComplex
namespace AstraOrient
noncomputable section

universe gouIAstraOrientPair0u gouIAstraOrientPair0v
noncomputable local instance gouUniqueAstraOrientPairAlias1 (coeff : Type gouIAstraOrientPair0v) [Category.{gouIAstraOrientPair0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientPair0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientPair0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance gouUniqueAstraOrientPairAlias2 (coeff : Type gouIAstraOrientPair0v) [Category.{gouIAstraOrientPair0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientPair0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientPair0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg


set_option maxHeartbeats 1350000 in
theorem pair {U X W S : Scheme}
    {q : W ⟶ U} {x : W ⟶ X} {b : U ⟶ W} {f : U ⟶ S} {p : X ⟶ S} {j : U ⟶ X}
    [IsOpenImmersion j] [QuasiCompact j] [IsFinite b]
    [HasCompactification x] [QuasiCompact x] [HasCompactification p]
    [HasCompactification f] [HasCompactification q] [HasCompactification (q ≫ f)]
    (sq : IsPullback q x f p) (hb : b ≫ x = j) {t : ℤ} (h : Supports (Λ₂.{0}) q b t) :
    ∃ z : (sing (Λ₂.{0}) X).obj ((j)_!open[(AstraGWX.A₂.{0})].obj (𝟙_ _)) ⟶
      (L((p)^*[(AstraGWX.A₂.{0})]).obj (R(f)_![(AstraGWX.A₂.{0})].obj ((sing (Λ₂.{0}) U).obj (𝟙_ _))))⟦t⟧,
        IsIso (R(p)_![(AstraGWX.A₂.{0})].map z) := by
  subst j
  obtain ⟨z,hz⟩ := h
  have : HasCompactification (x ≫ p) := HasCompactification.of_eq sq.w
  have hx : IsIso (R(p)_![(AstraGWX.A₂.{0})].map (R(x)_![(AstraGWX.A₂.{0})].map z)) := by
    apply (compMap (Λ₂.{0}) x p z).mp
    have hh : ∀ (g : W ⟶ S) [HasCompactification g], g = q ≫ f → IsIso (R(g)_![(AstraGWX.A₂.{0})].map z) := by
      intro g _ he
      subst g
      exact (compMap (Λ₂.{0}) q f z).mpr (by infer_instance)
    exact hh _ sq.w.symm
  have : HasCompactification (b ≫ x) :=
    ⟨⟨⟨X,𝟙 _,b ≫ x,(Category.comp_id _).symm,inferInstance,inferInstance⟩⟩⟩
  obtain ⟨u⟩ := finTotal (Λ₂.{0}) b x (𝟙_ _)
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap (Λ₂.{0}) sq
  let v := (asIso (rightDerivedLowerShriekBaseChangeMap (Λ₂.{0}) sq)).app ((sing (Λ₂.{0}) U).obj (𝟙_ _))
  let w := (leftDerivedUpperStarIsoMapDerivedCategory (AstraGWX.A₂.{0}) q).app ((sing (Λ₂.{0}) U).obj (𝟙_ _)) ≪≫
    (((q)^*[(AstraGWX.A₂.{0})]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (sing (Λ₂.{0}) W).mapIso (Functor.Monoidal.εIso (q)^*[(AstraGWX.A₂.{0})]).symm
  let a := (openPush (Λ₂.{0}) (b ≫ x) (𝟙_ _)).symm ≪≫ u
  let c := (R(x)_![(AstraGWX.A₂.{0})].commShiftIso t).app ((sing (Λ₂.{0}) W).obj (𝟙_ _)) ≪≫
    (shiftFunctor _ t).mapIso (v ≪≫ R(x)_![(AstraGWX.A₂.{0})].mapIso w).symm
  exact ⟨a.hom ≫ R(x)_![(AstraGWX.A₂.{0})].map z ≫ c.hom,by simp only [Functor.map_comp];infer_instance⟩

open MvPolynomial in
set_option maxHeartbeats 1350000 in
theorem specPair {k T : Type} [Field k] [IsAlgClosed k] [CommRing T] (hn : (2:k) ≠ 0) {n : ℕ}
    (j : sp T ⟶ aff k (Fin n)) [IsOpenImmersion j] [HasCompactification (j ≫ aC k (Fin n))] :
    ∃ z : (sing (Λ₂.{0}) _).obj ((j)_!open[(AstraGWX.A₂.{0})].obj (𝟙_ _)) ⟶
      (L((aC k (Fin n))^*[(AstraGWX.A₂.{0})]).obj (R(j ≫ aC k (Fin n))_![(AstraGWX.A₂.{0})].obj
        ((sing (Λ₂.{0}) _).obj (𝟙_ _))))⟦2*(n:ℤ)⟧,
        IsIso (R(aC k (Fin n))_![(AstraGWX.A₂.{0})].map z) := by
  let φ : P k n →+* T := ev j
  let σ := φ.comp C
  let v := fun i : Fin n => φ (X i)
  let x := sm (MvPolynomial.map σ (σ:=Fin n))
  let f := j ≫ aC k (Fin n)
  have hs : sm σ = f := by rw [show σ = φ.comp C from rfl,sm_comp,show sm φ = j from sm_ev j]; rfl
  have sq : IsPullback (base T n) x f (aC k (Fin n)) := by
    rw [← hs]
    apply isPullback_SpecMap_of_isPushout
    exact basePush σ n
  have hb : sec v ≫ x = j := by
    change sm (eval v) ≫ sm (MvPolynomial.map σ) = j
    rw [← sm_comp,show (eval v).comp (MvPolynomial.map σ) = φ from (by
      apply MvPolynomial.ringHom_ext <;> intro a <;> simp [v,σ])]
    exact sm_ev j
  have := ftC k (Fin n)
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (j ≫ aC k (Fin n)))
  have : LocallyOfFiniteType (x ≫ aC k (Fin n)) := by rw [← sq.w];infer_instance
  have : LocallyOfFiniteType x := locallyOfFiniteType_of_comp _ (aC k (Fin n))
  have : HasCompactification x := HasCompactification.of_isQuasiAffine _
  have : HasCompactification (base T n ≫ f) := HasCompactification.of_isQuasiAffine _
  exact pair sq hb (graph σ hn n v)

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagSource
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section

variable (R : Type 1) [CommRing R] [Finite R] {X Y W : Scheme.{0}}


universe gouIAstraDiagSource0u gouIAstraDiagSource0v
noncomputable local instance gouUniqueAstraDiagSourceAlias1 (coeff : Type gouIAstraDiagSource0v) [Category.{gouIAstraDiagSource0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagSource0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagSource0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance gouUniqueAstraDiagSourceAlias2 (coeff : Type gouIAstraDiagSource0v) [Category.{gouIAstraDiagSource0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagSource0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagSource0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg

set_option maxHeartbeats 1600000 in
theorem sectPush (s : X ⟶ W) (q : W ⟶ X) [IsFinite s] [HasCompactification q]
    (h : s ≫ q = 𝟙 X) : Nonempty (R(s)_![(ModuleCat.{1} R)] ⋙ R(q)_![(ModuleCat.{1} R)] ≅ 𝟭 _) := by
  have : HasCompactification (s ≫ q) := by rw [h]; infer_instance
  obtain ⟨c⟩ := nonempty_iso_rightDerivedLowerShriek_comp R s q
  have hh : ∀ (t : X ⟶ X) [HasCompactification t], t = 𝟙 X → Nonempty (R(t)_![(ModuleCat.{1} R)] ≅ 𝟭 _) := by
    intro t _ ht
    subst t
    exact ⟨rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} R) (𝟙 X) ≪≫ rightDerivedLowerStarIdIso R X⟩
  exact ⟨c.symm ≪≫ (hh _ h).some⟩
set_option maxHeartbeats 1600000 in
theorem diagSrc (s : X ⟶ W) (d q : W ⟶ X) [IsFinite s] [HasCompactification q]
    (h : s ≫ q = 𝟙 X) (h' : s ≫ d = 𝟙 X) :
    Nonempty (L((d)^*[(ModuleCat.{1} R)]) ⋙ (derivedTensor (ModuleCat.{1} R) W).obj (R(s)_![(ModuleCat.{1} R)].obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)) ⋙ R(q)_![(ModuleCat.{1} R)] ≅ 𝟭 _) := by
  obtain ⟨e⟩ := sectPush R s q h
  obtain ⟨pf⟩ := nonempty_iso_derivedTensor_obj_rightDerivedLowerShriek (ModuleCat.{1} R) s ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)
    (fun M => hasProjectionFormula_of_finite R s _ M)
  let a : L((d)^*[(ModuleCat.{1} R)]) ⋙ L((s)^*[(ModuleCat.{1} R)]) ≅ 𝟭 _ :=
    (leftDerivedUpperStarComp (ModuleCat.{1} R) s d (𝟙 _) h'.symm).symm ≪≫
    leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} R) (𝟙 X) ≪≫
    Functor.mapDerivedCategoryNatIso (Etale.upperStarId (ModuleCat.{1} R) X) ≪≫ Functor.mapDerivedCategoryIdIso _
  let u := derivedTensorLeftUnitorNatIso (ModuleCat.{1} R) X
  let b := pf ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight u _ ≪≫ Functor.leftUnitor _)
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight b _ ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a _ ≪≫ Functor.leftUnitor _ ≪≫ e⟩
set_option maxHeartbeats 1600000 in
theorem diagUnit (d : W ⟶ X) :
    Nonempty ((derivedTensor (ModuleCat.{1} R) W).flip.obj (L((d)^*[(ModuleCat.{1} R)]).obj ((fun x => 𝟙_ (DerivedCategoryModule R x)) X)) ≅ 𝟭 _) := by
  obtain ⟨f⟩ := nonempty_iso_derivedTensor_flip (ModuleCat.{1} R) W
  exact ⟨(derivedTensor (ModuleCat.{1} R) W).flip.mapIso (leftDerivedUpperStarUnitIso (ModuleCat.{1} R) d) ≪≫
    f.symm.app _ ≪≫ derivedTensorLeftUnitorNatIso (ModuleCat.{1} R) W⟩
set_option maxHeartbeats 1600000 in
def unitSing (X : Scheme.{0}) : ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) ≅ (sing R X).obj (𝟙_ _) :=
  unitIsoSingleFunctorConstantSheaf R X ≪≫ (sing R X).mapIso (unitConst R X).symm



end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagTarget
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section

variable (R : Type 1) [CommRing R] [Finite R] {X Y W : Scheme.{0}}


universe gouIAstraDiagTarget0u gouIAstraDiagTarget0v
noncomputable local instance gouUniqueAstraDiagTargetAlias1 (coeff : Type gouIAstraDiagTarget0v) [Category.{gouIAstraDiagTarget0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagTarget0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagTarget0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance gouUniqueAstraDiagTargetAlias2 (coeff : Type gouIAstraDiagTarget0v) [Category.{gouIAstraDiagTarget0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagTarget0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagTarget0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg

section
noncomputable local instance {Cg : Type*} [Category Cg] (Jg : GrothendieckTopology Cg)
    (Ag : Type*) [Category Ag] [MonoidalCategory Ag]
    [(Jg.W (A := Ag)).IsMonoidal] [HasWeakSheafify Jg Ag] :
    MonoidalCategory (Sheaf Jg Ag) := Sheaf.monoidalCategory Jg Ag
set_option maxHeartbeats 1600000 in
def shiftLeft (X : Scheme.{0}) (t : ℤ) :
    (derivedTensor (ModuleCat.{1} R) X).obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) X)⟦t⟧) ≅ shiftFunctor (DerivedCategoryModule R X) t :=
  R8.Wave3.shiftedLeftUnit (DerivedCategoryModule R X) t

end

variable {p : X ⟶ Y} {d q : W ⟶ X} [HasCompactification p] [HasCompactification q] [QuasiCompact q]
set_option maxHeartbeats 1600000 in
theorem diagTgt (sq : IsPullback d q p p) (t : ℤ) :
    Nonempty (L((d)^*[(ModuleCat.{1} R)]) ⋙ (derivedTensor (ModuleCat.{1} R) W).obj (((fun x => 𝟙_ (DerivedCategoryModule R x)) W)⟦t⟧) ⋙ R(q)_![(ModuleCat.{1} R)] ≅
      R(p)_![(ModuleCat.{1} R)] ⋙ L((p)^*[(ModuleCat.{1} R)]) ⋙ shiftFunctor _ t) := by
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap R sq
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap R sq)).symm
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (shiftLeft R W t) _ ≪≫
      (R(q)_![(ModuleCat.{1} R)].commShiftIso t)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _⟩

set_option maxHeartbeats 1600000 in
theorem diagInject (sq : IsPullback d q p p) {s : X ⟶ W} [IsFinite s]
    (h : s ≫ q = 𝟙 X) (h' : s ≫ d = 𝟙 X) (hs : Supports R q s 2)
    (K : DerivedCategoryModule R X) :
    Function.Injective (R(p)_![(ModuleCat.{1} R)].map (X := K) (Y := (sing R X).obj (𝟙_ _))) := by
  obtain ⟨z,hz⟩ := hs
  let a := R(s)_![(ModuleCat.{1} R)].mapIso (unitSing R X) ≪≫ propPush R s (𝟙_ _)
  let b := (shiftFunctor _ (2:ℤ)).mapIso (unitSing R W).symm
  let v := a.hom ≫ z ≫ b.hom
  have hv : IsIso (R(q)_![(ModuleCat.{1} R)].map v) := by
    dsimp only [v]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  intro f g he
  apply (cancel_mono (unitSing R X).inv).mp
  exact diagDetect (R(p)_![(ModuleCat.{1} R)]) (L((p)^*[(ModuleCat.{1} R)]) ⋙ shiftFunctor _ (2:ℤ)) (L((d)^*[(ModuleCat.{1} R)])) (R(q)_![(ModuleCat.{1} R)])
    (derivedTensor (ModuleCat.{1} R) W) v hv ((fun x => 𝟙_ (DerivedCategoryModule R x)) X) (diagUnit R d).some (diagSrc R s d q h h').some
      (diagTgt R sq 2).some (by rw [Functor.map_comp,Functor.map_comp,he])

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagJoint
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





universe gouIAstraDiagJoint0u gouIAstraDiagJoint0v
noncomputable local instance gouUniqueAstraDiagJointAlias1 (coeff : Type gouIAstraDiagJoint0v) [Category.{gouIAstraDiagJoint0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagJoint0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagJoint0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance gouUniqueAstraDiagJointAlias2 (coeff : Type gouIAstraDiagJoint0v) [Category.{gouIAstraDiagJoint0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagJoint0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagJoint0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
noncomputable local instance gouUniqueAstraDiagJointAlias3 (coeff : Type gouIAstraDiagJoint0v) [Category.{gouIAstraDiagJoint0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraDiagJoint0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraDiagJoint0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
variable {X Y Z : Scheme.{0}} (p : X ⟶ Y) (b : Y ⟶ X) (j : Z ⟶ X)
    [HasCompactification p] [IsClosedImmersion b] [IsOpenImmersion j]
set_option maxHeartbeats 1600000 in
private theorem starSect (s : Y ⟶ X) (q : X ⟶ Y) [IsFinite s] [HasCompactification q]
    (h : s ≫ q = 𝟙 Y) : Nonempty (R((s)_*[(ModuleCat.{1} (AstraPower.R 0))]) ⋙ R(q)_![(ModuleCat.{1} (AstraPower.R 0))] ≅ 𝟭 _) := by
  have : HasCompactification (s ≫ q) := by rw [h]; infer_instance
  obtain ⟨c⟩ := nonempty_iso_rightDerivedLowerShriek_comp (AstraPower.R 0) s q
  have hh : ∀ (t : Y ⟶ Y) [HasCompactification t], t = 𝟙 Y → Nonempty (R(t)_![(ModuleCat.{1} (AstraPower.R 0))] ≅ 𝟭 _) := by
    intro t _ ht
    subst t
    exact ⟨rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} (AstraPower.R 0)) (𝟙 Y) ≪≫ rightDerivedLowerStarIdIso (AstraPower.R 0) Y⟩
  exact ⟨Functor.isoWhiskerRight (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} (AstraPower.R 0)) s).symm _ ≪≫ c.symm ≪≫ (hh _ h).some⟩
set_option maxHeartbeats 1600000 in
theorem jointDetect (hb : b ≫ p = 𝟙 Y) (hr : Set.range b.base = (Set.range j.base)ᶜ)
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))}
    (φ : K ⟶ L) (hp : IsIso (R(p)_![(ModuleCat.{1} (AstraPower.R 0))].map φ)) (hj : IsIso (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).map φ)) : IsIso φ := by
  obtain ⟨C,u,w,ht⟩ := distinguished_cocone_triangle₁ φ
  have hh := (Triangle.isZero₁_iff_isIso₂ _ (R(p)_![(ModuleCat.{1} (AstraPower.R 0))].map_distinguished _ ht)).2 hp
  have hz := (Triangle.isZero₁_iff_isIso₂ _ (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).map_distinguished _ ht)).2 hj
  obtain ⟨t,h⟩ := exists_distTriang_openClosed (ModuleCat.{1} (AstraPower.R 0)) j b hr C
  have hi : IsIso ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b).unit.app C) :=
    (Triangle.isZero₁_iff_isIso₂ _ h).mp (D((j)_!open[(ModuleCat.{1} (AstraPower.R 0))]).map_isZero hz)
  let e := asIso ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b).unit.app C)
  obtain ⟨c⟩ := starSect b p hb
  let i : R(p)_![(ModuleCat.{1} (AstraPower.R 0))].obj C ≅ D((b)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj C :=
    R(p)_![(ModuleCat.{1} (AstraPower.R 0))].mapIso e ≪≫ c.app _
  have hz' : IsZero (D((b)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj C) := IsZero.of_iso hh i.symm
  exact (Triangle.isZero₁_iff_isIso₂ _ ht).mp ((R((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).map_isZero hz').of_iso e)

set_option maxHeartbeats 1600000 in
theorem openCounit (j : Z ⟶ X) [IsOpenImmersion j] :
    IsIso (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).counit := by
  let a := mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j
  have : IsIso a.counit :=
    (Adjunction.Triple.mk (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j)
      a).isIso_unit_iff_isIso_counit.1 inferInstance
  have := a.fullyFaithfulROfIsIsoCounit.full
  have := a.fullyFaithfulROfIsIsoCounit.faithful
  exact (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).counit_isIso_of_R_fully_faithful
set_option maxHeartbeats 1600000 in
theorem isoViaEq {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y} (h : f = g) [IsIso g] : IsIso f := by
  rw [h]; infer_instance
set_option maxHeartbeats 1600000 in
theorem openBCpart {T S : Scheme.{0}} {g : T ⟶ S} [IsOpenImmersion g]
    {x : X ⟶ S} {t : Z ⟶ T} (sq : IsPullback t j g x)
    (K : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) :
    IsIso (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).map ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app K)) := by
  have := openCounit g
  have := openCounit j
  rw [← NatIso.isIso_map_iff (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) j)]
  let c := (derivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).counit.app (L((t)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj K)
  have e := derivedUpperStar_map_derivedBaseChangeMap_app_counit (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq K
  have hi : IsIso (L((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).map ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app K) ≫ c) := by
    exact isoViaEq e
  exact IsIso.of_isIso_comp_right _ c


omit [IsClosedImmersion b] in
set_option maxHeartbeats 1600000 in
theorem fromSupport (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (B : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) (M : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
    (n : ℤ) : Subsingleton ((R((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj B)⟦n⟧ ⟶ R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj M) := by
  have hz := isZero_mapDerivedCategoryUpperStar_obj_rightDerivedLowerStar_of_disjoint_range (ModuleCat.{1} (AstraPower.R 0)) j b
    (by rw [hr]; exact disjoint_compl_right) B
  have hz' := ((shiftFunctor _ n).map_isZero hz).of_iso ((D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).commShiftIso n).app _)
  have : Subsingleton (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((R((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj B)⟦n⟧) ⟶ M) := ⟨hz'.eq_of_src⟩
  exact ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).homEquiv _ _).symm.subsingleton
set_option maxHeartbeats 1600000 in
theorem punctZero (hb : b ≫ p = 𝟙 Y) (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (supp : Supports (AstraPower.R 0) p b 2)
    (hi : ∀ K, Function.Injective (R(p)_![(ModuleCat.{1} (AstraPower.R 0))].map (X := K) (Y := (sing (AstraPower.R 0) X).obj (𝟙_ _)))) :
    IsZero (R(p)_![(ModuleCat.{1} (AstraPower.R 0))].obj (R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj ((sing (AstraPower.R 0) Z).obj (𝟙_ _)))) := by
  let I := (sing (AstraPower.R 0) X).obj (𝟙_ _)
  let N := (sing (AstraPower.R 0) Y).obj (𝟙_ _)
  let B := R((b)_*[(ModuleCat.{1} (AstraPower.R 0))])
  let F := R(p)_![(ModuleCat.{1} (AstraPower.R 0))]
  obtain ⟨C,u,w,ht,hc⟩ := starFiber j b hr I
  let eC := asIso ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b).unit.app C)
  let T := Triangle.mk u ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).unit.app I) w
  obtain ⟨z,hz⟩ := supp
  let r := (rightDerivedFunctorLowerStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) b).app N ≪≫
    (((b)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app (𝟙_ _)
  let z' : (B.obj N)⟦(-2:ℤ)⟧ ⟶ I :=
    ((shiftFunctor _ (-2:ℤ)).mapIso r).hom ≫ z⟦(-2:ℤ)⟧' ≫
      ((shiftFunctorAdd' _ (2:ℤ) (-2:ℤ) 0 (by decide)).symm.app I).hom ≫
      (shiftFunctorZero _ ℤ).hom.app I
  have hz₀ : IsIso (F.map (z⟦(-2:ℤ)⟧')) :=
    (NatIso.isIso_map_iff (F.commShiftIso (-2:ℤ)) z).2
      (show IsIso ((shiftFunctor _ (-2:ℤ)).map (F.map z)) from inferInstance)
  have hz' : IsIso (F.map z') := by dsimp only [z']; simp only [Functor.map_comp];infer_instance
  obtain ⟨c⟩ := starSect b p hb
  have hh : Subsingleton (C⟦(1:ℤ)⟧ ⟶ T.obj₃) := by
    have hx := fromSupport b j hr (D((b)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj C) (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj I) 1
    exact @Equiv.subsingleton _ _ (Iso.homCongr ((shiftFunctor _ (1:ℤ)).mapIso eC) (Iso.refl T.obj₃)) hx
  have hh' : IsIso (F.map T.mor₁) := supportDetect F T ht z' hz' (hi _)
    (sectionFull F B c eC ((B.commShiftIso (-2:ℤ)).app N).symm)
    (fromSupport b j hr N _ (-2)) hh
  let e := (((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app (𝟙_ _) ≪≫
    (sing (AstraPower.R 0) Z).mapIso (Functor.Monoidal.εIso (j)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm
  exact IsZero.of_iso ((Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished T ht)).2 hh')
    (F.mapIso (R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso e.symm))

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmOrd
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraK2 AstraGWX AstraOdd AstraHermite
namespace AstraOrient
noncomputable section

variable (k : Type) [Field k]
set_option maxHeartbeats 1600000 in
lemma zeroStd :
    b0 k ≫ (stdIso k 1).hom = AffineSpace.zeroSection (ULift.{0} (Fin 1)) (Spec (.of k)) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, (stdCart k 1).w,Category.comp_id, b0_over, AffineSpace.zeroSection_over]
  · intro i
    rw [b0_eval, AffineSpace.zeroSection_appTop_coord]
    let f := MvPolynomial.rename (R:=k) (ULift.down : ULift.{0} (Fin 1) → Fin 1)
    let v := MvPolynomial.eval (R:=k) (fun _ : Fin 1 => (0:k))
    have hh : sec (fun _ : Fin 1 => (0:k)) ≫ (stdIso k 1).hom =
        sm (v.comp f.toRingHom) ≫ (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (.of k)).inv := by
      rw [sm_comp, Category.assoc, stdIso, Iso.trans_hom, Iso.symm_hom]
      rfl
    rw [hh, sm, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply, ConcreteCategory.hom_ofHom]
    simp [v,f]
set_option maxHeartbeats 1600000 in
lemma punctBase : Set.range (jA k).base = (Set.range (b0 k).base)ᶜ := by
  rw [punctRange, Scheme.Opens.range_ι]
  rfl
set_option maxHeartbeats 1600000 in
lemma punctStd : Set.range (jA k ≫ (stdIso k 1).hom).base =
    (Set.range (AffineSpace.zeroSection (ULift.{0} (Fin 1)) (Spec (.of k))).base)ᶜ := by
  rw [← zeroStd k]
  let e := (stdIso k 1).hom
  change Set.range (e.base ∘ (jA k).base) = (Set.range (e.base ∘ (b0 k).base))ᶜ
  rw [Set.range_comp, Set.range_comp, punctBase,
      Set.image_compl_eq (show Function.Bijective e.base from e.homeomorph.bijective)]
variable [IsAlgClosed k]
set_option maxHeartbeats 1600000 in
theorem gmCard (hn : (2:k) ≠ 0) : Nat.card (Sheaf.H ((sp (Gm k)).constantZMod 2) 1) = 2 := by
  let X := sp (Gm k)
  let j := jA k ≫ (stdIso k 1).hom
  have hn' : ((2:ℕ) : k) ≠ 0 := by simpa using hn
  have : NeZero ((2:ℕ) : k) := ⟨hn'⟩
  obtain ⟨-, -, ζ, hζ, -⟩ := IsSepClosed.exists_isPrimitiveRoot.{0,0} k 2
  let z := X.constantZModIsoRootsOfUnitySheaf 2 (gg k) hζ
  have hu : IsUnit ((2:ℕ) : Γ(X, ⊤)) := by simpa only [map_natCast] using hn'.isUnit.map ((gg k).structureRingHom k)
  obtain ⟨hk, hx, -⟩ := X.exact_sheafH_rootsOfUnitySheaf_one 2 hu
  have : Subsingleton X.Pic := AffineSpace.subsingleton_pic_of_range_eq_compl_zeroSection j (punctStd k)
  have : Subsingleton X.CohomologicalPicardGroup := (Pic.toCohomologicalPicardGroup _).symm.subsingleton
  have hs : Function.Surjective (X.kummerδ₀ 2 hu) := fun y => (hx y).1 (Subsingleton.elim _ _)
  have hp (c : kˣ) : ∃ d : kˣ, d ^ (2:ℕ) = c := by
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (c:k) (by decide : 0 < 2)
    have hd0 : d ≠ 0 := fun h => c.ne_zero (by rw [← hd,h,zero_pow (by decide : (2:ℕ) ≠ 0)])
    exact ⟨Units.mk0 d hd0,Units.ext (by simpa using hd)⟩
  obtain ⟨e,-⟩ := AffineSpace.exists_unitsCokernelAddEquiv_zmod j (punctStd k) 2 hp
  let d := ((QuotientAddGroup.quotientKerEquivOfSurjective _ hs).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by rw [hk]))).trans e
  let t := ((Sheaf.functorH _ 1).mapIso z).addCommGroupIsoToAddEquiv.trans d
  exact (Nat.card_congr t.toEquiv).trans (by simp)

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineGraph
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AstraOdd AstraHermite
open AlgebraicGeometry.Scheme
variable {k : Type} [Field k] [IsAlgClosed k]
   {X Y : Scheme.{0}} {a : X ⟶ aff k (Fin 1)} {p : X ⟶ Y} {f : Y ⟶ Spec (.of k)}
set_option maxHeartbeats 1600000 in
theorem diagonalOfLine (hclass : Supports (AstraPower.R 0) (aC k (Fin 1)) (b0 k) 2) (sq : IsPullback a p (aC k (Fin 1)) f)
    [IsSeparated p] [HasCompactification (pullback.snd p p)] [QuasiCompact p] :
    Supports (AstraPower.R 0) (pullback.snd p p) (pullback.diagonal p) 2 := by
  let V := Spec (.of k)
  let P := AffineSpace (ULift.{0} (Fin 1)) V ↘ V
  let e := stdIso k 1
  let z := AffineSpace.zeroSection (ULift.{0} (Fin 1)) V
  let Q := pullback.snd p p
  let D := pullback.fst p p
  let δ := pullback.diagonal p
  have hp : IsPullback (a ≫ e.hom) p P f := by
    simpa only [Category.comp_id] using sq.paste_horiz (stdCart k 1)
  have ht := (IsPullback.of_hasPullback p p).paste_horiz hp
  have hq : δ ≫ Q = 𝟙 _ := by simp [δ,Q]
  have hd : δ ≫ D ≫ a ≫ e.hom = a ≫ e.hom := by simp [δ,D]
  obtain ⟨v,hv,hz⟩ := translation (a ≫ e.hom) z (AffineSpace.zeroSection_over _ _)
    (AffineSpace.zeroSection_appTop_coord _ _) ht δ hd hq
  have hp' : IsPullback e.inv P (aC k (Fin 1)) (𝟙 V) := by
    apply IsPullback.of_horiz_isIso
    constructor
    apply (cancel_epi e.hom).mp
    rw [Category.comp_id,Iso.hom_inv_id_assoc]
    exact ((stdCart k 1).w.trans (Category.comp_id _)).symm
  have hx : IsPullback (v ≫ e.inv) Q (aC k (Fin 1)) (p ≫ f) := by
    simpa only [V,Category.comp_id] using hv.paste_horiz hp'
  have hw : (p ≫ f) ≫ b0 k = δ ≫ v ≫ e.inv := by
    rw [← Category.assoc δ,← hz.w,Category.assoc (p ≫ f),show z = b0 k ≫ e.hom from (zeroStd k).symm,
      Category.assoc (b0 k), Iso.hom_inv_id,Category.comp_id]
  have hy : IsPullback (p ≫ f) δ (b0 k) (v ≫ e.inv) := by
    refine IsPullback.of_bot ?_ hw hx
    rw [hq,b0_over]
    exact IsPullback.id_vert _
  exact pull (AstraPower.R 0) hx hy hclass

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineTotal
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AstraOdd AstraHermite AstraK2
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{0}} {a : X ⟶ aff k (Fin 1)} {p : X ⟶ Y} {f : Y ⟶ Spec (.of k)}
    {e : Z ⟶ sp (Gm k)} {j : Z ⟶ X}
set_option maxHeartbeats 1600000 in
theorem diagBaseChangeOfLine (hclass : Supports (AstraPower.R 0) (aC k (Fin 1)) (b0 k) 2) (sq : IsPullback a p (aC k (Fin 1)) f)
    (hj : IsPullback e j (jA k) a) :
    IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) hj.toCommSq).app ((sing (AstraPower.R 0) _).obj (𝟙_ _))) := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj inferInstance
  have : IsAffineHom p := MorphismProperty.of_isPullback sq inferInstance
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback sq (ftC k (Fin 1))
  have : HasCompactification p := HasCompactification.of_isPullback sq
  let b := sq.lift (f ≫ b0 k) (𝟙 Y) (by rw [Category.assoc,b0_over,Category.comp_id,Category.id_comp])
  have hb : b ≫ p = 𝟙 Y := sq.lift_snd _ _ _
  have sb : IsPullback f b (b0 k) a := by
    refine IsPullback.of_bot ?_ (sq.lift_fst _ _ _).symm sq
    rw [hb,b0_over]
    exact IsPullback.id_vert _
  have : IsClosedImmersion b := MorphismProperty.of_isPullback sb inferInstance
  have hr : Set.range b.base = (Set.range j.base)ᶜ := by
    have h₁ := Scheme.image_preimage_eq_of_isPullback sb Set.univ
    have h₂ := Scheme.image_preimage_eq_of_isPullback hj Set.univ
    simp only [Set.preimage_univ,Set.image_univ] at h₁ h₂
    rw [h₁,h₂,punctBase,Set.preimage_compl,compl_compl]
  refine jointDetect p b j hb hr _ ?_ (openBCpart j hj _)
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap (AstraPower.R 0) sq
  let K := (sing (AstraPower.R 0) _).obj (𝟙_ (Sheaf (sp (Gm k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
  let B := R((jA k)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj K
  have z₀ : IsZero (R(aC k (Fin 1))_![(ModuleCat.{1} (AstraPower.R 0))].obj B) := by
    have := ftC k (Fin 1)
    let P := aC k (Fin 1)
    have : HasCompactification (pullback.snd P P) := HasCompactification.of_isQuasiAffine _
    have h := diagonalOfLine hclass (IsPullback.id_horiz P)
    exact punctZero P (b0 k) (jA k) (b0_over k) (by rw [punctBase,compl_compl]) hclass
      (diagInject (AstraPower.R 0) (IsPullback.of_hasPullback P P) (s := pullback.diagonal P) (by simp) (by simp) h)
  have zl := ((L((f)^*[(ModuleCat.{1} (AstraPower.R 0))])).map_isZero z₀).of_iso
    ((asIso (rightDerivedLowerShriekBaseChangeMap (AstraPower.R 0) sq)).symm.app B)
  have : HasCompactification (pullback.snd p p) := HasCompactification.of_isPullback (IsPullback.of_hasPullback p p)
  have dz := diagonalOfLine hclass sq
  have z' := punctZero p b j hb hr (pull (AstraPower.R 0) sq sb hclass)
    (diagInject (AstraPower.R 0) (IsPullback.of_hasPullback p p) (s := pullback.diagonal p) (by simp) (by simp) dz)
  let i := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) e).app K ≪≫
    (((e)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (sing (AstraPower.R 0) Z).mapIso (Functor.Monoidal.εIso (e)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm
  have zr := z'.of_iso (R(p)_![(ModuleCat.{1} (AstraPower.R 0))].mapIso (R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso i))
  exact IsZero.isIso zl zr _

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineProduct
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraOrient


set_option maxHeartbeats 1800000 in
theorem productUniversalOfLine {k : Type} [Field k] [IsAlgClosed k] (hclass : Supports (AstraPower.R 0) (AstraHermite.aC k (Fin 1)) (AstraOdd.b0 k) 2) :
    AstraClean.ProductBC (AstraOdd.jA k) := by
  intro X Y a p f _ _ sq Z e j hj
  unfold AstraClean.BC
  rw [Etale.baseChange_eq_derivedBaseChangeMapPlus]
  exact (Etale.isIso_derivedBaseChangeMap_app_ι_obj_iff (ModuleCat.{1} (AstraPower.R 0))
    hj.toCommSq (AstraClean.ptUnit _)).mp (diagBaseChangeOfLine hclass sq hj)

end AstraOrient
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagGraph
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AstraOdd AstraHermite
open AlgebraicGeometry.Scheme
variable {k : Type} [Field k] [IsAlgClosed k]
   {X Y : Scheme.{0}} {a : X ⟶ aff k (Fin 1)} {p : X ⟶ Y} {f : Y ⟶ Spec (.of k)}
set_option maxHeartbeats 1600000 in
theorem diagonalClass (hn : (2:k) ≠ 0) (sq : IsPullback a p (aC k (Fin 1)) f)
    [IsSeparated p] [HasCompactification (pullback.snd p p)] [QuasiCompact p] :
    Supports (AstraPower.R 0) (pullback.snd p p) (pullback.diagonal p) 2 := by
  let V := Spec (.of k)
  let P := AffineSpace (ULift.{0} (Fin 1)) V ↘ V
  let e := stdIso k 1
  let z := AffineSpace.zeroSection (ULift.{0} (Fin 1)) V
  let Q := pullback.snd p p
  let D := pullback.fst p p
  let δ := pullback.diagonal p
  have hp : IsPullback (a ≫ e.hom) p P f := by
    simpa only [Category.comp_id] using sq.paste_horiz (stdCart k 1)
  have ht := (IsPullback.of_hasPullback p p).paste_horiz hp
  have hq : δ ≫ Q = 𝟙 _ := by simp [δ,Q]
  have hd : δ ≫ D ≫ a ≫ e.hom = a ≫ e.hom := by simp [δ,D]
  obtain ⟨v,hv,hz⟩ := translation (a ≫ e.hom) z (AffineSpace.zeroSection_over _ _)
    (AffineSpace.zeroSection_appTop_coord _ _) ht δ hd hq
  have hp' : IsPullback e.inv P (aC k (Fin 1)) (𝟙 V) := by
    apply IsPullback.of_horiz_isIso
    constructor
    apply (cancel_epi e.hom).mp
    rw [Category.comp_id,Iso.hom_inv_id_assoc]
    exact ((stdCart k 1).w.trans (Category.comp_id _)).symm
  have hx : IsPullback (v ≫ e.inv) Q (aC k (Fin 1)) (p ≫ f) := by
    simpa only [V,Category.comp_id] using hv.paste_horiz hp'
  have hw : (p ≫ f) ≫ b0 k = δ ≫ v ≫ e.inv := by
    rw [← Category.assoc δ,← hz.w,Category.assoc (p ≫ f),show z = b0 k ≫ e.hom from (zeroStd k).symm,
      Category.assoc (b0 k), Iso.hom_inv_id,Category.comp_id]
  have hy : IsPullback (p ≫ f) δ (b0 k) (v ≫ e.inv) := by
    refine IsPullback.of_bot ?_ hw hx
    rw [hq,b0_over]
    exact IsPullback.id_vert _
  exact pull (AstraPower.R 0) hx hy (actualLine k hn)

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDiagTotal
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





open AstraOdd AstraHermite AstraK2
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Scheme.{0}} {a : X ⟶ aff k (Fin 1)} {p : X ⟶ Y} {f : Y ⟶ Spec (.of k)}
    {e : Z ⟶ sp (Gm k)} {j : Z ⟶ X}
set_option maxHeartbeats 1600000 in
theorem diagBaseChange (hn : (2:k) ≠ 0) (sq : IsPullback a p (aC k (Fin 1)) f)
    (hj : IsPullback e j (jA k) a) :
    IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) hj.toCommSq).app ((sing (AstraPower.R 0) _).obj (𝟙_ _))) := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj inferInstance
  have : IsAffineHom p := MorphismProperty.of_isPullback sq inferInstance
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback sq (ftC k (Fin 1))
  have : HasCompactification p := HasCompactification.of_isPullback sq
  let b := sq.lift (f ≫ b0 k) (𝟙 Y) (by rw [Category.assoc,b0_over,Category.comp_id,Category.id_comp])
  have hb : b ≫ p = 𝟙 Y := sq.lift_snd _ _ _
  have sb : IsPullback f b (b0 k) a := by
    refine IsPullback.of_bot ?_ (sq.lift_fst _ _ _).symm sq
    rw [hb,b0_over]
    exact IsPullback.id_vert _
  have : IsClosedImmersion b := MorphismProperty.of_isPullback sb inferInstance
  have hr : Set.range b.base = (Set.range j.base)ᶜ := by
    have h₁ := Scheme.image_preimage_eq_of_isPullback sb Set.univ
    have h₂ := Scheme.image_preimage_eq_of_isPullback hj Set.univ
    simp only [Set.preimage_univ,Set.image_univ] at h₁ h₂
    rw [h₁,h₂,punctBase,Set.preimage_compl,compl_compl]
  refine jointDetect p b j hb hr _ ?_ (openBCpart j hj _)
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap (AstraPower.R 0) sq
  let K := (sing (AstraPower.R 0) _).obj (𝟙_ (Sheaf (sp (Gm k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
  let B := R((jA k)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj K
  have z₀ : IsZero (R(aC k (Fin 1))_![(ModuleCat.{1} (AstraPower.R 0))].obj B) := by
    have := ftC k (Fin 1)
    let P := aC k (Fin 1)
    have : HasCompactification (pullback.snd P P) := HasCompactification.of_isQuasiAffine _
    have h := diagonalClass hn (IsPullback.id_horiz P)
    exact punctZero P (b0 k) (jA k) (b0_over k) (by rw [punctBase,compl_compl]) (actualLine k hn)
      (diagInject (AstraPower.R 0) (IsPullback.of_hasPullback P P) (s := pullback.diagonal P) (by simp) (by simp) h)
  have zl := ((L((f)^*[(ModuleCat.{1} (AstraPower.R 0))])).map_isZero z₀).of_iso
    ((asIso (rightDerivedLowerShriekBaseChangeMap (AstraPower.R 0) sq)).symm.app B)
  have : HasCompactification (pullback.snd p p) := HasCompactification.of_isPullback (IsPullback.of_hasPullback p p)
  have dz := diagonalClass hn sq
  have z' := punctZero p b j hb hr (pull (AstraPower.R 0) sq sb (actualLine k hn))
    (diagInject (AstraPower.R 0) (IsPullback.of_hasPullback p p) (s := pullback.diagonal p) (by simp) (by simp) dz)
  let i := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} (AstraPower.R 0)) e).app K ≪≫
    (((e)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (sing (AstraPower.R 0) Z).mapIso (Functor.Monoidal.εIso (e)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm
  have zr := z'.of_iso (R(p)_![(ModuleCat.{1} (AstraPower.R 0))].mapIso (R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso i))
  exact IsZero.isIso zl zr _

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeProductUniversal
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraOrient


set_option maxHeartbeats 1800000 in
theorem productUniversal {k : Type} [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) :
    AstraClean.ProductBC (AstraOdd.jA k) := by
  intro X Y a p f _ _ sq Z e j hj
  unfold AstraClean.BC
  rw [Etale.baseChange_eq_derivedBaseChangeMapPlus]
  exact (Etale.isIso_derivedBaseChangeMap_app_ι_obj_iff (ModuleCat.{1} (AstraPower.R 0))
    hj.toCommSq (AstraClean.ptUnit _)).mp (diagBaseChange hn sq hj)

end AstraOrient
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientVanishing
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraK2 GouGWXOnePointSheafComplex
namespace AstraOrient
noncomputable section

universe gouIAstraOrientVanishing0u gouIAstraOrientVanishing0v
noncomputable local instance gouUniqueAstraOrientVanishingAlias1 (coeff : Type gouIAstraOrientVanishing0v) [Category.{gouIAstraOrientVanishing0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientVanishing0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientVanishing0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance gouUniqueAstraOrientVanishingAlias2 (coeff : Type gouIAstraOrientVanishing0v) [Category.{gouIAstraOrientVanishing0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientVanishing0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientVanishing0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance gouUniqueAstraOrientVanishingAlias3 (coeff : Type gouIAstraOrientVanishing0v) [Category.{gouIAstraOrientVanishing0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientVanishing0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientVanishing0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance gouUniqueAstraOrientVanishingAlias4 (coeff : Type gouIAstraOrientVanishing0v) [Category.{gouIAstraOrientVanishing0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientVanishing0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientVanishing0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg


variable {k T : Type} [Field k] [IsAlgClosed k] [CommRing T] (hn : (2:k) ≠ 0) {n : ℕ}
set_option maxHeartbeats 1800000 in
theorem trLow {X Y : Scheme} (f g : X ⟶ Y) [HasCompactification f] [HasCompactification g]
    (e : f = g) (i : ℤ) (h : IsZero ((astraH (AstraGWX.A₂.{0}) f i).obj (𝟙_ _))) :
    IsZero ((astraH (AstraGWX.A₂.{0}) g i).obj (𝟙_ _)) := by subst g; exact h
include hn in
set_option maxHeartbeats 1800000 in
theorem specLow (j : sp T ⟶ aff k (Fin n)) [IsOpenImmersion j]
    [HasCompactification (j ≫ aC k (Fin n))] (i : ℤ) (hi : i < n) :
    IsZero ((astraH (AstraGWX.A₂.{0}) (j ≫ aC k (Fin n)) i).obj (𝟙_ _)) := by
  let p := aC k (Fin n)
  have := faithful k hn n
  obtain ⟨z,hz⟩ := specPair hn j
  refine detectVia (L((p)^*[(AstraGWX.A₂.{0})])) (R(p)_![(AstraGWX.A₂.{0})]) i (2*(n:ℤ)) z ?_
  intro M
  let G := (p)^*[(AstraGWX.A₂.{0})]
  let d := 2*(n:ℤ)
  let K := (DerivedCategory.singleFunctor _ i).obj M
  let u := (leftDerivedUpperStarIsoMapDerivedCategory (AstraGWX.A₂.{0}) p).app K ≪≫
    (G.mapDerivedCategorySingleFunctor i).app M ≪≫
    (((DerivedCategory.singleFunctors _).shiftIso (-i) i 0 (by omega)).app (G.obj M)).symm
  let v := (shiftFunctor _ d).mapIso u ≪≫
    ((shiftFunctorAdd' _ (-i) d (d-i) (by omega)).symm.app ((sing (Λ₂.{0}) _).obj (G.obj M)))
  have hs := openOrdinary (Λ₂.{0}) j (d-i) (by dsimp [d];omega) (G.obj M)
  exact ⟨fun a b => (cancel_mono v.hom).mp (hs.elim _ _)⟩
include hn in
set_option maxHeartbeats 1800000 in
theorem affineLow {X : Scheme} [IsAffine X] (j : X ⟶ aff k (Fin n)) [IsOpenImmersion j]
    [HasCompactification (j ≫ aC k (Fin n))] (i : ℤ) (hi : i < n) :
    IsZero ((astraH (AstraGWX.A₂.{0}) (j ≫ aC k (Fin n)) i).obj (𝟙_ _)) := by
  let z := X.isoSpec.inv
  let j' := z ≫ j
  have : HasCompactification (j' ≫ aC k (Fin n)) := HasCompactification.comp_of_isOpenImmersion _ _
  obtain ⟨e⟩ := isoTotal (Λ₂.{0}) (j ≫ aC k (Fin n)) (j' ≫ aC k (Fin n)) z
    (by dsimp only [j'];rw [Category.assoc])
  exact IsZero.of_iso (specLow hn j' i hi) ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)
include hn in
set_option maxHeartbeats 1800000 in
theorem hyperLow {X Z : Scheme} [IsAffine X] (j : X ⟶ aff k (Fin (n+1))) [IsOpenImmersion j]
    (b : Z ⟶ X) [IsClosedImmersion b] [IsAffine ((complement b) : Scheme)]
    (f : X ⟶ sp k) [HasCompactification f] [QuasiCompact f] [HasCompactification (b ≫ f)]
    (he : j ≫ aC k (Fin (n+1)) = f) (i : ℤ) (hi : i < n) :
    IsZero ((astraH (AstraGWX.A₂.{0}) (b ≫ f) i).obj (𝟙_ _)) := by
  subst f
  let g := j ≫ aC k (Fin (n+1))
  let u := (complement b).ι
  have : HasCompactification (u ≫ g) := HasCompactification.comp_of_isOpenImmersion _ _
  have : HasCompactification ((u ≫ j) ≫ aC k (Fin (n+1))) := HasCompactification.comp_of_isOpenImmersion _ _
  have hu : IsZero ((astraH (AstraGWX.A₂.{0}) (u ≫ g) (i+1)).obj (𝟙_ _)) := by
    have h := affineLow hn (u ≫ j) (i+1) (by omega)
    exact trLow _ _ (Category.assoc u j _) _ h
  let d := Functor.LaxMonoidal.ε (b)_*[(AstraGWX.A₂.{0})]
  have : Epi d := closedEpi b (Λ₂.{0})
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  obtain ⟨v⟩ := openTotal (Λ₂.{0}) u g (𝟙_ _)
  let t := (DerivedCategory.homologyFunctor _ (i+1)).mapIso v ≪≫
    (astraH (AstraGWX.A₂.{0}) g (i+1)).mapIso (kernelOpenAny b (Λ₂.{0})).symm
  have hw := IsZero.of_iso hu t.symm
  have hj := affineLow hn j i (by omega)
  obtain ⟨e⟩ := finTotal (Λ₂.{0}) b g (𝟙_ _)
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ i).mapIso e)
  obtain ⟨_,_,_,_,_,_,_,_,_,r⟩ := astraCenter (AstraGWX.A₂.{0}) g ses i
  exact r.isZero_X₂ (hj.eq_of_src _ _) (hw.eq_of_tgt _ _)


end
end AstraOrient

end
end
