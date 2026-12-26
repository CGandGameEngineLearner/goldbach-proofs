import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteLayers
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralBCReal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import Mathlib.LinearAlgebra.Dimension.Localization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothProperPrimeSpecialization
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Data.ZMod.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Strict.Local.StrictLocalSectionCone
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.InverseImageStalkGerm
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarCoherence
import Mathlib.Algebra.CharP.CharAndCard
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Locally.LocallyConstantTorsionLocalAcyclicity
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Proper.ProperLocallyAcyclicSpecialization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothLocalAcyclicity
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleFiniteStalkSpecializationCriterion
import Mathlib.AlgebraicGeometry.Noetherian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleSheaves
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleModuleStalkSpecialization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleFiniteStalkLocalPresentation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleSectionGermSpecialization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleSectionGermNoetherianNeighborhood
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleSectionGermIsoSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Module.ModuleSpecializationAbelianIso
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.EtaleStalkSpecialization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleAbelianCoefficientComparison
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteLocallyConstantModuleValues
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleAbelianDerivedDirectImageComparison

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12FiniteLayer
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family
namespace AstraDiff
noncomputable section


set_option maxHeartbeats 2100000 in
def Growth (X : ℕ → Type 1) (d : ℕ) : Prop :=
  ∃ n : ℕ, ∀ m ≥ n, Nat.card (X (m+1)) = Nat.card (X m) * 2^d

set_option maxHeartbeats 2100000 in
theorem growth_iff {X : ℕ → Type 1} (R : Realizes X) (d : ℕ) :
    Growth X d ↔ d = rationalDim R := by
  unfold rationalDim
  rw [AstraUCT.rational]
  obtain ⟨u⟩ := fromPairs R.seq
  have e (n : ℕ) (hn : u.b ≤ n) :
      0 < Nat.card (X n) ∧ Nat.card (X (n+1)) = Nat.card (X n) * 2^(rk R) := by
    rw [← Nat.card_congr (R.equiv n).some,← Nat.card_congr (R.equiv (n+1)).some]
    exact AstraUCT.ratio u (n+1) (by omega)
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨p,h⟩ := e (m+u.b) (by omega)
    rw [hm _ (by omega)] at h
    exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_left p h)
  · rintro rfl
    exact ⟨u.b,fun n hn => (e n hn).2⟩


set_option maxHeartbeats 2100000 in
theorem transferGrowth {X Y : ℕ → Type 1} (e : ∀ n, Nonempty (X n ≃ Y n))
    {n : ℕ} (hy : Growth Y n) : Growth X n := by
  obtain ⟨i,h⟩ := hy
  exact ⟨i,fun m hm => by
    rw [Nat.card_congr (e (m+1)).some, Nat.card_congr (e m).some, h m hm]⟩

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [HasCompactification f] (q : ℤ)
set_option maxHeartbeats 2100000 in
abbrev finiteHc (m : ℕ) : Type 1 := H_c(f)[A m](q).obj ((sing (R m) _).obj (𝟙_ _))

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG12Integral
section
section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Padic
open AstraUCT
namespace AstraDiff
noncomputable section

variable (X : Scheme.{0}) (n : ℕ)

set_option maxHeartbeats 950000 in
theorem intBockstein : Bockstein (IntegralAdicH X 2 n) (IntegralAdicH X 2 (n+1))
    (fun m => FiniteAdicH X 2 m n) := by
  intro m _
  let T := (constantSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} ℤ))
  have h := shortExact_bocksteinShortComplex X 2 m
  have eq (j : ℕ) (y : IntegralAdicH X 2 j) : (2^m:ℕ) • y = ((2:ℕ):ℤ_[2])^m • y := by
    rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
  refine ⟨(reduction X 2 m n).toAddMonoidHom, bocksteinδ X 2 m n,?_,?_,?_⟩
  · intro x
    simp only [eq]
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₂' T h n) x
  · exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₃' T h n (n+1) rfl)
  · intro z
    rw [eq]
    exact (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.covariant_sequence_exact₁' T h n (n+1) rfl) z




set_option maxHeartbeats 950000 in
theorem fromIntegral (H : ℕ → Type 1)
    (fin : ∀ m j, j ≤ n+1 → Finite (FiniteAdicH X 2 m j))
    (pd : ∀ m, Nat.card (H m) = Nat.card (FiniteAdicH X 2 (m+1) n)) :
    Growth H (Module.finrank ℤ_[2] (IntegralAdicH X 2 n)) := by
  have fg (j : ℕ) (hj : j ≤ n+1) : Module.Finite ℤ_[2] (IntegralAdicH X 2 j) := by
    have := fin 1 j hj
    exact module_finite_integralAdicH X 2 j (fun m k hk => fin m k (by omega))
  have := fg n (by omega)
  have := fg (n+1) (by omega)
  obtain ⟨u⟩ := fromBockstein _ _ _ (intBockstein X n)
  refine ⟨u.b,fun m hm => ?_⟩
  rw [pd,pd]
  exact (AstraUCT.ratio u (m+1) (by omega)).2

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXJBase
section
section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Padic
open PadicInt AstraUCT
namespace GWXCompact
noncomputable section



set_option maxHeartbeats 1200000 in
abbrev Sh (X : Scheme.{0}) := Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{1}

variable {S X : Scheme.{0}} (J : Sh S ⥤ Sh X) [J.Additive]
set_option maxHeartbeats 1200000 in
def scalars {R : Type*} [Ring R] {M : Sh S} (ρ : R →+* End M) : R →+* End (J.obj M) where
  toFun r := .of (J.map (ρ r).asHom)
  map_one' := by rw [map_one]; exact End.ext (J.map_id _)
  map_mul' r s := by rw [map_mul]; exact End.ext (J.map_comp _ _)
  map_zero' := by rw [map_zero]; exact End.ext (J.map_zero _ _)
  map_add' r s := by rw [map_add]; exact End.ext J.map_add

set_option maxHeartbeats 1200000 in
def integral (n : ℕ) : Type 1 := Sheaf.H (J.obj (continuousSheaf S ℤ_[2])) n
set_option maxHeartbeats 1200000 in
instance (n : ℕ) : AddCommGroup (integral J n) :=
  inferInstanceAs (AddCommGroup (Sheaf.H (J.obj (continuousSheaf S ℤ_[2])) n))
set_option maxHeartbeats 1200000 in
instance (n : ℕ) : Module ℤ_[2] (integral J n) :=
  Ext.moduleOfRingHom (scalars J (integralSmulRingHom S 2)) n
set_option maxHeartbeats 1200000 in
def torsion (m n : ℕ) : Type 1 :=
  Sheaf.H (J.obj (continuousSheaf S (ℤ_[2] ⧸ (powOpenAddSubgroup 2 m : AddSubgroup ℤ_[2])))) n
set_option maxHeartbeats 1200000 in
instance (m n : ℕ) : AddCommGroup (torsion J m n) := by unfold torsion; infer_instance
set_option maxHeartbeats 1200000 in
instance (m n : ℕ) : Module ℤ_[2] (torsion J m n) :=
  Ext.moduleOfRingHom (scalars J (finiteSmulRingHom S 2 m)) n
set_option maxHeartbeats 1200000 in
def rho (m n : ℕ) : integral J n →ₗ[ℤ_[2]] torsion J m n :=
  Ext.postcompLinearMap (scalars J (integralSmulRingHom S 2)) (scalars J (finiteSmulRingHom S 2 m))
    (J.map (reductionSheafMap S 2 m)) (by
      intro c
      exact (J.map_comp _ _).symm.trans ((congrArg J.map (reductionSheafMap_comm S 2 m c)).trans
        (J.map_comp _ _))) n

set_option maxHeartbeats 1200000 in
lemma killed (m n : ℕ) (y : torsion J m n) : (2 : ℤ_[2]) ^ m • y = 0 := by
  have h : finiteSmulRingHom S 2 m ((2 : ℤ_[2]) ^ m) = 0 := by
    apply End.ext
    refine (continuousSheafMap_congr S fun x ↦ ?_).trans (continuousSheafMap_zero S)
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      refine (QuotientAddGroup.eq_zero_iff _).2 ?_
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  change Ext.comp y (Ext.mk₀ (J.map (finiteSmulRingHom S 2 m ((2 : ℤ_[2]) ^ m)).asHom))
    (add_zero n) = 0
  rw [h, End.zero_asHom, J.map_zero, Ext.mk₀_zero]
  exact Ext.comp_zero (show Sheaf.H (J.obj (continuousSheaf S
    (ℤ_[2] ⧸ (powOpenAddSubgroup 2 m : AddSubgroup ℤ_[2])))) n from y) _ 0 n (add_zero n)

variable [PreservesLimitsOfShape ℕᵒᵖ J] [PreservesFiniteLimits J] [PreservesFiniteColimits J]


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXJSeparated
section
section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Padic
open PadicInt AstraUCT
namespace GWXCompact
noncomputable section



variable {S X : Scheme.{0}} (J : Sh S ⥤ Sh X) [J.Additive]
variable [PreservesLimitsOfShape ℕᵒᵖ J] [PreservesFiniteLimits J] [PreservesFiniteColimits J]

set_option maxHeartbeats 1200000 in
lemma separated_succ (n : ℕ) (hfin : ∀ m, Finite (torsion J m n)) (x : integral J (n+1))
    (hx : ∀ m, rho J m (n+1) x = 0) : x = 0 := by
  let : EssentiallySmall.{1} X.ProEt := essentiallySmallSelf.{0} _
  let := Sheaf.isGrothendieckAbelian_of_essentiallySmall (Scheme.ProEt.topology X) AddCommGrpCat.{1}
  let := HasDerivedCategory.standard (Sh X)
  have hU := powOpenAddSubgroup_succ_le 2
  have hrep := Scheme.ProEt.epiπAppZeroOfEpi_addCommGrpCat (S := X)
  have := Abelian.hasFiniteBiproducts (C := Sh X)
  have := lim_preservesEpimorphisms_of_epi_π_app_zero hrep
  have := hasExactLimitsOfShape_of_preservesEpi (Sh X) (Discrete ℕ)
  let F := continuousSheafTower S (powOpenAddSubgroup 2) hU
  have hepi (k : ℕ) : Epi ((F ⋙ J).map (homOfLE k.le_succ).op) := by
    have h : Epi (F.map (homOfLE k.le_succ).op) := by
      dsimp only [F]
      rw [continuousSheafTower_map_succ]
      exact (shortExact_continuousSheafShortComplex S (powOpenAddSubgroup 2) hU k).epi_g
    exact J.map_epi _
  refine Ext.eq_zero_of_isLimit_tower _
    (fun P hP t ht ↦ epi_one_sub_of_epiπAppZeroOfEpi hrep hepi hP t ht)
    (isLimitOfPreserves J (isLimitContinuousSheafCone S (powOpenAddSubgroup 2) hU
      (eq_zero_of_forall_mem_powOpenAddSubgroup 2))) (q := n) (fun y ↦ ?_) x hx
  have (k : ℕ) : Finite (Sheaf.H ((F ⋙ J).obj (op k)) n) := hfin k
  obtain ⟨w, hw⟩ := AddCommGroup.exists_sub_map_succ_eq_of_finite
    (G := fun k ↦ Sheaf.H ((F ⋙ J).obj (op k)) n)
    (fun k ↦ (Ext.mk₀ ((F ⋙ J).map (homOfLE k.le_succ).op)).postcomp _ (add_zero n)) y
  exact ⟨w, hw⟩

set_option maxHeartbeats 1200000 in
lemma separated_zero (x : integral J 0) (hx : ∀ m, rho J m 0 x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have hf : f = 0 := by
    refine (isLimitOfPreserves J (isLimitContinuousSheafCone S (powOpenAddSubgroup 2)
      (powOpenAddSubgroup_succ_le 2) (eq_zero_of_forall_mem_powOpenAddSubgroup 2))).hom_ext fun ⟨m⟩ ↦ ?_
    change f ≫ J.map (reductionSheafMap S 2 m) = 0 ≫ J.map (reductionSheafMap S 2 m)
    rw [zero_comp]
    refine (Ext.mk₀_bijective _ _).1 ?_
    rw [Ext.mk₀_zero, ← Ext.mk₀_comp_mk₀]
    exact hx m
  rw [hf, Ext.mk₀_zero] <;> rfl

set_option maxHeartbeats 1200000 in
lemma finite_integral (n : ℕ) (hfin : ∀ m k, k + 1 = n → Finite (torsion J m k))
    [Finite (torsion J 1 n)] : Module.Finite ℤ_[2] (integral J n) := by
  refine PadicInt.module_finite_of_finite_quotient (p := 2) (fun m => rho J m n)
    (fun m y => killed J m n y) ?_ ?_
  · intro m x ha
    obtain ⟨x', hx'⟩ := Ext.covariant_sequence_exact₂ _
      ((shortExact_bocksteinShortComplex S 2 m).map_of_exact J) (n := n) x ha
    exact ⟨x', hx'.symm⟩
  · cases n with
    | zero => exact separated_zero J
    | succ n => exact separated_succ J n (fun m => hfin m n rfl)


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXJIntegral
section
section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped Padic
open PadicInt AstraUCT
namespace GWXCompact
noncomputable section



variable {S X : Scheme.{0}} (J : Sh S ⥤ Sh X) [J.Additive]
variable [PreservesLimitsOfShape ℕᵒᵖ J] [PreservesFiniteLimits J] [PreservesFiniteColimits J]

set_option maxHeartbeats 1200000 in
private theorem exact_additive {C : Type*} [Category* C] [Abelian C] [HasExt.{1} C]
    (T : C) {U V : C} (ρ : ℤ_[2] →+* End U) (g : U ⟶ V) (m n : ℕ)
    {w : (ρ ((2:ℤ_[2])^m)).asHom ≫ g = 0}
    (h : (ShortComplex.mk _ _ w).ShortExact) :
    ∃ (f : Ext T U n →+ Ext T V n) (δ : Ext T V n →+ Ext T U (n+1)),
      (∀ x, f x = 0 ↔ ∃ y, (2^m:ℕ) • y = x) ∧ Function.Exact f δ ∧
      (∀ z, (2^m:ℕ) • z = 0 ↔ ∃ y, δ y = z) := by
  have eq (j : ℕ) (y : Ext T U j) : (2^m:ℕ) • y =
      y.comp (Ext.mk₀ (ρ ((2:ℤ_[2])^m)).asHom) (add_zero j) := by
    letI := Ext.moduleOfRingHom (X := T) ρ j
    exact (show (2^m:ℕ) • y = ((2:ℕ):ℤ_[2])^m • y from by
      rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul])
  let δ : Ext T V n →+ Ext T U (n+1) :=
    AddMonoidHom.mk' (fun y => Ext.comp (C := C) y h.extClass rfl)
      fun _ _ => Ext.add_comp _ _ _ _
  refine ⟨(Ext.mk₀ g).postcomp _ (add_zero n),δ,?_,?_,?_⟩
  · intro x
    simp only [eq]
    exact (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₂' T h n) x
  · exact (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₃' T h n (n+1) rfl)
  · intro z
    rw [eq]
    exact (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.covariant_sequence_exact₁' T h n (n+1) rfl) z

omit [PreservesLimitsOfShape ℕᵒᵖ J] in
set_option maxHeartbeats 1200000 in
theorem supportedBockstein (n : ℕ) : Bockstein (integral J n) (integral J (n+1))
    (fun m => torsion J m n) := by
  intro m _
  let T := (constantSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} ℤ))
  exact exact_additive T (scalars J (integralSmulRingHom S 2)) (J.map (reductionSheafMap S 2 m))
    m n (w := ((bocksteinShortComplex S 2 m).map J).zero)
    ((shortExact_bocksteinShortComplex S 2 m).map_of_exact J)

set_option maxHeartbeats 1200000 in
theorem integral_growth (n : ℕ) (H : ℕ → Type 1)
    (fin : ∀ m j, j ≤ n+1 → Finite (torsion J m j))
    (pd : ∀ m, Nat.card (H m) = Nat.card (torsion J (m+1) n)) :
    AstraDiff.Growth H (Module.finrank ℤ_[2] (integral J n)) := by
  have fg (j : ℕ) (hj : j ≤ n+1) : Module.Finite ℤ_[2] (integral J j) := by
    have := fin 1 j hj
    exact finite_integral J j (fun m k hk => fin m k (by omega))
  have := fg n (by omega)
  have := fg (n+1) (by omega)
  obtain ⟨u⟩ := fromBockstein _ _ _ (supportedBockstein J n)
  refine ⟨u.b,fun m hm => ?_⟩
  rw [pd,pd]
  exact (AstraUCT.ratio u (m+1) (by omega)).2

end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXJRational
section
section
open CategoryTheory Limits Opposite Abelian AlgebraicGeometry AlgebraicGeometry.ProEtale PadicAlgCl
open scoped Padic Classical TensorProduct
namespace GWXCompact
noncomputable section


variable {S X : Scheme.{0}} (J : Sh S ⥤ Sh X) [J.Additive]


set_option maxHeartbeats 1300000 in
def rational (n : ℕ) : Type 1 := Sheaf.H (J.obj (adicConstantSheafAb 2 S)) n
set_option maxHeartbeats 1300000 in
instance (n : ℕ) : AddCommGroup (rational J n) := by unfold rational; infer_instance
set_option maxHeartbeats 1300000 in
instance (n : ℕ) : Module (PadicAlgCl 2) (rational J n) :=
  Ext.moduleOfRingHom (scalars J (adicScalarRingHom 2 S)) n
set_option maxHeartbeats 1300000 in
instance (n : ℕ) : Module ℤ_[2] (rational J n) := Module.compHom _ (algebraMap ℤ_[2] (PadicAlgCl 2))
set_option maxHeartbeats 1300000 in
instance (n : ℕ) : IsScalarTower ℤ_[2] (PadicAlgCl 2) (rational J n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

set_option maxHeartbeats 1300000 in
def toRational (n : ℕ) : integral J n →ₗ[ℤ_[2]] rational J n where
  toFun x := Ext.comp (C := Sh X) x (Ext.mk₀ (J.map (continuousSheafToAdicConstantSheaf 2 S))) (add_zero n)
  map_add' x y := Ext.add_comp _ _ _ _
  map_smul' c x := by
    unfold integral at x
    change (Ext.comp x (Ext.mk₀ (J.map (integralSmulRingHom S 2 c).asHom)) (add_zero n)).comp
        (Ext.mk₀ (J.map (continuousSheafToAdicConstantSheaf 2 S))) (add_zero n) =
      (Ext.comp x (Ext.mk₀ (J.map (continuousSheafToAdicConstantSheaf 2 S))) (add_zero n)).comp
        (Ext.mk₀ (J.map (adicScalarRingHom 2 S (algebraMap ℤ_[2] (PadicAlgCl 2) c)).asHom)) (add_zero n)
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, ← J.map_comp, ← J.map_comp,
      integralSmulRingHom_comp_continuousSheafToAdicConstantSheaf]

section Decomposition

variable {C : Type*} [Category* C] [Abelian C] [HasExt C]


set_option maxHeartbeats 1300000 in
private lemma ext_eq_sum_comp {X Y : C} {ι : Type*} (s : Finset ι) {Z : ι → C}
    (π : ∀ i, Y ⟶ Z i) (ι' : ∀ i, Z i ⟶ Y) (h : ∑ i ∈ s, π i ≫ ι' i = 𝟙 Y) {n : ℕ}
    (y : Ext X Y n) :
    y = ∑ i ∈ s, (y.comp (Ext.mk₀ (π i)) (add_zero n)).comp (Ext.mk₀ (ι' i)) (add_zero n) := by
  classical
  have hsum (t : Finset ι) : y.comp (Ext.mk₀ (∑ i ∈ t, π i ≫ ι' i)) (add_zero n) =
      ∑ i ∈ t, (y.comp (Ext.mk₀ (π i)) (add_zero n)).comp (Ext.mk₀ (ι' i)) (add_zero n) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.mk₀_add, Ext.comp_add, ih,
        Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [← hsum, h, Ext.comp_mk₀_id]

end Decomposition
set_option maxHeartbeats 1300000 in
theorem comb (n : ℕ) (Λ : CompactLattice 2) (b : Λ.BasisIndex → integral J n) :
    Sheaf.H.map (J.map (compactLatticeToAdicConstantSheaf 2 S Λ)) n
        (∑ i, Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafMap S
          (Λ.mulHom (Λ.basis i) (Λ.basis i).2)))) (add_zero n)) =
      (toRational J n).liftBaseChange (PadicAlgCl 2) (∑ i, (Λ.basis i : (PadicAlgCl 2)) ⊗ₜ b i) := by
  unfold integral at b
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : (Λ.basis i : PadicAlgCl 2) ∈ Λ.1 := (Λ.basis i).2
  change Sheaf.H.map (J.map (compactLatticeToAdicConstantSheaf 2 S Λ)) n
    (Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) he)))) (add_zero n)) = _
  rw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← J.map_comp, continuousSheafMap_mulHom_comp, J.map_comp]
  let bi : integral J n := b i
  have ht : (toRational J n).liftBaseChange (PadicAlgCl 2)
      ((Λ.basis i : PadicAlgCl 2) ⊗ₜ[ℤ_[2]] bi) =
      (Λ.basis i : PadicAlgCl 2) • (toRational J n) bi := by
    rw [LinearMap.liftBaseChange_tmul]
  have heq : Ext.comp (b i)
      (Ext.mk₀ (J.map (continuousSheafToAdicConstantSheaf 2 S) ≫
        J.map (adicScalar 2 S (Λ.basis i)))) (add_zero n) =
      (Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafToAdicConstantSheaf 2 S)))
        (add_zero n)).comp (Ext.mk₀ (J.map (adicScalar 2 S (Λ.basis i)))) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact heq.trans ht.symm

set_option maxHeartbeats 1300000 in
theorem decompose (n : ℕ) (Λ : CompactLattice 2) (y : Sheaf.H (J.obj (continuousSheaf S Λ.1)) n) :
    y = ∑ i, Ext.comp (Ext.comp y (Ext.mk₀ (J.map (continuousSheafMap S (Λ.coordHom i)))) (add_zero n))
      (Ext.mk₀ (J.map (continuousSheafMap S (Λ.mulHom (Λ.basis i) (Λ.basis i).2)))) (add_zero n) := by
  refine ext_eq_sum_comp _ _ _ ?_ y
  rw [← J.map_id, ← continuousSheafMap_id, ← Λ.sum_mulHom_comp_coordHom, continuousSheafMap_sum, J.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [continuousSheafMap_comp, J.map_comp]

set_option maxHeartbeats 1300000 in
theorem coeff (n : ℕ) (Λ Λ' : CompactLattice 2) (b : Λ.BasisIndex → integral J n)
    (a : (⟨Λ⟩ : ULift.{1} (CompactLattice 2)) ⟶ ⟨Λ'⟩)
    (ha : Sheaf.H.map (J.map ((compactLatticeDiagram 2 S).map a)) n
      (∑ i, Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) (Λ.basis i).2)))) (add_zero n)) = 0)
    (k : Λ'.BasisIndex) :
    ∑ i, Λ'.coord k ⟨Λ.basis i, (show Λ.1 ≤ Λ'.1 from
      (leOfHom a : (⟨Λ⟩ : ULift.{1} (CompactLattice 2)) ≤ ⟨Λ'⟩)) (Λ.basis i).2⟩ • b i = 0 := by
  have hΛΛ' : Λ.1 ≤ Λ'.1 := (leOfHom a : (⟨Λ⟩ : ULift.{1} (CompactLattice 2)) ≤ ⟨Λ'⟩)
  unfold integral at b
  let : Module ℤ_[2] (Sheaf.H (J.obj (continuousSheaf S ℤ_[2])) n) :=
    inferInstanceAs (Module ℤ_[2] (integral J n))
  have hmem (i : Λ.BasisIndex) : (Λ.basis i : PadicAlgCl 2) ∈ Λ.1 := (Λ.basis i).2
  change (∑ i, Λ'.coord k ⟨Λ.basis i, hΛΛ' (hmem i)⟩ • b i) = 0
  change Sheaf.H.map (J.map ((compactLatticeDiagram 2 S).map a)) n
    (∑ i, Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) (hmem i))))) (add_zero n)) = 0 at ha
  have h := congrArg (fun z ↦ Ext.comp z
    (Ext.mk₀ (J.map (continuousSheafMap S (Λ'.coordHom k)))) (add_zero n)) ha
  simp only [Sheaf.H.map_apply] at h
  have hz : Ext.comp (0 : Sheaf.H (J.obj (continuousSheaf S Λ'.1)) n)
      (Ext.mk₀ (J.map (continuousSheafMap S (Λ'.coordHom k)))) (add_zero n) = 0 := by
    simp only [Ext.zero_comp]
  have h' := h.trans hz
  refine Eq.trans ?_ h'
  let x (i : Λ.BasisIndex) : Sheaf.H (J.obj (continuousSheaf S Λ.1)) n :=
    Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) (hmem i))))) (add_zero n)
  let β : J.obj (continuousSheaf S Λ.1) ⟶ J.obj (continuousSheaf S Λ'.1) :=
    J.map ((compactLatticeDiagram 2 S).map a)
  let γ := J.map (continuousSheafMap S (Λ'.coordHom k))
  have hs₁ := astra_ext_sum_comp (C := Sh X) Finset.univ x (Ext.mk₀ β) (add_zero n)
  have hs₂ := astra_ext_sum_comp (C := Sh X) Finset.univ
    (fun i => (x i).comp (Ext.mk₀ β) (add_zero n)) (Ext.mk₀ γ) (add_zero n)
  refine Eq.trans ?_ ((congrArg (fun t => t.comp (Ext.mk₀ γ) (add_zero n)) hs₁).trans hs₂).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : continuousSheafMap S (Λ.mulHom (Λ.basis i) (hmem i)) ≫
      (compactLatticeDiagram 2 S).map a ≫ continuousSheafMap S (Λ'.coordHom k) =
      (integralSmulRingHom S 2 (Λ'.coord k ⟨Λ.basis i, hΛΛ' (hmem i)⟩)).asHom := by
    have e1 : (compactLatticeDiagram 2 S).map a ≫ continuousSheafMap S (Λ'.coordHom k) =
        continuousSheafMap S ((Λ'.coordHom k).comp
          ⟨AddSubgroup.inclusion hΛΛ', continuous_subtype_val.subtype_mk _⟩) :=
      (continuousSheafMap_comp S _ _).symm
    refine (congrArg
      (fun z : continuousSheaf S Λ.1 ⟶ continuousSheaf S ℤ_[2] =>
        continuousSheafMap S (Λ.mulHom (Λ.basis i) (hmem i)) ≫ z) e1).trans ?_
    rw [← continuousSheafMap_comp]
    refine continuousSheafMap_congr S fun c ↦ ?_
    exact (Λ'.coord_smul k c ⟨_, hΛΛ' (hmem i)⟩).trans (mul_comm _ _)
  let f := J.map (continuousSheafMap S (Λ.mulHom (Λ.basis i) (hmem i)))
  have hcomp :
      (((b i).comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ β) (add_zero n)).comp
        (Ext.mk₀ γ) (add_zero n) =
      (b i).comp (Ext.mk₀ (f ≫ β ≫ γ)) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  have hmap : f ≫ β ≫ γ =
      J.map ((integralSmulRingHom S 2 (Λ'.coord k ⟨Λ.basis i, hΛΛ' (hmem i)⟩)).asHom) :=
    ((J.map_comp _ _).trans (congrArg (_ ≫ ·) (J.map_comp _ _))).symm.trans
      (congrArg (fun u => J.map u) e)
  exact (congrArg (fun u => (b i).comp (Ext.mk₀ u) (add_zero n)) hmap.symm).trans hcomp.symm

variable [CompactSpace X] [QuasiSeparatedSpace X] [PreservesColimitsOfSize.{1,1} J]
set_option maxHeartbeats 1300000 in
theorem surj (n : ℕ) : Function.Surjective ((toRational J n).liftBaseChange (PadicAlgCl 2)) := by
  have hcol := Scheme.ProEt.H_map_isColimit_of_isFiltered_small X
    (isColimitOfPreserves J (isColimitAdicConstantSheafCocone 2 S)) n
  intro v
  obtain ⟨⟨Λ⟩, y, rfl⟩ := hcol.1 v
  rw [decompose J n Λ y]
  exact ⟨_, (comb J n Λ _).symm⟩

set_option maxHeartbeats 1300000 in
theorem baseChange (n : ℕ) : IsBaseChange (PadicAlgCl 2) (toRational J n) := by
  set L := (toRational J n).liftBaseChange (PadicAlgCl 2)
  have hcol := Scheme.ProEt.H_map_isColimit_of_isFiltered_small X
    (isColimitOfPreserves J (isColimitAdicConstantSheafCocone 2 S)) n
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro t ht
    obtain ⟨Λ,b,rfl⟩ := astraLatticeWrite 2 (integral J n) t
    set y := ∑ i, Ext.comp (b i) (Ext.mk₀ (J.map (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) (Λ.basis i).2)))) (add_zero n)
    have hy : Sheaf.H.map (J.map (compactLatticeToAdicConstantSheaf 2 S Λ)) n y = 0 := by
      rw [comb J n Λ b]
      exact ht
    obtain ⟨⟨Λ'⟩, a, ha⟩ := hcol.2 ⟨Λ⟩ y hy
    have hΛΛ' : Λ.1 ≤ Λ'.1 :=
      (leOfHom a : (⟨Λ⟩ : ULift.{1} (CompactLattice 2)) ≤ ⟨Λ'⟩)
    exact astraLatticeZero 2 _ Λ Λ' hΛΛ' b (coeff J n Λ Λ' b a ha)
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective L ⟨hinj, surj J n⟩) fun x ↦ by
    change L (1 ⊗ₜ[ℤ_[2]] x) = (toRational J n) x
    simp [L]

set_option maxHeartbeats 1300000 in
theorem rational_growth [PreservesLimitsOfShape ℕᵒᵖ J] [PreservesFiniteLimits J] [PreservesFiniteColimits J] (n : ℕ) (H : ℕ → Type 1)
    (fin : ∀ m j, j ≤ n+1 → Finite (torsion J m j))
    (pd : ∀ m, Nat.card (H m) = Nat.card (torsion J (m+1) n)) :
    AstraDiff.Growth H (Module.finrank (PadicAlgCl 2) (rational J n)) := by
  rw [(baseChange J n).finrank_eq]
  exact integral_growth J n H fin pd

end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSmoothSpec
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteSpec
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraModuleSpec
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraProperLisse
section
section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraPencil
noncomputable section





set_option maxHeartbeats 1500000 in
private noncomputable def higherDirectImage_forget_iso
    (R : Type (u + 1)) [CommRing R] {X S : Scheme.{u}}
    (f : X ⟶ S) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) (q : ℕ) :
    (moduleAbelianForget R S).obj (higherDirectImage R f q F) ≅
      (DerivedCategory.Plus.homologyFunctor
        (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ)).obj
        ((rightDerivedLowerStarPlus AddCommGrpCat.{u + 1} f).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((moduleAbelianForget R X).obj F))) := by
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  exact ((moduleAbelianForget R S).mapDerivedCategoryPlusHomologyFunctorIso
      (q : ℤ)).app _ ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso
      ((moduleAbelianDerivedLowerStarIso R f).app K ≪≫
        (rightDerivedLowerStarPlus AddCommGrpCat.{u + 1} f).mapIso
          (((moduleAbelianForget R X).mapDerivedCategoryPlusSingleFunctor 0).app F))


variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme}
    (a : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (f : X ⟶ Y) [IsProper f] [Smooth f]
include a in
set_option maxHeartbeats 1500000 in
theorem properLisse (hn : (2:k) ≠ 0) (q : ℕ) :
    IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (ULift.{1} (ZMod 2))) f q).obj (𝟙_ _)) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian Y := {}
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : HasInvertibleExponent (ULift.{1} (ZMod 2)) (Spec (.of k)) := AstraK2.powerExponent k hn 0
  let E : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (ZMod 2))) := 𝟙_ _
  let G := higherDirectImage (ULift.{1} (ZMod 2)) f q E
  let T := (DerivedCategory.homologyFunctor _ (q:ℤ)).obj
    ((R((f)_*[(ModuleCat.{1} (ULift.{1} (ZMod 2)))])).obj ((sing (ULift.{1} (ZMod 2)) _).obj E))
  let e : G ≅ T := (DerivedCategory.homologyFunctor _ _).mapIso
    (((f)_*[(ModuleCat.{1} (ULift.{1} (ZMod 2)))]).rightDerivedFunctorPlusCompatibility.app ((DerivedCategory.Plus.singleFunctor _ 0).obj E))
  have hT : IsConstructibleSheaf T :=
    hasConstructibleDirectImages_of_isProper a f E inferInstance q
  have hG : IsConstructibleSheaf G := IsConstructibleSheaf.of_iso e.symm
  have u : ∀ y : Y, IsUnit (↑(2:ℕ) : Y.presheaf.stalk y) := by
    intro y
    have init : IsUnit (↑(2:ℕ) : k) := by simpa using (Ne.isUnit hn)
    simpa only [map_natCast] using (init.map (Scheme.ΓSpecIso (.of k)).inv.hom |>.map a.appTop.hom
      |>.map (Y.presheaf.germ ⊤ y trivial).hom)
  obtain ⟨𝒰, h𝒰⟩ :=
    Scheme.finiteLocallyConstant_of_finite_stalks_of_bijective_specialization G (by
      intro Ω _ _ s
      have := (ModuleCat.isFinitelyGenerated_iff _).mp
        (hG.isFiniteSheaf.isFinitelyGenerated_sheafFiber Ω s)
      exact Module.finite_of_finite (ULift.{1} (ZMod 2))) (by
        intro Ω Ξ _ _ _ _ s t
        exact bijective_moduleSpecialization_of_abelianIso G _
          (higherDirectImage_forget_iso (ULift.{1} (ZMod 2)) f E q) s t
          (isIso_strictLocalSpecialization_smooth_proper_prime f 2 u E q s t))
  let d : Scheme.LocallyConstantDatum G :=
    ⟨𝒰, fun i ↦ by
      obtain ⟨M, -, ⟨x⟩⟩ := h𝒰 i
      exact Sheaf.isConstant_of_iso _ x⟩
  have h : IsFiniteLocallyConstantSheaf G :=
    (Scheme.finite_locally_constant_module_values_iff G).1.mp ⟨d, h𝒰⟩
  exact IsFiniteLocallyConstantSheaf.of_iso (e ≪≫ (DerivedCategory.homologyFunctor _ _).mapIso
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} (ULift.{1} (ZMod 2))) f).app _).symm)
include a in
set_option maxHeartbeats 1500000 in
theorem properAll (hn : (2:k) ≠ 0) (i : ℤ) :
    IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (ULift.{1} (ZMod 2))) f i).obj (𝟙_ _)) := by
  by_cases hi : i < 0
  · apply IsFiniteLocallyConstantSheaf.of_isZero
    let E := (sing (ULift.{1} (ZMod 2)) X).obj (𝟙_ _)
    have := isGE_rightDerivedLowerStar_obj (ULift.{1} (ZMod 2)) f E 0
    exact IsZero.of_iso (DerivedCategory.isZero_of_isGE (R((f)_*[(ModuleCat.{1} (ULift.{1} (ZMod 2)))]).obj E) 0 i hi)
      ((DerivedCategory.homologyFunctor _ _).mapIso ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{1} (ULift.{1} (ZMod 2))) f).app E))
  · lift i to ℕ using le_of_not_gt hi
    exact properLisse a f hn i


end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSRank
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSTransfer
section

end
