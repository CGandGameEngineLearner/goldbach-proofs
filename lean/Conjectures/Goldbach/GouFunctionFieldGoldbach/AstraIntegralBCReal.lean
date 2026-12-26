import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProfiniteCoefficientCohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.RepleteAddCommGrp
import Mathlib.Topology.Algebra.OpenSubgroup
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.Ext.TowerLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ContinuousSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.CohomologyDerivedEvaluation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Replete
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.IntegralAdicCohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.Ext.ModuleOfRingHom
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.Ext.TowerLimitIso
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Module.InverseLimitFinite
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.ConstantCohomologicalDimension
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.CohomologyFilteredColimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ForgetModuleCohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.GlobalSections
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.ConstantSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.CompactLatticeBasis
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.ConstantCohomologyBaseChange

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraProfiniteNarrow
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralBase
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralShort
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralNarrow
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLatticeColimReal
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLatticeBasisReal
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralMapReal
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScalarCoreReal
section
section
universe u

open CategoryTheory Limits Opposite Abelian PadicAlgCl

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (S : Scheme.{u})
open scoped Classical


section Decomposition

variable {C : Type*} [Category* C] [Abelian C] [HasExt C]


set_option maxHeartbeats 900000 in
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


set_option maxHeartbeats 900000 in
lemma astra_ext_sum_comp {X Y Z : C} {ι : Type*} (s : Finset ι) {n m p : ℕ}
    (x : ι → Ext X Y n) (β : Ext Y Z m) (h : n + m = p) :
    (∑ i ∈ s, x i).comp β h = ∑ i ∈ s, (x i).comp β h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.add_comp, ih]

end Decomposition
set_option maxHeartbeats 900000 in
theorem astraLatticeComb (n : ℕ) (Λ : CompactLattice l) (b : Λ.BasisIndex → IntegralAdicH S l n) :
    Sheaf.H.map (compactLatticeToAdicConstantSheaf l S Λ) n
        (∑ i, Ext.comp (b i) (Ext.mk₀ (continuousSheafMap S
          (Λ.mulHom (Λ.basis i) (Λ.basis i).2))) (add_zero n)) =
      (integralToAdicConstantH l S n).liftBaseChange (PadicAlgCl l) (∑ i, (Λ.basis i : PadicAlgCl l) ⊗ₜ b i) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    continuousSheafMap_mulHom_comp, LinearMap.liftBaseChange_tmul, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]
  rfl
set_option maxHeartbeats 900000 in
theorem astraLatticeDecompose (n : ℕ) (Λ : CompactLattice l) (y : Sheaf.H (continuousSheaf S Λ.1) n) :
    y = ∑ i, Ext.comp (Ext.comp y (Ext.mk₀ (continuousSheafMap S (Λ.coordHom i))) (add_zero n))
      (Ext.mk₀ (continuousSheafMap S (Λ.mulHom (Λ.basis i) (Λ.basis i).2))) (add_zero n) := by
  refine ext_eq_sum_comp _ _ _ ?_ y
  rw [← continuousSheafMap_id, ← Λ.sum_mulHom_comp_coordHom, continuousSheafMap_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (continuousSheafMap_comp S _ _).symm


end AlgebraicGeometry.ProEtale

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScalarOntoReal
section
section
universe u

open CategoryTheory Limits Opposite Abelian PadicAlgCl

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (S : Scheme.{u})
open scoped Classical

set_option maxHeartbeats 900000 in
theorem astraLatticeSurj [CompactSpace S] [QuasiSeparatedSpace S] (n : ℕ) :
    Function.Surjective ((integralToAdicConstantH l S n).liftBaseChange (PadicAlgCl l)) := by
  have hcol := Scheme.ProEt.H_map_isColimit_of_isFiltered_small S
    (isColimitAdicConstantSheafCocone l S) n
  intro v
  obtain ⟨⟨Λ⟩, y, rfl⟩ := hcol.1 v
  rw [astraLatticeDecompose l S n Λ y]
  exact ⟨_, (astraLatticeComb l S n Λ _).symm⟩


end AlgebraicGeometry.ProEtale

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScalarTensorReal
section
section
universe u

open CategoryTheory Limits Opposite Abelian PadicAlgCl

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (S : Scheme.{u})
open scoped Classical


variable (M : Type*) [AddCommGroup M] [Module ℤ_[l] M]

set_option maxHeartbeats 900000 in
theorem astraLatticeWrite (t : TensorProduct ℤ_[l] (PadicAlgCl l) M) :
    ∃ (Λ : CompactLattice l) (b : Λ.BasisIndex → M),
      t = ∑ i, (Λ.basis i : PadicAlgCl l) ⊗ₜ[ℤ_[l]] b i := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t

  obtain ⟨Λ, hΛ⟩ := exists_compactLattice_of_isCompact
    (s.image Prod.fst).finite_toSet.isCompact
    (FiniteDimensional.span_of_finite ℚ_[l] (s.image Prod.fst).finite_toSet)
  have hmem (p : PadicAlgCl l × M) (hp : p ∈ s) : p.1 ∈ Λ.1 :=
    hΛ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
  let b (i : Λ.BasisIndex) : M :=
    ∑ p ∈ s.attach, Λ.coord i ⟨p.1.1, hmem p.1 p.2⟩ • p.1.2
  have ht' : ∑ p ∈ s, p.1 ⊗ₜ[ℤ_[l]] p.2 = ∑ i, (Λ.basis i : PadicAlgCl l) ⊗ₜ b i := by
    rw [← Finset.sum_attach]
    simp only [b, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp := Λ.sum_coord_smul ⟨p.1.1, hmem p.1 p.2⟩
    calc p.1.1 ⊗ₜ[ℤ_[l]] p.1.2 =
        (∑ i, Λ.coord i ⟨p.1.1, hmem p.1 p.2⟩ • (Λ.basis i : PadicAlgCl l)) ⊗ₜ[ℤ_[l]] p.1.2 := by
          rw [hp]
      _ = _ := by
        rw [TensorProduct.sum_tmul]
        simp_rw [TensorProduct.smul_tmul']
  exact ⟨Λ,b,ht'⟩

set_option maxHeartbeats 900000 in
theorem astraLatticeZero (Λ Λ' : CompactLattice l) (hΛΛ' : Λ.1 ≤ Λ'.1)
    (b : Λ.BasisIndex → M)
    (hcoef : ∀ k : Λ'.BasisIndex,
       ∑ i, Λ'.coord k ⟨Λ.basis i, hΛΛ' (Λ.basis i).2⟩ • b i = 0) :
    ∑ i, (Λ.basis i : PadicAlgCl l) ⊗ₜ[ℤ_[l]] b i = 0 := by
  calc ∑ i, (Λ.basis i : PadicAlgCl l) ⊗ₜ[ℤ_[l]] b i =
      ∑ i, (∑ k, Λ'.coord k ⟨Λ.basis i, hΛΛ' (Λ.basis i).2⟩ • (Λ'.basis k : PadicAlgCl l))
        ⊗ₜ[ℤ_[l]] b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Λ'.sum_coord_smul]
    _ = ∑ k, (Λ'.basis k : PadicAlgCl l) ⊗ₜ[ℤ_[l]]
        ∑ i, Λ'.coord k ⟨Λ.basis i, hΛΛ' (Λ.basis i).2⟩ • b i := by
        simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
        exact Finset.sum_comm
    _ = 0 := by simp [hcoef]



end AlgebraicGeometry.ProEtale

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScalarCoefReal
section
section
universe u

open CategoryTheory Limits Opposite Abelian PadicAlgCl

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (S : Scheme.{u})
open scoped Classical



set_option maxHeartbeats 900000 in
private lemma scalar_ext_comp3 {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {A B D E F : C} {n : ℕ} (b : Ext A B n) (f : B ⟶ D) (g : D ⟶ E) (h : E ⟶ F) :
    (((b.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ g) (add_zero n)).comp
      (Ext.mk₀ h) (add_zero n)) = b.comp (Ext.mk₀ (f ≫ g ≫ h)) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

set_option maxHeartbeats 900000 in
theorem astraLatticeCoef (n : ℕ) (Λ Λ' : CompactLattice l)
    (b : Λ.BasisIndex → IntegralAdicH S l n)
    (a : (⟨Λ⟩ : ULift.{u+1} (CompactLattice l)) ⟶ ⟨Λ'⟩)
    (ha : Sheaf.H.map ((compactLatticeDiagram l S).map a) n
      (∑ i, Ext.comp (b i) (Ext.mk₀ (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) (Λ.basis i).2))) (add_zero n)) = 0)
    (k : Λ'.BasisIndex) :
    ∑ i, Λ'.coord k ⟨Λ.basis i, (show Λ.1 ≤ Λ'.1 from (leOfHom a : (⟨Λ⟩ : ULift.{u+1} (CompactLattice l)) ≤ ⟨Λ'⟩)) (Λ.basis i).2⟩ • b i = 0 := by
  have hΛΛ' : Λ.1 ≤ Λ'.1 := (leOfHom a : (⟨Λ⟩ : ULift.{u+1} (CompactLattice l)) ≤ ⟨Λ'⟩)
  let x (i : Λ.BasisIndex) : Sheaf.H (continuousSheaf S Λ.1) n :=
    Ext.comp (b i) (Ext.mk₀ (continuousSheafMap S
      (Λ.mulHom (Λ.basis i) (Λ.basis i).2))) (add_zero n)
  let u := Ext.mk₀ ((compactLatticeDiagram l S).map a)
  let v := Ext.mk₀ (continuousSheafMap S (Λ'.coordHom k))
  have hu : (∑ i, x i).comp u (add_zero n) = 0 := by
    simp only [Sheaf.H.map_apply] at ha
    exact ha
  have hs₁ := astra_ext_sum_comp Finset.univ x u (add_zero n)
  have hs₂ := astra_ext_sum_comp Finset.univ
    (fun i ↦ (x i).comp u (add_zero n)) v (add_zero n)
  have hzero : Ext.comp (0 : Sheaf.H (continuousSheaf S Λ'.1) n) v (add_zero n) = 0 := by
    apply Ext.zero_comp
  have hc : (∑ i, ((x i).comp u (add_zero n)).comp v (add_zero n)) = 0 :=
    hs₂.symm.trans ((congrArg (fun z ↦ Ext.comp z v (add_zero n))
      (hs₁.symm.trans hu)).trans hzero)
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
  have e : continuousSheafMap S (Λ.mulHom (Λ.basis i) (Λ.basis i).2) ≫
      (compactLatticeDiagram l S).map a ≫ continuousSheafMap S (Λ'.coordHom k) =
      (integralSmulRingHom S l (Λ'.coord k ⟨Λ.basis i, hΛΛ' (Λ.basis i).2⟩)).asHom := by
    have e1 : (compactLatticeDiagram l S).map a ≫ continuousSheafMap S (Λ'.coordHom k) =
        continuousSheafMap S ((Λ'.coordHom k).comp
          ⟨AddSubgroup.inclusion hΛΛ', continuous_subtype_val.subtype_mk _⟩) :=
      (continuousSheafMap_comp S _ _).symm
    refine (congrArg (fun t ↦ continuousSheafMap S (Λ.mulHom (Λ.basis i) (Λ.basis i).2) ≫ t)
      e1).trans ((continuousSheafMap_comp S _ _).symm.trans ?_)
    refine continuousSheafMap_congr S fun c ↦ ?_
    exact (Λ'.coord_smul k c ⟨_, hΛΛ' (Λ.basis i).2⟩).trans (mul_comm _ _)
  symm
  calc
    _ = (b i).comp (Ext.mk₀ (continuousSheafMap S (Λ.mulHom (Λ.basis i) (Λ.basis i).2) ≫
        (compactLatticeDiagram l S).map a ≫ continuousSheafMap S (Λ'.coordHom k))) (add_zero n) :=
      scalar_ext_comp3 (b i) _ _ _
    _ = _ := by
      exact (congrArg (fun t ↦ (b i).comp (Ext.mk₀ t) (add_zero n)) e).trans rfl


end AlgebraicGeometry.ProEtale

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIntegralBCReal
section

end
