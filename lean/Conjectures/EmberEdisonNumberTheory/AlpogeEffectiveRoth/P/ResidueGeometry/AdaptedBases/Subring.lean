module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.Box

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

abbrev subringInProof_141 (p m : ℕ) : subringInProof_5 p m := isHomogeneousMemAlgebraMap (basisVec 0) m ⊔ isHomogeneousMemAlgebraMap (basisVec 1) 1

theorem subringInProof_167 : (subringInProof_141 p m).FG := (submoduleFgSpanSingleton _ _).sup (submoduleFgSpanSingleton _ _)

omit [Fact p.Prime] in
theorem spanBound_20 (a : VectorModPow p m) (i : ℕ) : isHomogeneousMemAlgebraMap a i ≤ .span _ {a} :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem spanBoundSubmoduleLe {a b : ℕ} (h : a ≠ b) (i : ℕ) : isHomogeneousMemAlgebraMap (basisVec a : VectorModPow p m) i ≤ hyp 1 b :=
  (spanBound_20 _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (SupportedIUnionMemFrangeTheory.subgroupZModIff_2.2 (by simp [h])))

theorem disjointInProof_6 (i i' : ℕ) : Disjoint (isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) i) (isHomogeneousMemAlgebraMap (basisVec 1) i') :=
  (isComplSpan (1 : stableGLModPow p m) 0).disjoint.mono (spanBound_20 _ i) (spanBoundSubmoduleLe one_ne_zero i')

theorem zModEqSubring_3 : isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1) ⊔ isHomogeneousMemAlgebraMap (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1) =
    subringInProof_141 p m ⊔ isHomogeneousMemAlgebraMap (basisVec 0) (m + 1) := by
  rw [subringInProof_141, sup_right_comm, sup_eq_right.2 (powDvdPowZModLe _ m.le_succ), addEqSpan, addEqSpan, isHomogeneousMemAlgebraMap, Nat.add_sub_cancel]
  have self := fun v : VectorModPow p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem zModEqSubring_2 : isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1) ⊓ isHomogeneousMemAlgebraMap (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1) =
    subringInProof_141 p m ⊓ isHomogeneousMemAlgebraMap (basisVec 0) (m + 1) := by
  rw [subringInProof_141, sup_inf_assoc_of_le _ (powDvdPowZModLe _ m.le_succ), (disjointInProof_6 (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (powDvdPowZModLe _ m.le_succ) ?_)
  · rw [addEqSpan, addEqSpan]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := SupportedIUnionMemFrangeTheory.subgroupZModIff_2.1 (spanBoundSubmoduleLe zero_ne_one (m + 1) (addEqSpan (basisVec 0 : VectorModPow p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (AddOrderOfCoeIsComplIffTheory.zModIff_2 le_rfl m c).1 (AddOrderOfCoeIsComplIffTheory.zModIff_3.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [addEqSpan, isHomogeneousMemAlgebraMap, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', AddOrderOfCoeIsComplIffTheory.zModEqZero le_rfl, _root_.zero_smul, add_zero]

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringMassModulesData m κ ζ)
include h

theorem subringIdentity_16 : ζ (isHomogeneousMemAlgebraMap (basisVec 0) m) ⊞₂ ζ (isHomogeneousMemAlgebraMap (basisVec 1) 1) = ζ (subringInProof_141 p m) :=
  h.modHNEq (.inl (submoduleFgSpanSingleton _ _)) (.inl (submoduleFgSpanSingleton _ _)) (disjointInProof_6 _ _)

theorem zModEqSubring : ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1)) ⊞₂ ζ (isHomogeneousMemAlgebraMap (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1)) =
    ζ (subringInProof_141 p m) ⊞₂ ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (submoduleFgSpanSingleton _ _)) (.inl (submoduleFgSpanSingleton _ _)), h.mod _ _ (.inl subringInProof_167) (.inl (submoduleFgSpanSingleton _ _)), zModEqSubring_3,
    zModEqSubring_2]

theorem subringInProof_149 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    L2Filtration.PairingsCancelOnSteps (ζ (isHomogeneousMemAlgebraMap (basisVec l) (m + 1))) (ζ (hyp 1 l)) (ζ (subringInProof_141 p m)) := by
  rw [addEqSpan]
  refine h.comapBound (Submodule.fg_span_singleton _) (filterUpwardsEventuallyNeAtTop 1 l) (isComplSpan 1 l) (.inl subringInProof_167)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (spanBound_20 _ _)) (le_inf le_sup_right (spanBoundSubmoduleLe one_ne_zero _))
  · rw [sup_comm (subringInProof_141 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (spanBoundSubmoduleLe zero_ne_one _)) (le_inf le_sup_right (spanBound_20 _ _))

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
