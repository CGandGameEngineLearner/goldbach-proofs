module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SubmoduleRatFunc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Clear
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AevalDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {m : ℕ}

theorem stabIff_3 {f : M.toSubmoduleSystem.subalgebraEnd} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ analyticAtIdentity T, f.1 x ∈ analyticAtIdentity T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem iffSubalgebraEndIff {f : M.toSubmoduleSystem.subalgebraEnd} {T : M.Sub Unit} {y : M.W} :
    y ∈ analyticAtIdentity (T.subInProof_3 f) ↔ ∃ x ∈ analyticAtIdentity T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : SubalgebraEndIdemSupportIdentityData_2 M}
theorem valueEqZero_751 (hG : G.lamInProof_5 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem icoIdentity_3 (hG : G.lamInProof_5 m) (f : ℤ → K) : G.instMulIdentityCard f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.fEqG fun j => ?_
  rw [G.mulIdentity_39, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.supportIdentity i j hi, _root_.smul_zero]
  · intro hj
    rw [valueEqZero_751 hG hj, mul_zero]
theorem supportEqOne_2 (hG : G.lamInProof_5 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toSubmoduleSystem.subalgebraEnd => f.1 x) ((icoIdentity_3 hG 1).symm.trans G.oneIdentity_22)
  simpa [LinearMap.sum_apply] using h
theorem leRflMem (i : ℤ) (x : M.W) : (G.π i).1 x ∈ analyticAtIdentity (G.oneLeFinrank i) :=
  hALe (le_iSup₂ (f := fun l (_ : l ≥ i) => integrableGtNorm (G.π l)) i le_rfl) (iffSubalgebraEndIff.2 ⟨x, trivial, rfl⟩)
theorem valueEqZero_679 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ analyticAtIdentity (G.oneLeFinrank j)) : (G.π i).1 x = 0 := by
  have : (G.oneLeFinrank j).subInProof_3 (G.π i) ≤ ⊥ := by
    rw [G.mulIdentity_142]
    refine iSup₂_le fun l hl => uLeV fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := iffSubalgebraEndIff.1 hy
    rw [G.supportIdentity i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from hALe this (iffSubalgebraEndIff.2 ⟨x, hx, rfl⟩)) ()
theorem valuationEqMul {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.valuationInProof_2).step a = G.oneLeFinrank ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [L2Filtration.stepBoundInProof (by positivity)]
  push_cast
  rfl
theorem valuationMembership_5 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • G.valuationInProof_2).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [L2Filtration.stepEqBot, iffIffSub_4]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [valuationEqMul hn, this, Int.ceil_intCast]
    exact leRflMem i x
theorem aLeAdd {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • G.valuationInProof_2).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, RadialMetricAction.valueEqZero_3] at ha hx
    rw [L2Filtration.stepEqBot, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [valuationEqMul hn] at hx
    refine hi (valueEqZero_679 (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : SubalgebraEndUZeroStabData M} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
include hS
theorem rangeIdentity_8 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toSubalgebraEndIdemSupportIdentityData_2.fEqG fun j => S.toSubalgebraEndIdemSupportIdentityData_2.fEqG_2 fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.natDegreeLeD, mul_assoc, S.supportIdentity _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.updateMembership α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.hAddEqPow, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.natDegreeLeD, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem subtypeIdentity (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toSubalgebraEndIdemSupportIdentityData_2.fEqG fun j => S.toSubalgebraEndIdemSupportIdentityData_2.fEqG_2 fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.hAddEqMul, ← mul_assoc, S.supportIdentity _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.hMulEqZero β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.hAddEqPow_2, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.hAddEqMul,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : SpecialLinearGroupSubalgebraEndOne M)
def unitsSubalgebraEnd (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) : EndSpecialLinearGroupRangeRatFunc K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toSubmoduleSystem.subalgebraEnd.val.toRingHom.toMonoidHom).comp S.ρ
  hRangeIdentity_2 α := (congrArg Subtype.val ((S.hRangeIdentity_2 α).trans (rangeIdentity_8 hS α))).trans (by simp)
  hRangeIdentity β := (congrArg Subtype.val ((S.hRangeIdentity β).trans (subtypeIdentity hS β))).trans (by simp)
  hIcoIdentity t := (congrArg Subtype.val ((S.hIcoIdentity t).trans (icoIdentity_3 hS _))).trans (by simp)

theorem idealBound_2 [Infinite K] (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) : ∃ R : InlCondition K M.W m, R.toEndSpecialLinearGroupRangeRatFunc = unitsSubalgebraEnd S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (unitsSubalgebraEnd S hS).intermediateFieldEqAlgebraMap
  exact ⟨⟨unitsSubalgebraEnd S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.supportIdentity i j h),
    fun i hi => congrArg Subtype.val (valueEqZero_751 hS hi), fun i l => congrArg Subtype.val (S.hAddEqMul i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem iffSubSubalgebraEnd (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) {T : M.Sub Unit} (hT : S.DerivationIntermediateFieldCondition T) : (unitsSubalgebraEnd S hS).DerivationIntermediateFieldCondition (analyticAtIdentity T) :=
  fun l => ⟨stabIff_3.1 (hT.2 l).1, stabIff_3.1 (hT.2 l).2⟩

theorem valuationMembership_3 (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.DerivationIntermediateFieldCondition (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ analyticAtIdentity (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      analyticAtIdentity ((((2 * n : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine hALe (L2Filtration.stepBoundInProof_3 _ _ _ _) ⟨?_, stabIff_3.1 (S.stabInProof_9 hy g) _ (stabIff_3.1 (hy.1 i) x hx)⟩
  rw [← subalgebraEndMatrixEq, stepIdentity_6]
  exact iffSubalgebraEndIff.2 ⟨_, valuationMembership_5 n i x, rfl⟩

theorem coneOnePointEq (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) : (subalgebraEndStep u x).firstMoment = x.firstMoment := by
  rw [subalgebraEndStep, FiniteMassSubmoduleSystem.mapFiltration, L2Filtration.measurableSndEq]
theorem valueEqZero_267 (s : OnePoint K) : (S.isWeightedHomogeneousIffFilter s).firstMoment = 0 := by
  have h : S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2.firstMoment + S.toSubalgebraEndIdemSupportIdentityData_2.w'.firstMoment = 0 := by rw [← L2Filtration.addIdentity, S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_9, L2Filtration.valueEqZero_6]
  rw [← S.onePointIdentity_13, SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, coneOnePointEq] at h
  rw [SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, coneOnePointEq]
  linarith

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
