module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.InjectiveData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem valueNeZero_4 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem valueNonneg_262 (𝔟 : BinaryForms.SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : 0 ≤ 𝔟.degree := by
  refine le_ciSup_of_le h 0 ?_
  have top : FiniteMassSubmoduleSystem.rank (⊤ : M.Sub (Fin 0)) = 0 := by simp [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass]
  have := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem valueNonneg_59 (c : BinaryForms.SaturatedFiltration M) : 0 ≤ c.ringHomEqSupport := integral_nonneg fun a => valueNonneg_262 _ (c.deg a)

theorem ceilNonpos : BinaryForms.IsIntegerStepWithin (0 : M.F) 0 := by
  refine ⟨fun a => ?_, L2Filtration.constEqTop_2 (by norm_num), L2Filtration.constEqBot_3 (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [L2Filtration.stepEqBot, h₀]

variable [Infinite K] (hM : M.mass = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem sumIdentity_319 (D : BinaryForms.Data M k) : D.TotalDegreeTopCondition (D.h hM) = (D.h hM).limUnderCofinite (D.h hM) ∧ ∀ p ≠ 0,
    BinaryForms.IsIntegerStepWithin ((D.h hM).fiber p) D.sumR ∧ ((D.h hM).fiber p).firstMoment = ∑ v, (D.z v).firstMoment ∧
      radius ((D.h hM).fiber p) ^ 2 = (D.h hM).limUnderCofinite (D.h hM) :=
  ⟨D.onePointInftyEq, fun _ hp => ⟨D.onePointInfty hp, D.sumIdentity_3 hp, (D.saturatedFiltration.powIdentity_8 hp).symm⟩⟩

abbrev expMemC : BinaryForms.SaturatedFiltration M := (dataInProof_2 c hc U).h hM

theorem sumIdentity_76 (s : K) : ((expMemC hM hc U).fiber (s, 1)).firstMoment = ∑ v, val (U v) := by
  refine (((sumIdentity_319 hM (dataInProof_2 c hc U)).2 _ (valueNeZero_4 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => L2Filtration.matrixIdentityEq (U v)

theorem powIdentity_118 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 = (expMemC hM hc U).limUnderCofinite (expMemC hM hc U) :=
  ((sumIdentity_319 hM (dataInProof_2 c hc U)).2 _ (valueNeZero_4 s)).2.2

theorem stepEqTop_7 (s : K) : ((expMemC hM hc U).fiber (s, 1)).step 0 = ⊤ := by
  let D₀ : BinaryForms.Data M k := { dataInProof_2 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => ceilNonpos }
  have top : ((D₀.h hM).fiber (s, 1)).step (-(D₀.sumR : ℝ)) = ⊤ :=
    ((sumIdentity_319 hM D₀).2 _ (valueNeZero_4 s)).1.2.1
  have dEqAdd : D₀.sumR = 0 := Finset.sum_const_zero
  rw [dEqAdd, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine BinaryForms.SaturatedFamily.iSupMonoSubmoduleSystemLe (BinaryForms.stepBoundInProof_12 D₀ (dataInProof_2 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (L2Filtration.ofLatticeElement (U v)).step a
  rw [L2Filtration.stepEqBot, L2Filtration.stepEqBot_2]
  split_ifs <;> simp

theorem stepEqBot_6 (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((expMemC hM hc U).fiber (s, 1)).step a = ⊥ := by
  have lab : BinaryForms.IsIntegerStepWithin ((expMemC hM hc U).fiber (s, 1)) (dataInProof_2 c hc U).sumR :=
    ((sumIdentity_319 hM (dataInProof_2 c hc U)).2 _ (valueNeZero_4 s)).1
  have dEqAdd : (dataInProof_2 c hc U).sumR = k := by simp [BinaryForms.Data.sumR, dataInProof_2]
  rw [dEqAdd] at lab
  rw [lab.1, eq_bot_iff, ← lab.2.2]
  refine L2Filtration.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem powLeMatrix_14 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 + (expMemC hM hc U).ringHomEqSupport ≤
    ∑ v, conePairing (L2Filtration.ofLatticeElement (U v)) ((expMemC hM hc U).fiber (c v, 1)) := by
  have deg : (dataInProof_2 c hc U).TotalDegreeTopCondition (expMemC hM hc U) = (expMemC hM hc U).limUnderCofinite (expMemC hM hc U) :=
    (sumIdentity_319 hM (dataInProof_2 c hc U)).1
  rw [powIdentity_118, ← deg, BinaryForms.Data.TotalDegreeTopCondition, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [dataInProof_2, onePointIdentity_5] using
    (BinaryForms.limUnderLeMatrix (onePointNeZero (c v)) (expMemC hM hc U) (L2Filtration.ofLatticeElement (U v)) 1 (ceilNonposCastOne (U v))).2

theorem distLeOne_5 (v : Fin k) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc (Function.update U v ⊥)).fiber (s, 1)) ≤ 1 := by
  refine (BinaryForms.distBound_11 (dataInProof_2 c hc U) (dataInProof_2 c hc (Function.update U v ⊥)) rfl _ (valueNeZero_4 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [dataInProof_2, Function.update_of_ne hw]) (by simp)]
  simpa [dataInProof_2, L2Filtration.botEqZero, radius] using oneBound_3 (L := M.Sub Unit) hM (U v)

theorem updateEqSuccAboveRightInjective {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (expMemC hM hc (Function.update U v ⊥)).fiber (s, 1) =
      (expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1) := by
  have := BinaryForms.natAbsIdentity_4 (dataInProof_2 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (dataInProof_2 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [dataInProof_2]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [dataInProof_2, L2Filtration.botEqZero]

theorem distBound_145 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := distLeOne_5 hM hc U v s
  have h₂ := distLeOne_5 hM hc' U' v s
  have polynomialEqMvPolynomial : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have toFunFinsupp : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [updateEqSuccAboveRightInjective] at h₁ h₂
  simp only [polynomialEqMvPolynomial, toFunFinsupp] at h₂
  linarith [dist_triangle_right ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1))
    ((expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1))]

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
