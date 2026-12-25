module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem stepEqTop_5 (hz : IsIntegerStepWithin z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem stepEqBot_7 (hz : IsIntegerStepWithin z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem ioiEqStep (hz : IsIntegerStepWithin z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem subEqStep (hz : IsIntegerStepWithin z R) (m : ℤ) : z.rankMeasure {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      L2Filtration.rankMeasure_Ici_eq_val_step, L2Filtration.rankMeasure_Ici_eq_val_step, step, sub_self]

variable (h : L2Filtration.IsOpposite z z') (hz : IsIntegerStepWithin z R)
include h hz

theorem isComplStep (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  ioiEqStep hz a ▸ h.symm.isComplMemIoi a

theorem ceilIntCastAnti : IsIntegerStepWithin z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := FiniteMassSubmoduleSystem.addIdentity_64 (isComplStep h hz a)
    have h₂ := FiniteMassSubmoduleSystem.addIdentity_64 (isComplStep h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (RealValuedLattice.aEqB_3 (z'.anti (Int.le_ceil a)) (by rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]; linarith)).symm
  · have := isComplStep h hz (-R : ℤ)
    rw [Int.ceil_intCast, stepEqBot_7 hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := isComplStep h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, stepEqTop_5 hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem isComplStep_3 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := isComplStep h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure SubalgebraEndTopIntIdemData (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  topInProof : L2Filtration.IsOpposite z z'
  int : IsIntegerStepWithin z R
  idem : ∀ m, e m * e m = e m
  evalDistinct : ∀ m : ℤ, subInProof_3 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, subInProof_3 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem existsIdemEvalDistinct : ∃ e, SubalgebraEndTopIntIdemData z z' R e := by
  choose e idem evalDistinct ker using fun m => mulEqSub (isComplStep_3 h hz m)
  exact ⟨e, h, hz, idem, evalDistinct, ker⟩

omit h hz
def oneLeValuation (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) (m : ℤ) : M.toSubmoduleSystem.subalgebraEnd := e m - e (m + 1)

namespace SubalgebraEndTopIntIdemData
variable {e : ℤ → M.toSubmoduleSystem.subalgebraEnd} (c : SubalgebraEndTopIntIdemData z z' R e)
include c

theorem mulEqSub_2 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem topEqStep (m : ℤ) : subInProof_3 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem mulIdentity_260 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (subIffMul (c.idem l)).1 (by rw [c.evalDistinct, c.evalDistinct]; exact z.anti (Int.cast_le.2 hl))

theorem mulIdentity_627 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (subIffMul (f := 1 - e l) (c.mulEqSub_2 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem aEqZero {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  subIff_8.1 ((c.evalDistinct m).trans (stepEqBot_7 c.int hm))

theorem cEqOne {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (subIff_8.1 ((c.ker m).trans (stepEqBot_7 (ceilIntCastAnti c.topInProof c.int) (by omega))))).symm

theorem mulIdentity_273 {l m : ℤ} (hl : l ≤ m) : e l * oneLeValuation e m = oneLeValuation e m := by
  rw [oneLeValuation, mul_sub, c.mulIdentity_260 hl, c.mulIdentity_260 (by omega)]

theorem mulEqZero_30 {l m : ℤ} (hl : m < l) : e l * oneLeValuation e m = 0 := by
  rw [oneLeValuation, mul_sub, c.mulIdentity_627 hl.le, c.mulIdentity_627 (by omega), sub_self]

theorem mulIdentity_814 {l m : ℤ} (hl : l ≤ m) : oneLeValuation e m * e l = oneLeValuation e m := by
  rw [oneLeValuation, sub_mul, c.mulIdentity_627 hl, c.mulIdentity_627 (by omega)]

theorem mulEqZero_41 {l m : ℤ} (hl : m < l) : oneLeValuation e m * e l = 0 := by
  rw [oneLeValuation, sub_mul, c.mulIdentity_260 hl.le, c.mulIdentity_260 (by omega), sub_self]

theorem mulIdentity_187 (m : ℤ) : oneLeValuation e m * oneLeValuation e m = oneLeValuation e m := by
  rw [oneLeValuation.eq_1 e m, sub_mul, ← oneLeValuation, c.mulIdentity_273 le_rfl, c.mulEqZero_30 (by omega), sub_zero]

theorem mulEqZero_12 {l m : ℤ} (hl : l ≠ m) : oneLeValuation e l * oneLeValuation e m = 0 := by
  rw [oneLeValuation.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.mulIdentity_273 hl.le, c.mulIdentity_273 (by omega), sub_self]
  · rw [c.mulEqZero_30 hl, c.mulEqZero_30 (by omega), sub_self]

theorem iccEqOne : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, oneLeValuation e m = 1 := by
  have addLeMultiplicative : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, oneLeValuation e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.cEqOne (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, oneLeValuation]
      abel
  rw [addLeMultiplicative R (by omega), c.aEqZero (by omega), sub_zero]

theorem topEqStep_2 (m : ℤ) : subInProof_3 (oneLeValuation e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have submoduleSrcGt : e m * (1 - e (m + 1)) = oneLeValuation e m := by rw [mul_sub, mul_one, c.mulIdentity_260 (by omega), oneLeValuation]
  rw [← c.evalDistinct, ← c.topEqStep, subIdentity_51 (c.idem m) (c.mulEqSub_2 _), submoduleSrcGt]
  rw [submoduleSrcGt, sub_mul, one_mul, c.mulIdentity_627 (by omega), oneLeValuation]

theorem subBound_50 {f : M.toSubmoduleSystem.subalgebraEnd} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → oneLeValuation e i * f = 0) :
    subInProof_3 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (subInProof_3 (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.iccEqOne, Finset.sum_mul]
  refine sumLeB fun i _ => ?_
  by_cases hi : p i
  · exact (subBound_9 _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, botIdentity]
    exact bot_le

theorem stepEqSub_3 (m : ℤ) : z.step m = ⨆ i ≥ m, (subInProof_3 (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.evalDistinct]
    exact c.subBound_50 fun i hi => c.mulEqZero_41 (not_le.1 hi)
  · rw [c.topEqStep_2]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem stepEqSub_2 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (subInProof_3 (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.topEqStep]
    exact c.subBound_50 fun i hi => by rw [mul_sub, mul_one, c.mulIdentity_814 (by omega), sub_self]
  · rw [c.topEqStep_2]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem iffTopSubIff (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' S ↔ ∀ m, S.subInProof_3 (e m) ≤ S := by
  simp only [c.topInProof.sEqStep_2, subIff_10 (c.idem _), c.evalDistinct, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (subEqStep c.int m).1
    have mulMemOfReal := (subEqStep (ceilIntCastAnti c.topInProof c.int) (1 - m)).2
    rwa [(subEqStep c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, mulMemOfReal] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem sEqStep_2 (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' S ↔ ∀ m, S.subInProof_3 (oneLeValuation e m) ≤ S := by
  rw [c.iffTopSubIff]
  refine ⟨fun hS m => (sBound_3 _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.iccEqOne, Finset.mul_sum]
  refine sumLeB fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.mulIdentity_273 hi]
    exact hS i
  · rw [c.mulEqZero_30 hi, botIdentity]
    exact bot_le
end SubalgebraEndTopIntIdemData

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
