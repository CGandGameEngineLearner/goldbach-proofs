module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Cells
variable {c : TopIntSmulSubData M} {π : ℤ → M.toSubmoduleSystem.subalgebraEnd}

theorem subLeStep (evalDistinct : ∀ m, Sub.subInProof_3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.subInProof_3 (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [L2Filtration.stepEqBot]
  · rw [evalDistinct, L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem stepEqBot_12 (supportIdentity : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.subInProof_3 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).subInProof_3 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, RadialMetricAction.zero_smul', L2Filtration.constIdentity_2, L2Filtration.constEqBot_3 (by simpa using hb), Sub.subEqBot_5]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, FiniteMassSubmoduleSystem.subIdentity_11]
    refine iSup_eq_bot.2 fun i => ?_
    rw [FiniteMassSubmoduleSystem.subIdentity_11]
    exact iSup_eq_bot.2 fun hi => by rw [← mulIdentity_15, supportIdentity m i (lt.trans_le hi).ne, botIdentity]

theorem stepBoundInProof_26 (supportIdentity : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.subInProof_3 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).subInProof_3 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← aIdentity_4 (x.step a ⊓ _), ← total]
  refine sumLeB fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (monotoneLLe _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (monotoneLLe _ inf_le_right).trans ((stepEqBot_12 supportIdentity steps n hb).trans_le bot_le)

theorem natAbsLeStep (evalDistinct : ∀ m, Sub.subInProof_3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).subInProof_3 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.shift (n * m : ℤ)).step a).subInProof_3 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := L2Filtration.stepBoundInProof_3 x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [L2Filtration.natAbsEqStep, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((monotoneLLe _ le_top).trans (subLeStep evalDistinct n m))).trans box
end Cells

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
