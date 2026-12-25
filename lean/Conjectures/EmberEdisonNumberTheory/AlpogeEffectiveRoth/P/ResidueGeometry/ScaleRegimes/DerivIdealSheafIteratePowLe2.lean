import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AddNeLog2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
import Mathlib.Algebra.Order.Star.Real

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
structure _root_.Arithmetic.ScaleRegime.toAffinePoint_2 (s : Sc) : Prop where
  t : 100 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)
  lam : 100 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.Arithmetic.ScaleRegime.subIff_6 : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, Arithmetic.ScaleRegime.toAffinePoint_2 s := by
  filter_upwards [Arithmetic.ScaleRegime.evalEqDep 100 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.aevalIdentity_9 100 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffinePoint_2
variable {s : Sc} (h : Arithmetic.ScaleRegime.toAffinePoint_2 s)
include h
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.valuePos_5 : 0 < (Arithmetic.ScaleRegime.sumIffAeval s) := by linarith [h.t]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.mulLePow_10 : 100 * (Arithmetic.ScaleRegime.sumIffAeval s) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := by nlinarith [h.t]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.factorialBound : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow_10]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.logBound_2 : 1 ≤ s.lam := by linarith [h.factorialBound]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.lamStrictBound : 0 < s.lam := by linarith [h.factorialBound]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.valuePos_4 (a : ℕ) : 0 < (Arithmetic.ScaleRegime.erImpl s) a := pow_pos (inv_pos.2 h.valuePos_5) a
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.valuePos_21 (c : ℕ) : 0 < s.tiImpl c := pow_pos (inv_pos.2 h.lamStrictBound) c
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.powLePowOfLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : (Arithmetic.ScaleRegime.erImpl s) b ≤ (Arithmetic.ScaleRegime.erImpl s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valuePos_5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.powLePowOfLeOneInvPosLe_2 {a b : ℕ} (hab : a ≤ b) : s.tiImpl b ≤ s.tiImpl a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBound).le (inv_le_one_of_one_le₀ h.logBound_2) hab
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.oneBound_14 (c : ℕ) : s.tiImpl c ≤ 1 := h.powLePowOfLeOneInvPosLe_2 (Nat.zero_le c)
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.lamEqOne : s.lam * s.tiImpl 1 = 1 := by rw [Sc.tiImpl, pow_one, mul_inv_cancel₀ h.lamStrictBound.ne']
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.powIdentity_20 (r a : ℕ) : (Arithmetic.ScaleRegime.sumIffAeval s) ^ r * (Arithmetic.ScaleRegime.erImpl s) (a + r) = (Arithmetic.ScaleRegime.erImpl s) a := by
  rw [Arithmetic.ScaleRegime.erImpl, Arithmetic.ScaleRegime.erImpl, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valuePos_5.ne', one_pow, mul_one]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.addBound_26 (a : ℕ) : 100 * (Arithmetic.ScaleRegime.erImpl s) (a + 1) ≤ (Arithmetic.ScaleRegime.erImpl s) a := by
  rw [← h.powIdentity_20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valuePos_4 _).le
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.mulBoundInProof_8 {a b : ℕ} (hab : a < b) : 100 * (Arithmetic.ScaleRegime.erImpl s) b ≤ (Arithmetic.ScaleRegime.erImpl s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLePowOfLeOneInvPosLe hab) (by norm_num)) (h.addBound_26 a)
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.mulLeOne_2 {a : ℕ} (ha : 0 < a) : 100 * (Arithmetic.ScaleRegime.erImpl s) a ≤ 1 := h.mulBoundInProof_8 ha
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.derivIdealSheafIterate_pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBound_2 hab
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.lamBound_7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.factorialBound (pow_pos h.lamStrictBound a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivIdealSheafIterate_pow_le hab
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBound_2
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.lamBound_8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBound_7 ha, h.lamBound_7 hb, h.oneLeLam m]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.lamBound_10 : 100 * (s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBound]
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.powBoundInProof_52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBound_2.trans h.J) three_ne_zero
end toAffinePoint_2
theorem _root_.Arithmetic.ScaleRegime.oneBound_31 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, 1 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [Arithmetic.ScaleRegime.mulLePow_2 n h,
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
