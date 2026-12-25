import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.KLtPow2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
structure _root_.Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData (s : Sc) (n C₀ p : ℕ) : Prop where
  powBoundInProof_9 : 10 ≤ s.J
  hLe_6 : 2 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)
  addBound_6 : (n : ℝ) + 1 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)
  powBoundInProof_15 : (Arithmetic.ScaleRegime.sumIffAeval s) ≤ s.lam
  sq_le : (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 ≤ s.J
  powLePowRightLeTransLe : 16 * s.lam ^ 2 * zilberPinkHeightsIdentity s ≤ 1
  hLogBound_14 : ∀ k ≤ 2 * n + 51, Real.log (s.logHeightLeFinrank_2 n C₀ k) ≤ s.J
  hLogLePow : Real.log (p ^ n : ℕ) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2
  ratio : ∀ k, 2 * (s.logHeightLeFinrank_2 n C₀ k : ℝ) * s.J ^ 5 ≤ s.logHeightLeFinrank_2 n C₀ (k + 1)
  toSubmoduleBound : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.logHeightLeFinrank_2 n C₀ (k + 1)
  hOneLeP : 1 ≤ p
theorem _root_.Arithmetic.ScaleRegime.lamBound_11 (c : ℕ)
    (hAddLeArithmetic : 4 * c + 1 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, s.lam ^ c * zilberPinkHeightsIdentity s ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.nLeLam c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s h h0
  clear hAddLeArithmetic
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.Arithmetic.ScaleRegime.subIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData s n C₀ p.1 := by
  filter_upwards [Arithmetic.ScaleRegime.cBound 10 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.evalEqDep (n + 1) (Arithmetic.ScaleRegime.addLeSubring n),
    Arithmetic.ScaleRegime.aevalIdentity_9 1 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_11 3 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cLeLam 16 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.mulLePow_2 n (by omega : 1 ≤ C₀),
    Arithmetic.ScaleRegime.aevalIdentity_9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic.ScaleRegime.addLeSubring_4 n C₀) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.evalEqDep ((n + 4) * C₀ + 21) (Arithmetic.ScaleRegime.addLeSubring_7 n C₀)]
    with s hJImpl ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ hn hsq hκ expInProof_148 ⟨_, hMulEqBy_2, hbase⟩ differentiableOnEqExp hc p
  set b : ℝ := (s.algebraMapIdentity n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCMCondition_4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    isCMCondition_4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have heightLeFinrank : ∀ k, (s.logHeightLeFinrank_2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logHeightLeFinrank_2, hb]
  have hbkImpl : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJImpl, ht, hn, htlImpl, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiImpl 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberPinkHeightsIdentity s ≤ s.lam * s.lam ^ 2 * zilberPinkHeightsIdentity s := by gcongr; exact valueNonneg_23 s
      _ = s.lam ^ 3 * zilberPinkHeightsIdentity s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logHeightLeFinrank_2 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [heightLeFinrank]; positivity) (by rw [heightLeFinrank, pow_succ]; nlinarith [hbkImpl k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (Arithmetic.ScaleRegime.sumIffAeval s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := by nlinarith
  · rw [heightLeFinrank, heightLeFinrank, pow_succ b]
    nlinarith [hbkImpl k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkImpl k))]
  · rw [heightLeFinrank, pow_succ b]
    nlinarith [hbkImpl k]
namespace PowBoundAddBoundLamSqLeData
variable {s : Sc} {n C₀ p : ℕ} (h : Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData s n C₀ p)
include h
theorem _root_.Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData.powBoundLamLe : 2 ≤ s.J := by linarith [h.powBoundInProof_9]
theorem _root_.Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData.logBound_27 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLePow.trans h.sq_le
theorem _root_.Arithmetic.ScaleRegime.PowBoundAddBoundLamSqLeData.ncardCard (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hJImpl : 0 < s.J := by linarith [h.powBoundInProof_9]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJImpl]; exact h.powBoundInProof_9)
end PowBoundAddBoundLamSqLeData
end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
