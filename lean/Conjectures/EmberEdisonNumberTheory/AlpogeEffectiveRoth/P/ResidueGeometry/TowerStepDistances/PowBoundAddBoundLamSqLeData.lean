module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

structure PowBoundAddBoundLamSqLeData (s : Sc) (n C₀ p : ℕ) : Prop where
  powBoundInProof_9 : 10 ≤ s.J
  hLe_6 : 2 ≤ s.t
  addBound_6 : (n : ℝ) + 1 ≤ s.t
  powBoundInProof_15 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  powLePowRightLeTransLe : 16 * s.lam ^ 2 * zilberPinkHeightsIdentity s ≤ 1
  hLogBound_14 : ∀ k ≤ 2 * n + 51, Real.log (s.logHeightLeFinrank_2 n C₀ k) ≤ s.J
  hLogLePow : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.logHeightLeFinrank_2 n C₀ k : ℝ) * s.J ^ 5 ≤ s.logHeightLeFinrank_2 n C₀ (k + 1)
  toSubmoduleBound : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.logHeightLeFinrank_2 n C₀ (k + 1)
  hOneLeP : 1 ≤ p

theorem lamBound_11 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, s.lam ^ c * zilberPinkHeightsIdentity s ≤ s.tiImpl c := by
  filter_upwards [nLeLam c, cBound 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl

theorem subIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, PowBoundAddBoundLamSqLeData s n C₀ p.1 := by
  filter_upwards [cBound 10, lamBound_2, evalEqDep (n + 1), aevalIdentity_9 1 2, lamBound_11 3, cLeLam 16, mulLePow_2 n (by omega : 1 ≤ C₀),
    aevalIdentity_9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, evalEqDep ((n + 4) * C₀ + 21)]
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
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [heightLeFinrank, heightLeFinrank, pow_succ b]
    nlinarith [hbkImpl k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkImpl k))]
  · rw [heightLeFinrank, pow_succ b]
    nlinarith [hbkImpl k]

namespace PowBoundAddBoundLamSqLeData
variable {s : Sc} {n C₀ p : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p)
include h
theorem powBoundLamLe : 2 ≤ s.J := by linarith [h.powBoundInProof_9]
theorem lamStrictBound : 0 < s.lam := by linarith [h.hLe_6, h.powBoundInProof_15]
theorem lamIdentityEqLam : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBound.le
theorem valueNonneg_19 : 0 ≤ s.subringMembership ∧ s.subringMembership ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.hLe_6
  exact ⟨by unfold Sc.subringMembership; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem lamBound_17 : s.lam ≤ hiN s.subringMembership s.lam ∧ (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.valueNonneg_19
  have := h.lamStrictBound
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  constructor <;> nlinarith
theorem expBound_2 : windowMass s.subringMembership ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.valueNonneg_19
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem matrixZModEqPow (r : ℕ) : 1 ≤ s.matrixZMod r ∧ (s.matrixZMod r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.hLe_6])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem mulLeOne_3 {ϱ : ℝ} (hLamBound_3 : ϱ ≤ 2 * s.lam) : 4 * ϱ * zilberPinkHeightsIdentity s ≤ 1 := by
  have := valueNonneg_23 s
  have h1 : 1 ≤ s.lam := by linarith [h.hLe_6, h.powBoundInProof_15]
  have : ϱ * zilberPinkHeightsIdentity s ≤ 2 * s.lam ^ 2 * zilberPinkHeightsIdentity s := by gcongr; nlinarith
  nlinarith [h.powLePowRightLeTransLe, mul_nonneg (sq_nonneg s.lam) (valueNonneg_23 s)]
theorem logBound_27 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLePow.trans h.sq_le
theorem logBound_75 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.logHeightLeFinrank_2 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBound_14 k hk
theorem addBound_22 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.powBoundInProof_9]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem ncardCard (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hJImpl : 0 < s.J := by linarith [h.powBoundInProof_9]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJImpl]; exact h.powBoundInProof_9)
theorem powBoundInProof_87 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
theorem powLeAdd_5 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.logHeightLeFinrank_2 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.powBoundInProof_9]))).trans (h.toSubmoduleBound k)
theorem powBoundInProof_144 (k : ℕ) : (p : ℝ) ^ n / s.logHeightLeFinrank_2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.addBound_22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.toSubmoduleBound k))
  have := h.powBoundInProof_87
  have : 0 < s.J := by linarith [h.powBoundInProof_9]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end PowBoundAddBoundLamSqLeData

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
