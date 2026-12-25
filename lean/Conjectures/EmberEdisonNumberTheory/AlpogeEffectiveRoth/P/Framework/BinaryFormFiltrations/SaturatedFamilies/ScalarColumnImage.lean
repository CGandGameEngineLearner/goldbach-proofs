module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.HAVal
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem algebraicClosureLePow {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure ComplIsComplStepRevData (M : FiniteMassSubmoduleSystem.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  revInProof_3 : IsIntegerStepWithin x₀ R
  isIntegralIff : IsIntegerStepWithin x' R
  revInProof : IsIntegerStepWithin x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace ComplIsComplStepRevData
variable (T : ComplIsComplStepRevData M)

def rangeBound (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem rangeBoundNeZero (v : Fin 3) : (rangeBound K v).det ≠ 0 := by fin_cases v <;> simp [rangeBound, Matrix.det_fin_two]

theorem pairwiseNeRangeBound : Pairwise fun v w => rangeBound K v 0 0 * rangeBound K w 0 1 ≠ rangeBound K v 0 1 * rangeBound K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [rangeBound]

theorem finCasesExacts_6 (v : Fin 3) : IsIntegerStepWithin (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.revInProof_3, T.isIntegralIff, T.revInProof]

def valuationLePow_3 : Data M 3 := ⟨rangeBound K, rangeBoundNeZero, pairwiseNeRangeBound, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.finCasesExacts_6⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem monotoneInProof_5 : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem monotoneInProof_36 : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem mulIdentity_350 : T.valuationLePow_3.sumR = 3 * T.R := by simp [Data.sumR, valuationLePow_3]

theorem subEqBot_21 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem addEqZero_13 : T.x₀.firstMoment + T.x'.firstMoment = 0 := by
  have h₀ := T.revInProof_3.addEqRange
  have h' := T.isIntegralIff.addEqRange
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), rank (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), rank (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.mass := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.mass) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← rank_sup_add_rank_inf, h.sup_eq_top, h.inf_eq_bot, FiniteMassSubmoduleSystem.rank_bot, add_zero, FiniteMassSubmoduleSystem.mass]
  linarith

theorem arithmeticActionEqRev (e : ℕ) (y : Fin e → M.W) (i : Fin e) : arithmeticAction M.W (symPowMatrix (rangeBound K 1) e) y i = y i.rev := by
  rw [arithmeticActionEqSum, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [symPowMatrix, rowPolynomial, rangeBound, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [symPowMatrix, rowPolynomial, rangeBound, coeff_X_pow, this]

theorem aevalIdentityEqOne_2 (e : ℕ) : aevalIdentity_6 K e * symPowMatrix (rangeBound K 2) e = 1 := by
  ext j k
  have bas : submoduleInProof_28.linearIndependentMemSubmodule (rangeBound K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [submoduleInProof_28.linearIndependentMemSubmodule, rowPolynomial, rangeBound, sub_eq_add_neg]
  have h := submoduleInProof_28.coeffIdentity_55 (taylor (1 : K)) (submoduleInProof_28.degreeLtE_4 (rangeBound K 2) k.2) j
  have hTaylorEqPow : taylor (1 : K) (submoduleInProof_28.linearIndependentMemSubmodule (rangeBound K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [hTaylorEqPow, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem aevalIdentityLeRangeBound (e : ℕ) : T.valuationLePow_3.sections e ≤ mvPowerSeries_2 T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ analyticAtIdentity ((T.valuationLePow_3.z v).step (T.R - j))) ∧
      arithmeticAction M.W (symPowMatrix (rangeBound K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (piSubspace fun j : Fin e =>
      (T.valuationLePow_3.z v).step (T.valuationLePow_3.R v - j)).map (symPowMatrix (T.valuationLePow_3.g v) e)) v hf
    exact ⟨y, (iffEquivIdentity _ _).1 hy, h⟩
  refine ⟨(iffEquivIdentity _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show rangeBound K 0 = 1 from rfl, matrixEqOne_3, arithmeticActionEqEval]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [arithmeticActionEqRev, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [SubmoduleSystem.Sub.comapSubmoduleEqComap, SetLike.mem_coe, Submodule.mem_comap, arithmeticActionIdentity_4, aevalIdentityEqOne_2, arithmeticActionEqEval]
    refine (iffEquivIdentity _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def scalarColumnImage (s d : ℕ) : ℝ := rank (T.P (T.R - s)) - rank (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem scalarColumnImageNonneg (s d : ℕ) : 0 ≤ T.scalarColumnImage s d := sub_nonneg.2 (powLePowLeftSuccLeSuccLe (valBound _ _))

def logDet (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, rank (T.x₁.step ((3 * T.R : ℕ) - j)) - rank (T.valuationLePow_3.sections e)

theorem logDetNonneg {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.logDet e := by
  have := powLePowLeftSuccLeSuccLe (T.aevalIdentityLeRangeBound e)
  rw [botIdentity_22 fun i hi => T.subEqBot_21 he hi, FiniteMassSubmoduleSystem.rank_bot] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => valueNonneg_5 _))

theorem rangeLeLogDet (t : ℕ) : ∑ s ∈ Finset.range t, T.scalarColumnImage s (t - s) ≤ T.logDet (2 * T.R + t) := by
  have h := (powLePowLeftSuccLeSuccLe (T.aevalIdentityLeRangeBound (2 * T.R + t))).trans
    (addLeRange T.monotoneInProof_5 T.monotoneInProof_36 (fun i hi => T.subEqBot_21 le_rfl hi) t T.R)
  simp only [scalarColumnImage, Finset.sum_sub_distrib, logDet, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => valueNonneg_5 _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem rangeEqPow_12 {z : M.F} {ρ : ℕ} (hz : IsIntegerStepWithin z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), rank (z.step (ρ - j)) =
      (radius z ^ 2 + (2 * ρ + 1) * z.firstMoment + ρ * (ρ + 1) * M.mass) / 2 := by
  let D : Data M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.sumR = ρ := by simp [Data.sumR, D]
  have h := D.rangeEqSum hp
  simp only [D.rangeIdentity_12 hp, sumIdentitySumUnivOneEq D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem rangeEqPow_3 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.logDet (e + 1) = (radius T.x₁ ^ 2 - radius (T.valuationLePow_3.saturatedFiltration.fiber q) ^ 2) / 2 := by
  have h := T.valuationLePow_3.rangeEqSum hq
  have hm : ∑ v, (T.valuationLePow_3.z v).firstMoment = T.x₁.firstMoment := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.firstMoment) T.addEqZero_13).trans (zero_add _)
  rw [T.mulIdentity_350, hm] at h
  simp only [logDet, Finset.sum_sub_distrib]
  rw [h, rangeEqPow_12 (T.revInProof.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem scalarColumnImageStrictBound {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.scalarColumnImage (s₀ + a) (u + 1) ≤ (radius T.x₁ ^ 2 - radius (T.valuationLePow_3.saturatedFiltration.fiber q) ^ 2) / 2 := by
  refine algebraicClosureLePow T.scalarColumnImageNonneg hW hT ?_
  rw [← T.rangeEqPow_3 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.logDetNonneg (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.rangeLeLogDet (t + 1)

end ComplIsComplStepRevData
end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
