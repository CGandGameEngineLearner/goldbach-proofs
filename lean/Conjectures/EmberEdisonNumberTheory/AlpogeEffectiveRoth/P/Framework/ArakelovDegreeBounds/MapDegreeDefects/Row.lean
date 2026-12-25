module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.FromColsHS
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
open RadialMetricAction (conePairing matrixIdentity)
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem fromColsLeLog_2 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.IsStepGenerated S) (hV : A.IsStepGenerated V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : StepLogCondition_2 g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (directSumSubspace S V) (fromCols t (x • (t * g))) ≤ d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank V * Real.log |(x : ℝ)| +
      4 * lamBinEntropy (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (SubmoduleSystem.Sub.hIdentity t g V).ge.trans (monoIdentity t h)
  have add := optionEquivLeftEqZero d hS (submoduleSystemDirectSumSubmodules hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [matrixInProof_246 k i, hg k i])
    (by rw [directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, comapSubmoduleEqTop]; exact le_top)
    (by rw [directSumSubmodulesIdentity, sup_eq_left.2 le])
  have raise := aevalEqPolynomial_2 d hS hV le hx
  have := monotoneInProof_4 (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem submatrixIdentity_18 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (reindexSubspace e S) t = d.rationalMapDegreeDefect S (t.submatrix id e) := by
  rw [← d.submatrixIdentity_6 e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def toFunElim_8 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev towerImpl (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := BinaryForms.piSubspace fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem towerEqLog (hU : A.IsStepGenerated (U 0)) (hr : r 0 ≠ 0) :
    d.rationalMapDegreeDefect (towerImpl U 0) (row r 0) = FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : towerImpl U 0 = reindexSubspace (Equiv.ofUnique Unit (Fin 1)) (U 0) := aEqB fun y => by
    rw [iffEquivIdentity, iffSub, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, submatrixIdentity_18 d _ hU, e₂, d.addIdentity_31 hU _ hr, d.matrixEqZero_11 hU, SubmoduleSystem.Sub.matrixEqS, zero_add]

theorem towerBoundInProof_12 (hU : ∀ i, A.IsStepGenerated (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalMapDegreeDefect (towerImpl U (n + 1)) (row r (n + 1)) ≤ d.rationalMapDegreeDefect (towerImpl U n) (row r n) +
      FiniteMassSubmoduleSystem.rank (U (n + 1)) * Real.log |(x : ℝ)| + 4 * lamBinEntropy (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.IsStepGenerated (towerImpl U n) := submoduleSystem fun _ => hU _
  have e₁ : towerImpl U (n + 1) = reindexSubspace (toFunElim_8 (n + 1)) (directSumSubspace (towerImpl U n) (U (n + 1))) := aEqB fun y => by
    rw [iffEquivIdentity, iffSub, directSumSubmodulesIffInl, iffEquivIdentity, Fin.forall_fin_succ']; rfl
  have last_mul (k i : Unit) : (row r n * g) k i = r n := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [row, g]
    · intro j _ hj
      simp [g, hj]
    · simp
  have e₂ : (row r (n + 1)).submatrix id (toFunElim_8 (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i)
    · rfl
    · change r (n + 1) = x * (row r n * g) k i
      rw [hr, last_mul]
  have hg : StepLogCondition_2 g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ towerImpl U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine iffEquivIdentity.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => arithmeticAction A.M.W g u j) = u := by ext; simp [arithmeticActionEqSum, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => arithmeticAction A.M.W g u j) = 0 := by ext; simp [arithmeticActionEqSum, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := fromColsLeLog_2 d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← submatrixIdentity_18 d _ (submoduleSystemDirectSumSubmodules hT (hU _)), ← e₁] at this

theorem towerLeLog (hU : ∀ i, A.IsStepGenerated (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalMapDegreeDefect (towerImpl U n) (row r n) ≤ FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * lamBinEntropy (2 * n + 1)) := by
  induction n with
  | zero => simp [towerEqLog d (hU 0) hr₀]
  | succ n ih =>
    have step := towerBoundInProof_12 d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (monotoneInProof_4 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem rangeEqAdd {z : A.M.F} {R : ℕ} (hz : BinaryForms.IsIntegerStepWithin z R) :
    ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.firstMoment := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have cardBound_2 := L2Filtration.matrixIdentity_60 R.cast_nonneg hz.2.1 high (L2Filtration.const 1)
  have measurableSetLeVolume := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => conePairing (L2Filtration.ofLatticeElement (z.step a)) (L2Filtration.const 1))
    fun k _ => L2Filtration.intervalIntegrableGtMatrix _ _ _ _
  have iteratedPreimage : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), conePairing (L2Filtration.ofLatticeElement (z.step a)) (L2Filtration.const 1) =
      FiniteMassSubmoduleSystem.rank (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => FiniteMassSubmoduleSystem.rank (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [matrixIdentity _ (L2Filtration.const 1), L2Filtration.matrixEqMul, L2Filtration.matrixIdentityEq, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, FiniteMassSubmoduleSystem.subCardEq]
  have mass : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [iteratedPreimage] at measurableSetLeVolume
  rw [matrixIdentity, L2Filtration.matrixEqMul, L2Filtration.cardEqC, mass] at cardBound_2
  rw [measurableSetLeVolume, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem logBound_9 (R : ℕ) : (2 * R : ℕ) * (4 * lamBinEntropy (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : lamBinEntropy (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [lamBinEntropy, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem oneLeLog_4 {z : A.M.F} {R : ℕ} (hfin : A.IsFiniteStepGenerated z) (hz : BinaryForms.IsIntegerStepWithin z R) (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤ z.firstMoment * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := towerLeLog d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  have powLeAdd := logBound_9 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, rangeEqAdd hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤ _ at this
  linarith

theorem subEqTop_13 {z : A.M.F} {R : ℕ} (hz : BinaryForms.IsIntegerStepWithin z R) (hx : x ≠ 0) :
    ((subInProof_37 z R).map (matrixInProof_110 x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), iffEquivIdentity.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact xMemSub _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [arithmeticActionEqSum, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [matrixInProof_110, smul_smul, hx]

end FromColsCardSumTheory
end ArithmeticProofFramework
