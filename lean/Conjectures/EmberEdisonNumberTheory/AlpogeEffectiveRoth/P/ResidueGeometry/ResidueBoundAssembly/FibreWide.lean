import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AdjoinIdentity3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

private theorem powBoundInProof_838 {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ arithmeticInProof_22 t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [arithmeticInProof_22, pow_succ, div_eq_mul_inv]
  gcongr

private theorem powBoundInProof_852 {t : ℝ} (ht : 1 ≤ t) : arithmeticInProof_22 t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem fibreWide : ArithmeticCondition_89 := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide hSubmoduleLeM hj hz hzJ hε₁ hε₂ hPowBound_73 hPowBound_75 h₁ h₂
  have ok := wide.ok
  have halImpl := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, hrem⟩ := Arithmetic.ScaleRegime.lamBound_28 (n := n) hA h₀ 4 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in Arithmetic.ScaleRegime.subIff_2, P s) → P s := fun h => Arithmetic.ScaleRegime.iffSubIffSubring.1 h s ok
  have hrem := ev hrem
  have hVarsSubsetUniv := ev (Arithmetic.ScaleRegime.addNeLog n (C₀ := 10) (by omega))
  have hloc := ev (Arithmetic.ScaleRegime.submoduleBound_5 n h₀ 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)))
  have mulEqCard := ev (Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := 10) (by omega))
  obtain ⟨-, equationInProof⟩ := ev Arithmetic.ScaleRegime.lamNonneg
  have hti := ev (Arithmetic.ScaleRegime.mulBoundInProof_7 8 6 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev Arithmetic.ScaleRegime.antitoneStrictBound
  have hκ := ev (Arithmetic.ScaleRegime.aevalIdentity_9 2 7 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (by omega))
  have hJlImpl := ev (Arithmetic.ScaleRegime.lamBound 2 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)))
  obtain ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ := ev Arithmetic.ScaleRegime.lamBound_2
  have hExpIdentity_15 := ev (Arithmetic.ScaleRegime.evalEqDep 16 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lamBound_13 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  have hJImpl : 16 ≤ s.J := hExpIdentity_15.trans (htlImpl.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, differentiableOnEqExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => addIdentity_35 _ j
  have zero : ∀ p, (𝒮 p).T.ValuationMvPolynomialCondition j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [TowerConstantsImpl.ValuationMvPolynomialCondition, toNNRealInProof_10]
  set k := sumIdentity_11 (sumIffAeval s) + 2 with hk
  have nonnegativeStarIdentity := submoduleInProof_83 (J := s.J) (z := z / 2 + s.logSubIff n 10) (by linarith) (by linarith) 0
  have sY := submoduleInProof_83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have existsDenCast : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ sumIffAeval s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ sumIffAeval s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, sumIdentity_11, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (existsIdealMvPolynomial k v) (by
    simpa [existsIdealMvPolynomial] using (Nat.cast_le.2 v.2.le).trans existsDenCast)
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valuationIdentity_2 isOpenMemTarget hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValuationMvPolynomialCondition j 1) ((𝒮 p).T.G j) _ _
    (expSubIff z) (E' p) (icc_5 _ hj m₁) (zero p ▸ icc_5 _ hj m₀) (loLe _ hj m₁) (zero p ▸ loLe _ hj m₀) nonnegativeStarIdentity.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : Arithmetic.ScaleRegime.IndepCondition d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    valuationIdentity_2, fun p v => locInProof_15 (by linarith) (valuationIdentity_2 p) (isOpenMemTarget p) (hg v)⟩
  obtain ⟨w, logHeightLeNum, hred⟩ := fibre (Q := expSubIff z) U hA wide hSubmoduleLeM hj hQ (by linarith) hε₁ hε₂ hPowBound_73 hPowBound_75
  have t1 : 1 ≤ sumIffAeval s := by linarith
  have hSupportEqSumLeCardNsmul := powBoundInProof_838 t1
  have hNLeT_2 := powBoundInProof_852 t1
  have e5 : (sumIffAeval s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (sumIffAeval s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (sumIffAeval s)⁻¹ ^ 5 ≤ (sumIffAeval s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have hti' : 8 * s.tiImpl 1 ≤ arithmeticInProof_22 (sumIffAeval s) := hti.trans hSupportEqSumLeCardNsmul
  have hslImpl : valuationIdentity_5 s * Real.log (expSubIff z) ≤ s.lam * s.J :=
    mul_le_mul equationInProof (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have hUnfoldIdentity_5 := pos 1
  have hfin := hrem 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * arithmeticInProof_22 (sumIffAeval s)) _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine Arithmetic.ScaleRegime.arithmeticInProof_23 hfin le_rfl ?_
    have := powBoundInProof_35 (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using hJlImpl
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : erImpl s 5 = (sumIffAeval s)⁻¹ ^ 5 := rfl
    linarith

end Arithmetic.E.WidthExponentTheory
