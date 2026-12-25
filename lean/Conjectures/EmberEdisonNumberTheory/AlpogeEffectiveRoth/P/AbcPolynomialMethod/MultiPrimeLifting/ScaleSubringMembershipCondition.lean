import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale

noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

def ScaleSubringMembershipCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n),
  ((leCeilPrimes W.naturalInProof_14 W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 ∧
  zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 ≤ PrimePowerModules.zetaInProof (subringMembership W.scale) W.subringMembershipScale_3 ∧
  PrimePowerModules.zetaInProof (subringMembership W.scale) W.subringMembershipScale_3 ≤ (1 + 3 / W.logScale_3 ^ 2) * zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 ∧
  PrimePowerModules.zetaInProof (subringMembership W.scale) W.subringMembershipScale_3 ≤
    2 / 5 * ((leCeilPrimes W.naturalInProof_14 W.scale : ℕ) : ℝ) ^ 2

private theorem powBoundInProof_828 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem logScaleLarge : ScaleSubringMembershipCondition := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.logScale_3 := by
    have := W.largeImpl.hPowBound_14.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.naturalInProof_14 ≠ 0 := by have := W.largeImpl.hBBound_2; omega
  set t := W.logScale_3
  set L := t ^ W.naturalInProof_14
  set η := subringMembership W.scale
  set lam := ((leCeilPrimes W.naturalInProof_14 W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have hValueNonneg_4 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := rangeBoundSqNonneg (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    hValueNonneg_4 (by linarith) (by linarith)
  have hmem := memImagePosMem (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    hValueNonneg_4 (by linarith) (by linarith)
  have hX := PrimePowerModules.SideWindowsTheory.sumBound_18 (Λ := W.subringMembershipScale_3) hValueNonneg_4 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 - _| ≤ _ at hs
  change zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 ≤ _ ∧ _ ≤ (1 + η) ^ 2 * zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 at hX
  set K := zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3
  set X := PrimePowerModules.zetaInProof η W.subringMembershipScale_3
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hLogEqLogBound : L ≤ lam := logBound_17
  have hLogEqCeilLtAddOne : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have hLBound_2 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have hPowIdentity_538 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPowIdentity_538 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (powBoundInProof_828 hValueNonneg_4.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end ExplicitBounds
