import GbRelaxedActualPrefixChunk
import GbLongBoundPrefixScales
import GbLongBoundHarmonic
import GbLongBoundCompleted
import GbRelaxedFrozenReceiver

namespace GoldbachLongBoundPrefixClosure

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (mem_idealRange)
open OAI.ConcretePrimeRowBridge (idealGenerator idealGenerator_ne_zero span_idealGenerator)
open OAI.IdealMobiusDivisorSum (idealDivisors)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.CompletedGauss (norm_at_least_one)
open OAI.SecondPassArithmetic (normHeightTwist normHeightTwist_norm_le)
open GoldbachActualFinitePrefixIdentity GoldbachActualSmallCommonFrequencyTail
open GoldbachRelaxedActualPrefixChunk GoldbachEventualPrefixReceiver
open GoldbachLongBoundPrefixScales GoldbachLongBoundHarmonic GoldbachLongBoundFrequencyTail
open GoldbachLongBoundCompleted GoldbachRelaxedEnergyBridge GoldbachRelaxedFrozenReceiver
open GoldbachSexticDirectDetector GoldbachSexticGcdEnergy
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

private theorem excluded_nonzero (q : ℕ) : excludedGenerator (reflectionExcludedPrimes q) ≠ 0 := by
  unfold excludedGenerator
  apply idealGenerator_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun P hP => (reflectionExcludedPrimes_prime q P hP).ne_zero)

private theorem norm_real_inv_mul (X : ℝ) (hX : 0 < X) (v : ℂ) :
    ‖(X : ℂ)⁻¹ * v‖ = ‖v‖ / X := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 2200000 in
/-- The finite prefix has the required uniform bound after the physical
    keys are summed with both reciprocal ideal norms. -/
theorem actual_relaxed_small_common_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Φ : 𝓢(ℝ, ℂ)) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    HasRelaxedSmallCommonPrefixBudget Φ χ a b := by
  obtain ⟨L, _, degree, hChunk⟩ := relaxed_actual_finite_prefix_chunk_bound q χ Φ a b ha hb
  obtain ⟨Csum, hCsum, hSum⟩ := sum_harmonic_integrated_prefix_chunks
  obtain ⟨ZL, hZL, hCL⟩ := eventually_constant_le_small_power L (1 / 4000) (by norm_num)
  obtain ⟨Za, hZa, hCa⟩ := eventually_relaxed_normalized_unit_vanish a ha
  refine ⟨2 * degree, ?_⟩
  intro W hsW hW M Dm hM hWM _hDm
  obtain ⟨C, hC, hCW⟩ := hChunk W hsW hW
  let S := reflectionExcludedPrimes q
  obtain ⟨Zm, hZm, hCm⟩ := eventually_relaxed_source_mask_cap (excludedGenerator S) Dm
  let Z₀ := max ZL (max Za Zm)
  have hZ₀ : 1 < Z₀ := hZL.trans_le (le_max_left _ _)
  obtain ⟨Csmall, hCsmall, hSmall⟩ := normalized_relaxed_prefix_bounded_scales Φ Z₀ hZ₀.le
  let C' := Csum * C + Csmall * M ^ 2
  refine ⟨C', by unfold C'; positivity, ?_⟩
  intro D θ Z k y r ν w hZ hk hr hν _hw hw' hrow hcol hbZ hD hReq Ψ hΨ m hm hmcap f
  obtain ⟨hk', hy, hr', hν'⟩ := relaxed_critical_prefix_range hr hν hrow hcol hReq
  have hkMax : k ≤ 1 := by linarith only [hr, hrow]
  have hyMax : y ≤ 1 := by linarith only [hcol, hr, hν]
  let X := Z ^ y
  let K := Z ^ k
  let f₀ := idealGenerator f.val
  let Ψθ := normHeightTwist Ψ θ
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψθ m f₀ W X
  let P := (1 + ‖θ‖) ^ (2 * degree)
  let E := Z ^ (1 - r + 3 / 20)
  change ‖relaxedSmallCommonDualPrefix Φ Z k y cols coef‖ / X ≤ C' * P * E
  by_cases hZZ : Z₀ ≤ Z
  · let groups := (gcdIndices cols).filter (fun G => N[G] < Z ^ (3 / 100 : ℝ))
    let chunk (G E' : Id) := finitePrefixChunk (q := q) Ψθ m f₀ W Φ b X K D G E'
      (dualRowsBelow (factoredDualCap Z k y G E'))
    let B := C * P * Z ^ (1 - r + 2999 / 20000)
    have hz := zero_lt_one.trans hZ
    have hX : 0 < X := Real.rpow_pos_of_pos hz _
    have hZL' : ZL ≤ Z := (le_max_left ZL (max Za Zm)).trans hZZ
    have hZa' : Za ≤ Z := ((le_max_left Za Zm).trans (le_max_right ZL (max Za Zm))).trans hZZ
    have hZm' : Zm ≤ Z := ((le_max_right Za Zm).trans (le_max_right ZL (max Za Zm))).trans hZZ
    have hM' : N[J[m * excludedGenerator S]] ≤ Z ^ (3 / 50 : ℝ) := hCm Z r hZm' hr' m hmcap
    have hm₀ : m * excludedGenerator S ≠ 0 := mul_ne_zero hm (excluded_nonzero q)
    have hF := mem_idealRange.mp f.property
    have hf : f₀ ≠ 0 := idealGenerator_ne_zero f.val hF.1.1
    have hfN : N[J[f₀]] ≤ Z ^ ν := by simpa only [f₀, span_idealGenerator] using hF.2
    have hMem (G : Id) (hG : G ∈ groups) : G ∈ outsideSquarefreeIdeals S D :=
      gcd_index_outside_squarefree S D b X G (Finset.mem_filter.mp hG).1
    have hGroups (G : Id) (hG : G ∈ groups) : G ≠ 0 ∧ N[G] ≤ Z ^ (3 / 100 : ℝ) :=
      ⟨(Finset.mem_filter.mp (hMem G hG)).2.ne_zero, (Finset.mem_filter.mp hG).2.le⟩
    have hGroups' (G : Id) (hG : G ∈ groups) : G ≠ 0 ∧ N[G] ≤ Z ^ 2 := by
      obtain ⟨h0, hcap⟩ := hGroups G hG
      refine ⟨h0, hcap.trans ?_⟩
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num)
    have hData (G : Id) (hG : G ∈ groups) (E' : Id) (hE : E' ∈ idealDivisors G) :
        HasHarmonicIntegratedChunkBound Z B (2 * degree) G (chunk G E') := by
      obtain ⟨hG₀, hGcap⟩ := hGroups G hG
      let g := Real.logb Z N[G]
      have hgEq : Z ^ g = N[G] :=
        Real.rpow_logb hz hZ.ne' (zero_lt_one.trans_le (norm_at_least_one G hG₀))
      have hg : g ≤ 3 / 100 := (Real.rpow_le_rpow_left_iff hZ).mp (hgEq.symm ▸ hGcap)
      have hy₀ : 7 / 8 ≤ y - g := by linarith only [hy, hg]
      have hY : Z ^ y / N[G] = Z ^ (y - g) := by rw [Real.rpow_sub hz, hgEq]
      have hUnit : W (1 / (Z ^ y / N[G])) = 0 := by
        rw [hY]
        exact hCa Z (y - g) hZa' hy₀ W b hsW
      exact hCW D θ Z k y r ν w hZ hk' hy hr hν hν' hw' hrow hcol hbZ.le hD (hCL Z hZL')
        Ψ hΨ m f₀ hf hfN hm₀ hM' G E' (hMem G hG) hGcap hE hUnit
    have hEq : (X : ℂ)⁻¹ * relaxedSmallCommonDualPrefix Φ Z k y cols coef =
        ∑ G ∈ groups, ∑ E' ∈ idealDivisors G, chunk G E' :=
      relaxed_small_common_prefix_eq_chunk_sum (q := q) Ψθ m f₀ W Φ b Z k y D
    calc
      _ = ‖(X : ℂ)⁻¹ * relaxedSmallCommonDualPrefix Φ Z k y cols coef‖ :=
        (norm_real_inv_mul X hX _).symm
      _ = ‖∑ G ∈ groups, ∑ E' ∈ idealDivisors G, chunk G E'‖ :=
        congrArg (fun z : ℂ => ‖z‖) hEq
      _ ≤ Csum * B := hSum Z B (2 * degree) groups chunk hZ.le (by unfold B P; positivity) hGroups' hData
      _ ≤ _ := by
        have hPower : Z ^ (1 - r + 2999 / 20000) ≤ E :=
          Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)
        have hC' : Csum * C ≤ C' := le_add_of_nonneg_right (by positivity)
        rw [show Csum * B = (Csum * C) * P * Z ^ (1 - r + 2999 / 20000) by unfold B; ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC' (by unfold P; positivity)) hPower
          (by positivity) (by unfold C' P; positivity)
  · have hPsi (z : O) : ‖Ψθ z‖ ≤ 1 :=
      (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
    have hX : 1 ≤ b * X := one_le_mul_of_one_le_of_one_le hb
      (Real.one_le_rpow hZ.le (by linarith only [hy]))
    have hP : 1 ≤ P := one_le_pow₀ (by linarith only [norm_nonneg θ])
    have hE : 1 ≤ E := Real.one_le_rpow hZ.le (by linarith only [hr'])
    refine (hSmall S D (reflectionExcludedPrimes_bad q) Ψθ hPsi m f₀ W b M Z k y w hZ
      (le_of_not_ge hZZ) hk' hkMax hy hyMax hw' hX hbZ.le hM hWM).trans ?_
    exact (le_add_of_nonneg_left (mul_nonneg hCsum.le hC.le)).trans
      ((le_mul_of_one_le_right (by positivity) hP).trans (le_mul_of_one_le_right (by positivity) hE))

theorem actual_relaxed_long_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (ha : 0 < a) (hb : 1 ≤ b) : HasRelaxedLongEnergy χ a b := by
  apply relaxed_long_energy_of_small_common_dual χ a b hb
  intro Φ _
  exact relaxed_small_common_dual_of_prefix χ a b hb Φ (actual_relaxed_small_common_prefix χ Φ a b ha hb)

theorem actual_relaxed_frozen_goal : GoldbachFrozenAssembly.frozenGoal := by
  apply frozen_goal_of_relaxed_long_energy
  intro q _ χ A hA
  exact actual_relaxed_long_energy χ _ _ (Real.exp_pos _) (Real.one_le_exp hA)

#print axioms actual_relaxed_small_common_prefix
#print axioms actual_relaxed_long_energy
#print axioms actual_relaxed_frozen_goal

end GoldbachLongBoundPrefixClosure
