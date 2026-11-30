import GbCommonPoissonAggregation
import GbFarGramDivisorFibre

namespace GoldbachLongBoundHarmonic

open OAI.ActualEisensteinCubic
open OAI.IdealMobiusDivisorSum (idealDivisors)
open GoldbachCommonPoissonAggregation GoldbachIntegratedFourierBudget
open GoldbachSexticCompletedRowSplit (inverseNormMass inverseNormMass_nonneg inverseNorm_sum_le)
open MeasureTheory
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem weighted_ideal_mass {Z : ℝ} (hZ : 1 ≤ Z) (S : Finset Id)
    (hS : ∀ I ∈ S, I ≠ 0 ∧ N[I] ≤ Z ^ (2 : ℕ)) :
    (∑ I ∈ S, N[I] ^ (-9999 / 10000 : ℝ)) ≤
      inverseNormMass (10001 / 10000) * Z ^ (1 / 2500 : ℝ) := by
  let A := inverseNormMass (10001 / 10000)
  let H := Z ^ (1 / 2500 : ℝ)
  have hz := zero_le_one.trans hZ
  have hH : 0 ≤ H := Real.rpow_nonneg hz _
  have hTerm (I : Id) (hI : I ∈ S) : N[I] ^ (-9999 / 10000 : ℝ) ≤
      N[I] ^ (-(10001 / 10000) : ℝ) * H := by
    have hn := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one I (hS I hI).1)
    have hp : N[I] ^ (1 / 5000 : ℝ) ≤ H := by
      apply (Real.rpow_le_rpow hn.le (hS I hI).2 (by norm_num)).trans_eq
      unfold H
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
      congr 1
      norm_num
    rw [show (-9999 / 10000 : ℝ) = -(10001 / 10000) + 1 / 5000 by norm_num,
      Real.rpow_add hn]
    exact mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hn.le _)
  calc
    _ ≤ ∑ I ∈ S, N[I] ^ (-(10001 / 10000) : ℝ) * H := Finset.sum_le_sum hTerm
    _ = (∑ I ∈ S, N[I] ^ (-(10001 / 10000) : ℝ)) * H := Finset.sum_mul _ _ _ |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (inverseNorm_sum_le (10001 / 10000) (by norm_num) S (fun I hI => (hS I hI).1)) hH

private theorem ideal_reciprocal_mass {Z : ℝ} (hZ : 1 ≤ Z) (S : Finset Id)
    (hS : ∀ I ∈ S, I ≠ 0 ∧ N[I] ≤ Z ^ (2 : ℕ)) :
    (∑ I ∈ S, 1 / N[I]) ≤ inverseNormMass (10001 / 10000) * Z ^ (1 / 2500 : ℝ) := by
  refine (Finset.sum_le_sum (fun I hI => ?_)).trans (weighted_ideal_mass hZ S hS)
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (OAI.CompletedGauss.norm_at_least_one I (hS I hI).1)
    (by norm_num)

private theorem ideal_divisor_reciprocal_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℝ), 1 ≤ Z → ∀ (S : Finset Id),
      (∀ I ∈ S, I ≠ 0 ∧ N[I] ≤ Z ^ (2 : ℕ)) →
      (∑ I ∈ S, ((idealDivisors I).card : ℝ) / N[I]) ≤
        C * inverseNormMass (10001 / 10000) * Z ^ (1 / 2500 : ℝ) := by
  obtain ⟨C, hC, hCount⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power (1 / 10000) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Z hZ S hS
  calc
    _ ≤ ∑ I ∈ S, C * N[I] ^ (-9999 / 10000 : ℝ) := by
      apply Finset.sum_le_sum
      intro I hI
      have hn := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one I (hS I hI).1)
      calc
        _ ≤ C * N[I] ^ (1 / 10000 : ℝ) / N[I] :=
          div_le_div_of_nonneg_right (hCount I (hS I hI).1) hn.le
        _ = _ := by
          rw [show (-9999 / 10000 : ℝ) = 1 / 10000 + -1 by norm_num, Real.rpow_add hn,
            Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
    _ = C * (∑ I ∈ S, N[I] ^ (-9999 / 10000 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (weighted_ideal_mass hZ S hS) hC.le).trans_eq (by ring)

/-- Each physical key carries the reciprocal norm of its common ideal
    and its secondary divisor. -/
def HasHarmonicIntegratedChunkBound (Z B : ℝ) (degree : ℕ) (G : Id) (chunk : ℂ) : Prop :=
  ∃ (parts : Finset Id) (shells : Finset ℕ) (value : Id → ℕ → ℝ → ℂ),
    (∀ Q ∈ parts, Q ≠ 0 ∧ N[Q] ≤ Z ^ 2) ∧
    (shells.card : ℝ) ≤ shellCountConstant * Z ^ (1 / 5000 : ℝ) ∧
    (∀ Q ∈ parts, ∀ j ∈ shells,
      AEStronglyMeasurable (value Q j) volume ∧ ∀ η,
        ‖value Q j η‖ ≤ (B / (Z ^ (1 / 400 : ℝ) * N[G] * N[Q])) *
          ((1 + ‖η‖) ^ degree * heightDensity degree η)) ∧
    chunk = ∑ Q ∈ parts, ∑ j ∈ shells, ∫ η : ℝ, value Q j η

set_option maxHeartbeats 1200000 in
/-- Integrate the Fourier envelope and sum the common and secondary
    divisors using their reciprocal norm weights. -/
theorem sum_harmonic_integrated_prefix_chunks :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z B : ℝ) (degree : ℕ) (groups : Finset Id)
      (chunk : Id → Id → ℂ), 1 ≤ Z → 0 ≤ B →
      (∀ G ∈ groups, G ≠ 0 ∧ N[G] ≤ Z ^ 2) →
      (∀ G ∈ groups, ∀ E ∈ idealDivisors G,
        HasHarmonicIntegratedChunkBound Z B degree G (chunk G E)) →
      ‖∑ G ∈ groups, ∑ E ∈ idealDivisors G, chunk G E‖ ≤ C * B := by
  obtain ⟨Cdiv, hCdiv, hDiv⟩ := ideal_divisor_reciprocal_mass
  obtain ⟨Cint, hCint, hIntegral⟩ := norm_integral_of_height_budget
  let A := inverseNormMass (10001 / 10000)
  let L := shellCountConstant
  have hA : 0 ≤ A := inverseNormMass_nonneg _
  have hL : 0 ≤ L := by
    unfold L shellCountConstant
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨Cint * L * Cdiv * A ^ 2 + 1, by positivity, ?_⟩
  intro Z B degree groups chunk hZ hB hGroups hChunk
  let H := Z ^ (1 / 2500 : ℝ)
  let J := Z ^ (1 / 5000 : ℝ)
  let T := Z ^ (1 / 400 : ℝ)
  let P := Cint * L * J * A * H * B / T
  have hz := zero_lt_one.trans_le hZ
  have hP : 0 ≤ P := by unfold P H J T; positivity
  have hOne (G : Id) (hG : G ∈ groups) (E : Id) (hE : E ∈ idealDivisors G) :
      ‖chunk G E‖ ≤ P / N[G] := by
    obtain ⟨parts, shells, val, hParts, hShell, hVal, hEq⟩ := hChunk G hG E hE
    have hGN := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one G (hGroups G hG).1)
    have hSum (Q : Id) (hQ : Q ∈ parts) :
        ‖∑ j ∈ shells, ∫ η : ℝ, val Q j η‖ ≤
          (Cint * L * J * B / (T * N[G])) * (1 / N[Q]) := by
      have hQN := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one Q (hParts Q hQ).1)
      have hE₀ : 0 ≤ B / (T * N[G] * N[Q]) := by unfold T; positivity
      calc
        _ ≤ ∑ j ∈ shells, Cint * (B / (T * N[G] * N[Q])) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj =>
            (hIntegral _ degree _ hE₀ (hVal Q hQ j hj).1 (hVal Q hQ j hj).2).2))
        _ = (shells.card : ℝ) * (Cint * (B / (T * N[G] * N[Q]))) := by simp
        _ ≤ (L * J) * (Cint * (B / (T * N[G] * N[Q]))) :=
          mul_le_mul_of_nonneg_right hShell (mul_nonneg hCint.le hE₀)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring
    rw [hEq]
    calc
      _ ≤ ∑ Q ∈ parts, (Cint * L * J * B / (T * N[G])) * (1 / N[Q]) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hSum)
      _ = (Cint * L * J * B / (T * N[G])) * (∑ Q ∈ parts, 1 / N[Q]) := Finset.mul_sum _ _ _ |>.symm
      _ ≤ (Cint * L * J * B / (T * N[G])) * (A * H) :=
        mul_le_mul_of_nonneg_left (ideal_reciprocal_mass hZ parts hParts) (by unfold J T; positivity)
      _ = _ := by unfold P; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hRows (G : Id) (hG : G ∈ groups) :
      ‖∑ E ∈ idealDivisors G, chunk G E‖ ≤ P * (((idealDivisors G).card : ℝ) / N[G]) := by
    calc
      _ ≤ ∑ _E ∈ idealDivisors G, P / N[G] :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (hOne G hG))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hPower : J * H * H ≤ T := by
    unfold J H T
    rw [← Real.rpow_add hz, ← Real.rpow_add hz]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
  calc
    _ ≤ ∑ G ∈ groups, P * (((idealDivisors G).card : ℝ) / N[G]) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hRows)
    _ = P * (∑ G ∈ groups, ((idealDivisors G).card : ℝ) / N[G]) := Finset.mul_sum _ _ _ |>.symm
    _ ≤ P * (Cdiv * A * H) := mul_le_mul_of_nonneg_left (hDiv Z hZ groups hGroups) hP
    _ = (Cint * L * Cdiv * A ^ 2 * B / T) * (J * H * H) := by unfold P; ring
    _ ≤ (Cint * L * Cdiv * A ^ 2 * B / T) * T :=
      mul_le_mul_of_nonneg_left hPower (by unfold T; positivity)
    _ = Cint * L * Cdiv * A ^ 2 * B := div_mul_cancel₀ _ (by unfold T; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

#print axioms sum_harmonic_integrated_prefix_chunks

end GoldbachLongBoundHarmonic
