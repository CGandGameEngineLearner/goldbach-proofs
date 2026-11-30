import GbFrozenSmallCommonPrefixReceiver
import GbIntegratedFourierBudget
import SexticSixthResidualTail

namespace GoldbachCommonPoissonAggregation

open OAI OAI.ActualEisensteinCubic
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open OAI.CanonicalQuadraticSieve (columnDyadicLength columnDyadicLength_cover columnDyadicLength_small_power)
open GoldbachSexticCompletedRowSplit (inverseNormMass inverseNormMass_nonneg inverseNorm_sum_le)
open GoldbachIntegratedFourierBudget MeasureTheory
open scoped BigOperators Classical

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def shellCountConstant : ℝ := 2 + 1 / ((1 / 10000 : ℝ) * Real.log 2)

theorem shell_count {Z H : ℝ} (hZ : 1 ≤ Z) (hH : 0 ≤ H) (hHZ : H ≤ Z ^ 2)
    (s : Finset ℕ) (hs : s ⊆ Finset.range (Nat.log 2 ⌊H⌋₊ + 1)) :
    (s.card : ℝ) ≤ shellCountConstant * Z ^ (1 / 5000 : ℝ) := by
  let L := columnDyadicLength (Z ^ 2)
  have hFloor : ⌊H⌋₊ ≤ 2 ^ L := by
    exact_mod_cast ((Nat.floor_le hH).trans (hHZ.trans (columnDyadicLength_cover (Z ^ 2))))
  have hLog : Nat.log 2 ⌊H⌋₊ ≤ L := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hFloor
  have hCard : (s.card : ℝ) ≤ L + 1 := by
    exact_mod_cast ((Finset.card_le_card hs).trans
      (by simpa only [Finset.card_range] using Nat.add_le_add_right hLog 1))
  apply hCard.trans
  have h := columnDyadicLength_small_power (1 / 10000) (by norm_num) (Z ^ 2)
    (one_le_pow₀ hZ)
  have hPower : (Z ^ 2) ^ (1 / 10000 : ℝ) = Z ^ (1 / 5000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hZ)]
    congr 1
    norm_num
  rw [hPower] at h
  exact h

private theorem divisor_norm_le {G E : Id} (hG : G ≠ 0) (hE : E ∈ idealDivisors G) :
    N[E] ≤ N[G] := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => hG (Ideal.absNorm_eq_zero_iff.mp h)))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp ((mem_idealDivisors hG).mp hE)))

private theorem reciprocal_mass {Z : ℝ} (hZ : 1 ≤ Z) (Q : Finset Id)
    (hQ : ∀ I ∈ Q, I ≠ 0 ∧ N[I] ≤ Z ^ 2) :
    (∑ I ∈ Q, 1 / N[I]) ≤ inverseNormMass (10001 / 10000) * Z ^ (1 / 5000 : ℝ) := by
  let ξ : ℝ := 10001 / 10000
  let L := Z ^ (1 / 5000 : ℝ)
  have hModel (I : Id) (hI : I ∈ Q) : 1 / N[I] ≤ N[I] ^ (-ξ) * L := by
    have hn := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one I (hQ I hI).1)
    have hPow : N[I] ^ (ξ - 1) ≤ L := by
      apply (Real.rpow_le_rpow hn.le (hQ I hI).2 (by norm_num [ξ])).trans_eq
      unfold L
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hZ)]
      congr 1
      norm_num [ξ]
    calc
      _ = N[I] ^ (-ξ) * N[I] ^ (ξ - 1) := by
        rw [← Real.rpow_add hn, show -ξ + (ξ - 1) = -1 by ring, Real.rpow_neg_one, one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  calc
    _ ≤ ∑ I ∈ Q, N[I] ^ (-ξ) * L := Finset.sum_le_sum hModel
    _ = (∑ I ∈ Q, N[I] ^ (-ξ)) * L := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (inverseNorm_sum_le ξ (by norm_num [ξ]) Q (fun I hI => (hQ I hI).1)) (by positivity)

set_option maxHeartbeats 1300000 in
/-- The exact small common factors and their divisors cost two small ideal
counts. The secondary factor is summed with its reciprocal norm weight,
and the frequency dyadic decomposition costs a uniform small power. -/
theorem outer_divisor_shell_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z B : ℝ), 1 ≤ Z → 0 ≤ B →
      ∀ (groups : Finset Id) (parts : Id → Id → Finset Id) (shells : Id → Id → Id → Finset ℕ)
        (value : Id → Id → Id → ℕ → ℂ),
        (∀ G ∈ groups, G ≠ 0 ∧ N[G] ≤ Z ^ (17 / 20000 : ℝ)) →
        (∀ G ∈ groups, ∀ E ∈ idealDivisors G, ∀ Q ∈ parts G E, Q ≠ 0 ∧ N[Q] ≤ Z ^ 2) →
        (∀ G ∈ groups, ∀ E ∈ idealDivisors G, ∀ Q ∈ parts G E,
          ((shells G E Q).card : ℝ) ≤ shellCountConstant * Z ^ (1 / 5000 : ℝ)) →
        (∀ G ∈ groups, ∀ E ∈ idealDivisors G, ∀ Q ∈ parts G E, ∀ j ∈ shells G E Q,
          ‖value G E Q j‖ ≤ B / (Z ^ (1 / 400 : ℝ) * N[Q])) →
        ‖∑ G ∈ groups, ∑ E ∈ idealDivisors G, ∑ Q ∈ parts G E, ∑ j ∈ shells G E Q, value G E Q j‖ ≤ C * B := by
  let A := inverseNormMass (10001 / 10000)
  let C₀ := shellCountConstant
  have hA : 0 ≤ A := inverseNormMass_nonneg _
  have hC₀ : 0 ≤ C₀ := by
    unfold C₀ shellCountConstant
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨128 ^ (2 : ℕ) * C₀ * A + 1, by positivity, ?_⟩
  intro Z B hZ hB groups parts shells value hG hQ hJ hValue
  let G₀ := Z ^ (17 / 20000 : ℝ)
  let J₀ := Z ^ (1 / 5000 : ℝ)
  let T₀ := Z ^ (1 / 400 : ℝ)
  let M := C₀ * J₀ * (B / T₀) * (A * J₀)
  have hz := zero_lt_one.trans_le hZ
  have hM : 0 ≤ M := by unfold M J₀ T₀; positivity
  have hT : 1 ≤ G₀ := Real.one_le_rpow hZ (by norm_num)
  have hCount := DescentFiberCost.finite_ideal_count_real groups G₀ hT
    (fun G hG' => (hG G hG').1) (fun G hG' => (hG G hG').2)
  have hCountDivisor (G : Id) (hG' : G ∈ groups) : ((idealDivisors G).card : ℝ) ≤ 128 * G₀ := by
    have hG₁ := (hG G hG').1
    exact DescentFiberCost.finite_ideal_count_real _ _ hT (fun E hE => by
      obtain ⟨T, h⟩ := (mem_idealDivisors hG₁).mp hE
      intro h0
      apply hG₁
      simpa [h0] using h)
      (fun E hE => (divisor_norm_le hG₁ hE).trans (hG G hG').2)
  have hPart (G : Id) (hG' : G ∈ groups) (E : Id) (hE : E ∈ idealDivisors G) :
      ‖∑ Q ∈ parts G E, ∑ j ∈ shells G E Q, value G E Q j‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ Q ∈ parts G E, (C₀ * J₀ * (B / T₀)) * (1 / N[Q]) := by
        apply Finset.sum_le_sum
        intro Q hQ'
        have hCard := hJ G hG' E hE Q hQ'
        calc
          _ ≤ ∑ _j ∈ shells G E Q, B / (T₀ * N[Q]) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (hValue G hG' E hE Q hQ'))
          _ = ((shells G E Q).card : ℝ) * (B / (T₀ * N[Q])) := by simp
          _ ≤ (C₀ * J₀) * (B / (T₀ * N[Q])) := mul_le_mul_of_nonneg_right hCard (by positivity)
          _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring
      _ = (C₀ * J₀ * (B / T₀)) * (∑ Q ∈ parts G E, 1 / N[Q]) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_mass hZ _ (hQ G hG' E hE)) (by positivity)
  have hTerms (G : Id) (hG' : G ∈ groups) :
      ‖∑ E ∈ idealDivisors G, ∑ Q ∈ parts G E, ∑ j ∈ shells G E Q, value G E Q j‖ ≤
        (128 * G₀) * M := by
    calc
      _ ≤ ∑ _E ∈ idealDivisors G, M :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (hPart G hG'))
      _ = ((idealDivisors G).card : ℝ) * M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCountDivisor G hG') hM
  have hPowers : G₀ * G₀ * J₀ * J₀ ≤ T₀ := by
    unfold G₀ J₀ T₀
    rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_add hz]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
  calc
    _ ≤ ∑ _G ∈ groups, (128 * G₀) * M :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hTerms)
    _ = (groups.card : ℝ) * ((128 * G₀) * M) := by simp
    _ ≤ (128 * G₀) * ((128 * G₀) * M) := mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = (128 ^ (2 : ℕ) * C₀ * A * (B / T₀)) * (G₀ * G₀ * J₀ * J₀) := by unfold M; ring
    _ ≤ (128 ^ (2 : ℕ) * C₀ * A * (B / T₀)) * T₀ := mul_le_mul_of_nonneg_left hPowers (by positivity)
    _ = 128 ^ (2 : ℕ) * C₀ * A * B := by
      have hT₀ : T₀ ≠ 0 := by unfold T₀; positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB

#print axioms shell_count
#print axioms outer_divisor_shell_sum

/-- Integrate the separated column products and then sum the original finite
common-factor, divisor and frequency shells with the same total budget. -/
theorem outer_divisor_shell_integrals :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z B : ℝ), 1 ≤ Z → 0 ≤ B → ∀ degree : ℕ,
      ∀ (groups : Finset Id) (parts : Id → Id → Finset Id) (shells : Id → Id → Id → Finset ℕ)
        (value : Id → Id → Id → ℕ → ℝ → ℂ),
        (∀ G ∈ groups, G ≠ 0 ∧ N[G] ≤ Z ^ (17 / 20000 : ℝ)) →
        (∀ G ∈ groups, ∀ E ∈ idealDivisors G, ∀ Q ∈ parts G E, Q ≠ 0 ∧ N[Q] ≤ Z ^ 2) →
        (∀ G ∈ groups, ∀ E ∈ idealDivisors G, ∀ Q ∈ parts G E,
          ((shells G E Q).card : ℝ) ≤ shellCountConstant * Z ^ (1 / 5000 : ℝ)) →
        (∀ G ∈ groups, ∀ E ∈ idealDivisors G, ∀ Q ∈ parts G E, ∀ j ∈ shells G E Q,
          AEStronglyMeasurable (value G E Q j) volume ∧ ∀ θ,
          ‖value G E Q j θ‖ ≤ (B / (Z ^ (1 / 400 : ℝ) * N[Q])) *
            ((1 + ‖θ‖) ^ degree * heightDensity degree θ)) →
        ‖∑ G ∈ groups, ∑ E ∈ idealDivisors G, ∑ Q ∈ parts G E, ∑ j ∈ shells G E Q,
            ∫ θ : ℝ, value G E Q j θ‖ ≤ C * B := by
  obtain ⟨C₁, hC₁, hSum⟩ := outer_divisor_shell_sum
  obtain ⟨C₂, hC₂, hIntegral⟩ := norm_integral_of_height_budget
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro Z B hZ hB degree groups parts shells value hG hQ hJ hValue
  have h := hSum Z (C₂ * B) hZ (by positivity) groups parts shells
    (fun G E Q j => ∫ θ : ℝ, value G E Q j θ) hG hQ hJ (by
      intro G hG' E hE Q hQ' j hj
      obtain ⟨hm, hb⟩ := hValue G hG' E hE Q hQ' j hj
      exact (hIntegral (value G E Q j) degree _ (by positivity) hm hb).2.trans_eq (by ring))
  exact h.trans_eq (by ring)

#print axioms outer_divisor_shell_integrals

end GoldbachCommonPoissonAggregation
