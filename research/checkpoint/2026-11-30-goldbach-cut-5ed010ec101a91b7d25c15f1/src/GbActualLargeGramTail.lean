import GbActualLargeGramDetector
import GbFarGramDivisorFibre

namespace GoldbachActualLargeGramDetector

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open GoldbachSexticDirectDetector GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open GoldbachFarGramDivisorFibre
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- The entire actual large-common-ideal part obeys the retuned energy
budget. No condition on a Poisson kernel or on a residual frequency is used. -/
theorem actual_large_gcd_tail_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ),
      (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b X M Cw Z k ell r : ℝ),
      0 < X → 1 ≤ Z → 0 ≤ k → 0 ≤ r → k + 2 * r ≤ 99901 / 100000 →
      17 / 20000 ≤ ell → ell + r ≤ 1 + 1 / 100000 → b * X = Z ^ ell →
      0 ≤ M → 0 ≤ Cw → (∀ t, ‖W t‖ ≤ M) →
      ∀ (w : O → ℝ), (∀ z ∈ disk (Z ^ k), 0 ≤ w z ∧ w z ≤ Cw) →
        let cols := outsideColumns S D b X
        let coef := outsideCoefficient S Ψ m f W X
        let groups := (gcdIndices cols).filter (fun G => Z ^ (17 / 20000 : ℝ) ≤ N[G])
        (∑ G ∈ groups, ‖∑ p ∈ residualPairs cols G,
          pairContribution (disk (Z ^ k)) w coef (G * p.1, G * p.2)‖) / X ≤
          C * Cw * b * M ^ 2 * Z ^ (1 - r + 663 / 4000) := by
  obtain ⟨C, hC, hOp⟩ := actual_gcd_tail_detector_exists (1 / 1000000) (by norm_num)
  obtain ⟨B, hB, hTail⟩ := large_common_divisor_product_tail
  refine ⟨128 * C * B + 16384, by positivity, ?_⟩
  intro S D hbad Ψ hΨ m f W b X M Cw Z k ell r hX hZ hk hr hrow hell hcol hY hM hCw hWM w hw
  let cols := outsideColumns S D b X
  let groups := (gcdIndices cols).filter (fun G => Z ^ (17 / 20000 : ℝ) ≤ N[G])
  let P := actualDivisorPairs cols groups
  let K := Z ^ k
  let E := Z ^ (1 - r + 663 / 4000)
  have hBX : 1 ≤ b * X := hY ▸ Real.one_le_rpow hZ (by linarith)
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hBX) hX.le
  have hK : 1 ≤ K := Real.one_le_rpow hZ hk
  have hcols (I : Id) (hI : I ∈ cols) : Supported I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  have hcap (I : Id) (hI : I ∈ cols) : N[I] ≤ b * X := by
    simpa only [outsideColumnCap, max_eq_right hBX] using (Finset.mem_filter.mp hI).2
  have hsub : groups ⊆ gcdIndices cols := Finset.filter_subset _ _
  have hP (p : Id × Id) (hp : p ∈ P) :
      p.1 * p.2 ≠ 0 ∧ Z ^ (17 / 20000 : ℝ) ≤ N[p.1*p.2] ∧ N[p.1*p.2] ≤ Z ^ ell := by
    obtain ⟨hp0, hpLeft, hpRight⟩ := product_norm_cap_of_actualDivisorPair hsub hcols _ hcap hp
    have hg := (Finset.mem_filter.mp (mem_actualDivisorPairs.mp hp).1).2
    exact ⟨hp0, hg.trans hpLeft, hY ▸ hpRight⟩
  have hSum : (∑ p ∈ P, N[p.1*p.2]⁻¹ * directDetectorEnvelope (1 / 1000000) K
      (b * X / N[p.1*p.2])) ≤ B * E := by
    rw [hY]
    simpa only [Real.rpow_neg_one] using hTail P Z k ell r hZ hr hrow hell hcol hP
  have hKE : K ≤ E := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  apply (normalized_actual_gcd_tail_detector hC.le hOp S D hbad Ψ hΨ m f W b X K M Cw
    hX hBX hK hCw hM hWM w hw groups hsub).trans
  calc
    _ ≤ Cw * b * M ^ 2 * (128 * C * (B * E)) + 16384 * Cw * b * E * M ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSum (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKE (by positivity)) (sq_nonneg _))
    _ = _ := by dsimp only [E]; ring

end

end GoldbachActualLargeGramDetector

#print axioms GoldbachActualLargeGramDetector.actual_large_gcd_tail_budget
