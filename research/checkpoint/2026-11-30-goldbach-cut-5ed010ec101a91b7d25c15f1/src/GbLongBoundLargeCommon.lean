import GbActualLargeGramDetector
import SexticSixthResidualTail

namespace GoldbachLongBoundLargeCommon

open OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open GoldbachSexticDirectDetector GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly
open GoldbachSexticCompletedRowSplit (inverseNormMass inverseNormMass_nonneg inverseNorm_sum_le)
open GoldbachActualLargeGramDetector
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem sum_product_inverse_norm (P : Finset (Id × Id))
    (hP : ∀ p ∈ P, p.1 * p.2 ≠ 0) {ξ : ℝ} (hξ : 1 < ξ) :
    (∑ p ∈ P, N[p.1 * p.2] ^ (-ξ)) ≤ inverseNormMass ξ ^ 2 := by
  let A := P.image Prod.fst
  let B := P.image Prod.snd
  have hA (I : Id) (hI : I ∈ A) : I ≠ 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact left_ne_zero_of_mul (hP p hp)
  have hB (I : Id) (hI : I ∈ B) : I ≠ 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact right_ne_zero_of_mul (hP p hp)
  have hSub : P ⊆ A ×ˢ B := fun p hp => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ p ∈ A ×ˢ B, N[p.1 * p.2] ^ (-ξ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ = (∑ I ∈ A, N[I] ^ (-ξ)) * (∑ I ∈ B, N[I] ^ (-ξ)) := by
      rw [Finset.sum_product]
      simp only [map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul (inverseNorm_sum_le _ hξ A hA) (inverseNorm_sum_le _ hξ B hB)
        (Finset.sum_nonneg fun _ _ => by positivity) (inverseNormMass_nonneg _)

set_option maxHeartbeats 1600000 in
/-- The two ideal factors have separately summable negative powers. The
    larger common-ideal threshold reduces the mixed detector terms. -/
theorem large_common_product_detector (P : Finset (Id × Id)) {Z k ell r : ℝ}
    (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hrow : k + 2 * r ≤ 991 / 1000)
    (hcol : ell + r ≤ 1 + 1 / 100000)
    (hP : ∀ p ∈ P, p.1 * p.2 ≠ 0 ∧ Z ^ (3 / 100 : ℝ) ≤ N[p.1 * p.2] ∧
      N[p.1 * p.2] ≤ Z ^ ell) :
    (∑ p ∈ P, N[p.1 * p.2]⁻¹ *
      directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell / N[p.1 * p.2])) ≤
      (3 * inverseNormMass (1001 / 1000) ^ 2) * Z ^ (1 - r + 3 / 20) := by
  let ε : ℝ := 1 / 1000000
  let ξ : ℝ := 1001 / 1000
  let l : ℝ := 3 / 100
  let a : ℝ := (k + ell) * ε
  let T : ℝ := 1 - r + 3 / 20
  let K := Z ^ k
  let L := Z ^ ell
  have hz := zero_lt_one.trans_le hZ
  have hK : 0 < K := Real.rpow_pos_of_pos hz _
  have hL : 0 < L := Real.rpow_pos_of_pos hz _
  have e₁ : a + k + ell * (ξ - 1) ≤ T := by
    dsimp only [a, ε, ξ, T]; linarith only [hr, hrow, hcol]
  have e₂ : a + k / 6 + ell + l * (ξ - 2) ≤ T := by
    dsimp only [a, ε, ξ, l, T]; linarith only [hr, hrow, hcol]
  have e₃ : a + 5 * k / 6 + ell / 3 + l * (ξ - 4 / 3) ≤ T := by
    dsimp only [a, ε, ξ, l, T]; linarith only [hr, hrow, hcol]
  have hPoint (p : Id × Id) (hp : p ∈ P) :
      N[p.1 * p.2]⁻¹ * directDetectorEnvelope ε K (L / N[p.1 * p.2]) ≤
        (3 * Z ^ T) * N[p.1 * p.2] ^ (-ξ) := by
    let n := N[p.1 * p.2]
    obtain ⟨hn₀, hnLow, hnHigh⟩ := hP p hp
    have hn1 := OAI.CompletedGauss.norm_at_least_one _ hn₀
    have hn := zero_lt_one.trans_le hn1
    have hε : (K * (L / n)) ^ ε ≤ Z ^ a := by
      apply (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
        (div_le_self hL.le hn1) hK.le) (by norm_num [ε])).trans_eq
      dsimp only [K, L, a]
      rw [← Real.rpow_add hz, ← Real.rpow_mul hz.le]
    have hInv₂ : n ^ (-2 : ℝ) = n⁻¹ * n⁻¹ := by
      rw [← Real.rpow_neg_one n, ← Real.rpow_add hn]; congr 1; ring
    have hInv₃ : n ^ (-(4 / 3) : ℝ) = n⁻¹ / n ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one n, ← Real.rpow_sub hn]; congr 1; ring
    have hForm : n⁻¹ * directDetectorEnvelope ε K (L / n) =
        (K * (L / n)) ^ ε * (K * n ^ (-1 : ℝ) + K ^ (1 / 6 : ℝ) * L * n ^ (-2 : ℝ) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * n ^ (-(4 / 3) : ℝ)) := by
      unfold directDetectorEnvelope
      rw [Real.div_rpow hL.le hn.le, Real.rpow_neg_one, hInv₂, hInv₃]
      ring
    have h1 : n ^ (-1 : ℝ) ≤ n ^ (-ξ) * Z ^ (ell * (ξ - 1)) := by
      rw [show (-1 : ℝ) = -ξ + (ξ - 1) by ring, Real.rpow_add hn, Real.rpow_mul hz.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le hnHigh (by norm_num [ξ])) (by positivity)
    have h2 {s : ℝ} (hs : ξ ≤ s) : n ^ (-s) ≤ n ^ (-ξ) * Z ^ (l * (ξ - s)) := by
      rw [show -s = -ξ + (ξ - s) by ring, Real.rpow_add hn, Real.rpow_mul hz.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hnLow
        (sub_nonpos.mpr hs)) (by positivity)
    change n⁻¹ * directDetectorEnvelope ε K (L / n) ≤ (3 * Z ^ T) * n ^ (-ξ)
    rw [hForm]
    calc
      _ ≤ Z ^ a * (K * n ^ (-1 : ℝ) + K ^ (1 / 6 : ℝ) * L * n ^ (-2 : ℝ) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * n ^ (-(4 / 3) : ℝ)) :=
        mul_le_mul_of_nonneg_right hε (by positivity)
      _ ≤ Z ^ a * (K * (n ^ (-ξ) * Z ^ (ell * (ξ - 1))) +
          K ^ (1 / 6 : ℝ) * L * (n ^ (-ξ) * Z ^ (l * (ξ - 2))) +
          K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * (n ^ (-ξ) * Z ^ (l * (ξ - 4 / 3)))) := by
        gcongr <;> first | exact h1 | exact h2 (s := 2) (by norm_num [ξ]) |
          exact h2 (s := 4 / 3) (by norm_num [ξ])
      _ = (Z ^ (a + k + ell * (ξ - 1)) + Z ^ (a + k / 6 + ell + l * (ξ - 2)) +
          Z ^ (a + 5 * k / 6 + ell / 3 + l * (ξ - 4 / 3))) * n ^ (-ξ) := by
        dsimp only [K, L]
        simp only [← Real.rpow_mul hz.le]
        rw [show 5 * k / 6 = k * (5 / 6) by ring, show k / 6 = k * (1 / 6) by ring,
          show ell / 3 = ell * (1 / 3) by ring]
        simp only [Real.rpow_add hz]
        ring
      _ ≤ (Z ^ T + Z ^ T + Z ^ T) * n ^ (-ξ) := mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add (Real.rpow_le_rpow_of_exponent_le hZ e₁)
          (Real.rpow_le_rpow_of_exponent_le hZ e₂)) (Real.rpow_le_rpow_of_exponent_le hZ e₃))
        (Real.rpow_nonneg hn.le _)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ P, (3 * Z ^ T) * N[p.1 * p.2] ^ (-ξ) := Finset.sum_le_sum hPoint
    _ = (3 * Z ^ T) * (∑ p ∈ P, N[p.1 * p.2] ^ (-ξ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 * Z ^ T) * inverseNormMass ξ ^ 2 := mul_le_mul_of_nonneg_left
      (sum_product_inverse_norm P (fun p hp => (hP p hp).1) (by norm_num [ξ])) (by positivity)
    _ = _ := by unfold ξ T; ring

set_option maxHeartbeats 1600000 in
/-- The actual common-factor tail in the relaxed energy range. -/
theorem actual_large_common_detector :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (Ψ : O →* ℂ),
      (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b X M Cw Z k ell r : ℝ),
      0 < X → 1 ≤ Z → 0 ≤ k → 0 ≤ r → k + 2 * r ≤ 991 / 1000 →
      0 ≤ ell → ell + r ≤ 1 + 1 / 100000 → b * X = Z ^ ell →
      0 ≤ M → 0 ≤ Cw → (∀ t, ‖W t‖ ≤ M) →
      ∀ (w : O → ℝ), (∀ z ∈ disk (Z ^ k), 0 ≤ w z ∧ w z ≤ Cw) →
        let cols := outsideColumns S D b X
        let coef := outsideCoefficient S Ψ m f W X
        let groups := (gcdIndices cols).filter (fun G => Z ^ (3 / 100 : ℝ) ≤ N[G])
        (∑ G ∈ groups, ‖∑ p ∈ residualPairs cols G,
          pairContribution (disk (Z ^ k)) w coef (G * p.1, G * p.2)‖) / X ≤
          C * Cw * b * M ^ 2 * Z ^ (1 - r + 3 / 20) := by
  obtain ⟨C, hC, hOp⟩ := actual_gcd_tail_detector_exists (1 / 1000000) (by norm_num)
  let B := 3 * inverseNormMass (1001 / 1000) ^ 2
  refine ⟨128 * C * B + 16384, by unfold B; positivity, ?_⟩
  intro S D hbad Ψ hΨ m f W b X M Cw Z k ell r hX hZ hk hr hrow hell hcol hY hM hCw hWM w hw
  let cols := outsideColumns S D b X
  let groups := (gcdIndices cols).filter (fun G => Z ^ (3 / 100 : ℝ) ≤ N[G])
  let P := actualDivisorPairs cols groups
  let K := Z ^ k
  let E := Z ^ (1 - r + 3 / 20)
  have hBX : 1 ≤ b * X := hY ▸ Real.one_le_rpow hZ hell
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hBX) hX.le
  have hK : 1 ≤ K := Real.one_le_rpow hZ hk
  have hcols (I : Id) (hI : I ∈ cols) : Supported I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  have hcap (I : Id) (hI : I ∈ cols) : N[I] ≤ b * X := by
    simpa only [outsideColumnCap, max_eq_right hBX] using (Finset.mem_filter.mp hI).2
  have hsub : groups ⊆ gcdIndices cols := Finset.filter_subset _ _
  have hP (p : Id × Id) (hp : p ∈ P) :
      p.1 * p.2 ≠ 0 ∧ Z ^ (3 / 100 : ℝ) ≤ N[p.1 * p.2] ∧ N[p.1 * p.2] ≤ Z ^ ell := by
    obtain ⟨h0, hLeft, hRight⟩ := product_norm_cap_of_actualDivisorPair hsub hcols _ hcap hp
    have hLower := (Finset.mem_filter.mp (mem_actualDivisorPairs.mp hp).1).2
    exact ⟨h0, hLower.trans hLeft, hY ▸ hRight⟩
  have hSum : (∑ p ∈ P, N[p.1 * p.2]⁻¹ * directDetectorEnvelope (1 / 1000000) K
      (b * X / N[p.1 * p.2])) ≤ B * E := by
    rw [hY]
    exact large_common_product_detector P hZ hr hrow hcol hP
  have hKE : K ≤ E := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  apply (normalized_actual_gcd_tail_detector hC.le hOp S D hbad Ψ hΨ m f W b X K M Cw
    hX hBX hK hCw hM hWM w hw groups hsub).trans
  calc
    _ ≤ Cw * b * M ^ 2 * (128 * C * (B * E)) + 16384 * Cw * b * E * M ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSum (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKE (by positivity)) (sq_nonneg _))
    _ = _ := by dsimp only [E]; ring

#print axioms large_common_product_detector
#print axioms actual_large_common_detector

end GoldbachLongBoundLargeCommon
