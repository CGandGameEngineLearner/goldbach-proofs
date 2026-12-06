import GbProjectedLargeDualBand
import GbSecondaryDivisorDirectRows
import GbLargeSecondaryDivisorScale

namespace GoldbachProjectedLargeDualBand

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CompletedHeight
open OAI.EisensteinEPrimaryPhase (Coord odd)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator)
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes supported_primaryGenerator_ne_zero)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.FourierBridge (logPhase_norm)
open GoldbachActualDualGaussRaySaving GoldbachSexticDirectDetector GoldbachFarPoissonScale
open GoldbachActualLargeGramDetector GoldbachDualResidualBandTransfer
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))

private theorem direct_detector_mono_row {ε R K L : ℝ}
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (hRK : R ≤ K) (hL : 0 ≤ L) :
    directDetectorEnvelope ε R L ≤ directDetectorEnvelope ε K L := by
  have hE := Real.rpow_le_rpow (mul_nonneg hR hL) (mul_le_mul_of_nonneg_right hRK hL) hε
  have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR hRK (by norm_num : 0 ≤ (1/6:ℝ))) hL
  have h₂ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR hRK (by norm_num : 0 ≤ (5/6:ℝ)))
    (Real.rpow_nonneg hL (1 / 3 : ℝ))
  have hK : 0 ≤ K := hR.trans hRK
  unfold directDetectorEnvelope
  exact mul_le_mul hE (add_le_add (add_le_add hRK h₁) h₂) (by positivity) (by positivity)

/-- The original projected column is estimated by the arbitrary-coefficient
direct detector, with no norm cost for the mask. -/
theorem projected_column_direct_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hOp : HasDetectorLatticeBound (directDetectorEnvelope ε) C)
    (W : ℝ → ℂ) (θ b Y L R K B M : ℝ) (hY : 0 < Y)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hBY : b * Y ≤ L)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hW : Function.support W ⊆ Set.Iic b)
    (hMW : ∀ s, ‖W s‖ ≤ M) (D : ℕ) (P : ProjectedProfile)
    (hPhase : ∀ v, odd v → ‖P.phase v‖ ≤ B) (hShift : N[J[P.shift]] * R ≤ K)
    (rows : Finset O) (hr : ∀ z ∈ rows, z ≠ 0 ∧ N[J[z]] ≤ R) :
    (∑ z ∈ rows, ‖projectedColumn χ D W θ Y P z‖ ^ 2) ≤
      512 * C * B ^ 2 * M ^ 2 * directDetectorEnvelope ε K L * L := by
  let S := primeSupport P.mask ∪ reflectionExcludedPrimes q
  let cols := (outsideSquarefreeIdeals S D).filter (fun I => N[I] ≤ L)
  let a (I : Id) := (moebius I : ℂ) * star (χ I.absNorm) *
    sourceDualRayWeight P.right P.phase (residue (primaryGenerator I)) *
    normTwistedSource W θ (N[I] / Y)
  have hbad : fixedBadPrimes ⊆ S :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hCols (I : Id) (hI : I ∈ cols) : Supported I ∧ Squarefree I :=
    let h := outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    ⟨⟨h.1,h.2.2⟩,h.2.1⟩
  have hCap (I : Id) (hI : I ∈ cols) : N[I] ≤ L := (Finset.mem_filter.mp hI).2
  have hEq (z : O) : projectedColumn χ D W θ Y P z =
      ∑ I ∈ cols, a I * star (idealRowHom ((P.shift * z) * (1 : O) ^ 6) I) := by
    unfold projectedColumn
    trans ∑ I ∈ cols, (moebius I : ℂ) * star (χ I.absNorm) *
      star (idealRowHom (P.shift * z) I) * sourceDualRayWeight P.right P.phase
      (residue (primaryGenerator I)) * normTwistedSource W θ (N[I] / Y)
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hnot
      have hN : L < N[I] := lt_of_not_ge (fun hr => hnot (Finset.mem_filter.mpr ⟨hI,hr⟩))
      have hZero : normTwistedSource W θ (N[I] / Y) = 0 := by
        by_contra hne
        have hs := ((normTwistedSource_support W θ).trans hW) hne
        exact (not_le_of_gt hN) (((div_le_iff₀ hY).mp hs).trans hBY)
      rw [hZero, mul_zero]
    · apply Finset.sum_congr rfl
      intro I _
      simp only [a, one_pow, mul_one]
      ring
  have hA (I : Id) (hI : I ∈ cols) : ‖a I‖ ≤ 2 * B * M := by
    have hs := (hCols I hI).1
    have hGen := (OAI.CompletedGauss.primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hs)).1
    have hOdd := supported_residue_odd (primaryGenerator I) (hGen.symm ▸ hs)
    have hRay := norm_sourceDualRayWeight P.right P.phase B hPhase _ hOdd
    have hFirst : ‖(moebius I : ℂ) * star (χ I.absNorm)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul (OAI.QuadraticInitialBound.norm_ideal_moebius_le_one I)
        (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hTw : ‖normTwistedSource W θ (N[I] / Y)‖ ≤ M := by
      rw [normTwistedSource, norm_mul, logPhase_norm, one_mul]
      exact hMW _
    dsimp only [a]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hFirst |>.trans hRay)
      hTw (norm_nonneg _) (by positivity)
  have hCount := OAI.DescentFiberCost.finite_ideal_count_real cols L hL
    (fun I hI => (hCols I hI).1.1) hCap
  have hMass : (∑ I ∈ cols, ‖a I‖ ^ 2) ≤ 128 * L * (2 * B * M) ^ 2 := by
    calc
      _ ≤ ∑ _I ∈ cols, (2 * B * M) ^ 2 :=
        Finset.sum_le_sum (fun I hI => pow_le_pow_left₀ (norm_nonneg _) (hA I hI) 2)
      _ = (cols.card : ℝ) * (2 * B * M) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
  have hK0 : 0 ≤ N[J[P.shift]] * R := by positivity
  have hE := direct_detector_mono_row hε hK0 hShift (zero_le_one.trans hL)
  have hE0 := directDetectorEnvelope_nonneg (ε := ε) (hK0.trans hShift) (zero_le_one.trans hL)
  simp_rw [hEq]
  calc
    _ ≤ C * directDetectorEnvelope ε (N[J[P.shift]] * R) L * ∑ I ∈ cols, ‖a I‖ ^ 2 :=
      shifted_coprime_dual_rows_direct_of_detector hC hOp P.shift 1 P.shift_ne_zero R L hR hL
        rows hr cols hCols hCap a
    _ ≤ C * directDetectorEnvelope ε K L * (128 * L * (2 * B * M) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE hC) hMass
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hC hE0)
    _ = _ := by ring

/-- The broad secondary divisor sector of the actual projected columns.
The exponent d already allows the full number of ideals in its shell. -/
theorem projected_broad_secondary_divisor_band :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
      (D : ℕ) (W₁ W₂ : ℝ → ℂ) (θ₁ θ₂ b M B T : ℝ),
      0 ≤ M → 0 ≤ B → 0 ≤ T →
      Function.support W₁ ⊆ Set.Iic b → Function.support W₂ ⊆ Set.Iic b →
      (∀ s, ‖W₁ s‖ ≤ M) → (∀ s, ‖W₂ s‖ ≤ M) →
      ∀ (Z k y g e ν x c t w d η r : ℝ),
      1 ≤ Z → 497 / 500 ≤ k → 0 ≤ r → k + 2 * r ≤ 99901 / 100000 →
      y + g + ν + r ≤ 1 → 0 ≤ g → g ≤ 17 / 20000 → 0 ≤ e → e ≤ g →
      0 ≤ ν → ν ≤ 77 / 100000 → x ≤ 2 * y - k + e + 1 / 500 → 0 ≤ c → c ≤ x →
      t ≤ 2 * ν + 2 * g + 1 / 4000 → w ≤ 1 / 100000 → b ≤ Z ^ w →
      1 / 40 ≤ d → 0 ≤ w + y - d → η ≤ 1 / 250 →
      ∀ (U : Finset O) (F : O → Finset O),
      (∀ u ∈ U, ∃ z ∈ F u, Z ^ c / 2 ≤ N[J[z]] ∧ N[J[z * u ^ 6]] ≤ Z ^ x) →
      (∀ u ∈ U, ∀ z ∈ F u, z ≠ 0 ∧ N[J[z]] ≤ Z ^ c) →
      ∀ P₁ P₂ : O → ProjectedProfile,
      (∀ u ∈ U, N[J[(P₁ u).shift]] ≤ Z ^ t ∧ ∀ v, odd v → ‖(P₁ u).phase v‖ ≤ B) →
      (∀ u ∈ U, N[J[(P₂ u).shift]] ≤ Z ^ t ∧ ∀ v, odd v → ‖(P₂ u).phase v‖ ≤ B) →
      ∀ weight : O → O → ℂ,
      (∀ u ∈ U, ∀ z ∈ F u, ‖weight u z‖ ≤ T * Z ^ (k - e - 2 * y - g + d + η)) →
      ‖∑ u ∈ U, ∑ z ∈ F u, weight u z *
        (projectedColumn χ D W₁ θ₁ (Z ^ (y-d)) (P₁ u) z *
          conj (projectedColumn χ D W₂ θ₂ (Z ^ (y-d)) (P₂ u) z))‖ ≤
        C * T * B ^ 2 * M ^ 2 * Z ^ (1 - r + 663 / 4000) := by
  let ε : ℝ := 1 / 1000000
  obtain ⟨C,hC,hOp⟩ := actual_gcd_tail_detector_exists ε (by norm_num [ε])
  refine ⟨393216 * C, by positivity, ?_⟩
  intro q χ D W₁ W₂ θ₁ θ₂ b M B T hM hB hT hWs₁ hWs₂ hMW₁ hMW₂
    Z k y g e ν x c t w d η r hZ hk hr hrow hcol hg hg' he he' hν hν' hx hc hcx ht hw hb
    hd hl hη U F hU hF P₁ P₂ hP₁ hP₂ weight hWeight
  let Y := Z ^ (y-d)
  let L := Z ^ (w+y-d)
  let R := Z ^ c
  let K := Z ^ (t+c)
  let E := directDetectorEnvelope ε K L
  let E' := 512 * C * B ^ 2 * M ^ 2 * E * L
  let p := k - e - 2*y - g + d + η
  have hz := zero_lt_one.trans_le hZ
  have hY : 0 < Y := by positivity
  have hR : 1 ≤ R := Real.one_le_rpow hZ hc
  have hL : 1 ≤ L := Real.one_le_rpow hZ hl
  have hBY : b * Y ≤ L := by
    calc
      _ ≤ Z ^ w * Y := mul_le_mul_of_nonneg_right hb hY.le
      _ = L := by
        unfold Y L
        rw [← Real.rpow_add hz]
        congr 1
        ring
  have hShift (P : ProjectedProfile) (h : N[J[P.shift]] ≤ Z ^ t) : N[J[P.shift]] * R ≤ K :=
    (mul_le_mul_of_nonneg_right h (zero_le_one.trans hR)).trans_eq (Real.rpow_add hz t c).symm
  have hE := directDetectorEnvelope_nonneg (ε := ε) (show 0 ≤ K by positivity) (zero_le_one.trans hL)
  have hE' : 0 ≤ E' := by
    unfold E'
    positivity
  let A (u z : O) := projectedColumn χ D W₁ θ₁ Y (P₁ u) z
  let B' (u z : O) := projectedColumn χ D W₂ θ₂ Y (P₂ u) z
  have hEnergy₁ (u : O) (hu : u ∈ U) : (∑ z ∈ F u, ‖A u z‖ ^ 2) ≤ E' :=
    projected_column_direct_bound χ (by norm_num [ε]) hC.le hOp W₁ θ₁ b Y L R K B M hY hR hL hBY
      hB hM hWs₁ hMW₁ D (P₁ u) (hP₁ u hu).2 (hShift _ (hP₁ u hu).1) (F u) (hF u hu)
  have hEnergy₂ (u : O) (hu : u ∈ U) : (∑ z ∈ F u, ‖B' u z‖ ^ 2) ≤ E' :=
    projected_column_direct_bound χ (by norm_num [ε]) hC.le hOp W₂ θ₂ b Y L R K B M hY hR hL hBY
      hB hM hWs₂ hMW₂ D (P₂ u) (hP₂ u hu).2 (hShift _ (hP₂ u hu).1) (F u) (hF u hu)
  have hcount := large_residual_column_product U F (Z^x) R (T * Z ^ p) E' hR
    (Real.rpow_le_rpow_of_exponent_le hZ hcx) (by positivity) hE' hU A B' weight hWeight hEnergy₁ hEnergy₂
  have hPower : Z ^ p * (Z^x / R) ^ (1 / 6 : ℝ) = Z ^ (p + (x-c)/6) := by
    dsimp only [R]
    rw [← Real.rpow_sub hz, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    congr 1
    ring
  have hBudget : Z ^ (p + (x-c)/6) * E * L ≤ 3 * Z ^ (1-r+663/4000) := by
    have hEq : p + (x-c)/6 = k - e - 2*y - g + (x-c)/6 + d + η := by unfold p; ring
    rw [hEq]
    exact large_secondary_divisor_direct_budget hZ hk hr hrow hcol hg hg' he he' hν hν'
      hx hcx ht hw hd hη
  calc
    _ ≤ 256 * (T * Z ^ p) * (Z^x / R) ^ (1 / 6 : ℝ) * E' := hcount
    _ = (131072 * C * T * B ^ 2 * M ^ 2) * (Z ^ (p + (x-c)/6) * E * L) := by
      dsimp only [E']
      rw [← hPower]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBudget (by positivity)).trans_eq (by ring)

end

end GoldbachProjectedLargeDualBand

#print axioms GoldbachProjectedLargeDualBand.projected_column_direct_bound
#print axioms GoldbachProjectedLargeDualBand.projected_broad_secondary_divisor_band
