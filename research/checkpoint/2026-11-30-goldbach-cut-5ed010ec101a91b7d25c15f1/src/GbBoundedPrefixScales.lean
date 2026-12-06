import GbFiniteDualScaleFacts

namespace GoldbachBoundedPrefixScales

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.ConcreteTraceCRT
open OAI.CanonicalQuadraticSieve (Supported Admissible fixedBadPrimes supported_mul_iff)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open OAI.EisensteinSchwartzPoisson hiding O
open OAI.DisjointSexticGauss (dualRadialArgument radicalNorm)
open GoldbachSexticGcdEnergy GoldbachSexticDirectDetector GoldbachSexticDivisorAssembly
open GoldbachActualSmallCommonFrequencyTail GoldbachFiniteDualScaleFacts
open scoped Classical BigOperators SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem sum_norm_le_card_mul {α : Type*} (s : Finset α) (f : α → ℂ)
    (M : ℝ) (hM : ∀ x ∈ s, ‖f x‖ ≤ M) : ‖∑ x ∈ s, f x‖ ≤ (s.card : ℝ) * M := by
  calc
    _ ≤ ∑ _x ∈ s, M := (norm_sum_le _ _).trans (Finset.sum_le_sum hM)
    _ = _ := by simp

set_option maxHeartbeats 1600000 in
/-- On a bounded range of reference scales the actual finite prefix is
uniformly bounded directly. This absorbs fixed constants in the large-scale
Fourier and ray estimates. -/
theorem normalized_prefix_bounded_scales (Φ : 𝓢(ℝ, ℂ)) (Z₀ : ℝ) (hZ₀ : 1 ≤ Z₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (_hbad : fixedBadPrimes ⊆ S)
      (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b M Z k y w : ℝ),
      1 < Z → Z ≤ Z₀ → 497 / 500 ≤ k → k ≤ 1 → 249 / 250 ≤ y → y ≤ 1 →
      w ≤ 1 / 100000 → 1 ≤ b * Z ^ y → b ≤ Z ^ w → 0 ≤ M → (∀ t, ‖W t‖ ≤ M) →
      let X := Z ^ y
      let cols := outsideColumns S D b X
      let c := outsideCoefficient S Ψ m f W X
      ‖smallCommonDualPrefix Φ Z k y cols c‖ / X ≤ C * M ^ 2 := by
  obtain ⟨s, B, hB, hRad⟩ := paperRadialFourier_source_decay 0
  let A := B * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ
  have hA : 0 ≤ A := by unfold A; positivity
  let Cg := 128 * Z₀
  let Ch := 128 * Z₀ ^ 2
  let Cd := Cg * (Z₀ * (Ch * A))
  let C := Cg * (Ch ^ 2 * Cd)
  have hZ₀p := zero_lt_one.trans_le hZ₀
  have hC : 0 ≤ C := by unfold C Cd Cg Ch; positivity
  refine ⟨C + 1, by linarith only [hC], ?_⟩
  intro S D hbad Ψ hΨ m f W b M Z k y w hZ hZZ hk hk' hy hy' hw hBX hbZ hM hWM
  let X := Z ^ y
  let cols := outsideColumns S D b X
  let c := outsideCoefficient S Ψ m f W X
  let groups := (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ))
  have hz := zero_lt_one.trans hZ
  have hX : 1 ≤ X := Real.one_le_rpow hZ.le (by linarith only [hy])
  have hBX' : 1 ≤ b * X := hBX
  have hZS : (Z ^ 2 : ℝ) ≤ Z₀ ^ 2 := pow_le_pow_left₀ hz.le hZZ _
  have hCap0 : b * X ≤ Z₀ ^ 2 := by
    calc
      _ ≤ Z ^ w * X := mul_le_mul_of_nonneg_right hbZ (zero_le_one.trans hX)
      _ = Z ^ (w + y) := (Real.rpow_add hz _ _).symm
      _ ≤ Z ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hZ.le; norm_num; linarith only [hw, hy']
      _ ≤ _ := hZS
  have hAd (I : Id) (hI : I ∈ cols) : Admissible I :=
    OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
  have hCols (I : Id) (hI : I ∈ cols) : Supported I := ⟨(hAd I hI).1, (hAd I hI).2.2⟩
  have hCap (I : Id) (hI : I ∈ cols) : N[I] ≤ b * X := by
    simpa only [outsideColumnCap, max_eq_right hBX'] using (Finset.mem_filter.mp hI).2
  have hCoef (I : Id) (hI : I ∈ cols) : ‖c I‖ ≤ M := by
    simp only [c, outsideCoefficient, OAI.CompletedGauss.columnWeight, norm_mul,
      norm_squarefreeGaussCoefficient_of_admissible (hAd I hI), one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rowTwist_norm Ψ hΨ _ _ _ _)).trans (hWM _)
  have hGN (G : Id) (hG : G ∈ groups) : N[G] ≤ Z ^ (17 / 20000 : ℝ) :=
    (Finset.mem_filter.mp hG).2.le
  have hG0 (G : Id) (hG : G ∈ groups) : G ≠ 0 :=
    (gcdIndices_supported cols hCols G (Finset.mem_filter.mp hG).1).1
  have hScale : Z ^ (17 / 20000 : ℝ) ≤ Z := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num : (17 / 20000 : ℝ) ≤ 1)
  have hSmall (G : Id) (hG : G ∈ groups) : N[G] ≤ Z₀ :=
    ((hGN G hG).trans hScale).trans hZZ
  have hGC : (groups.card : ℝ) ≤ Cg :=
    OAI.DescentFiberCost.finite_ideal_count_real groups Z₀ hZ₀ hG0 hSmall
  have hE0 {G : Id} (hG : G ≠ 0) (E : Id) (hE : E ∈ idealDivisors G) : E ≠ 0 := by
    obtain ⟨T, h⟩ := (mem_idealDivisors hG).mp hE
    intro h0
    exact hG (by simpa [h0] using h)
  have hDivCap (G : Id) (hG : G ∈ groups) (E : Id) (hE : E ∈ idealDivisors G) : N[E] ≤ Z₀ := by
    apply le_trans _ (hSmall G hG)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun hh => hG0 G hG (Ideal.absNorm_eq_zero_iff.mp hh)))
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp ((mem_idealDivisors (hG0 G hG)).mp hE)))
  have hBin (G : Id) (hG : G ∈ groups) (E : Id) (hE : E ∈ idealDivisors G) :
      ((dualRowsBelow (factoredDualCap Z k y G E)).card : ℝ) ≤ Ch := by
    have hS := finite_prefix_scales hZ hk hk' hy hy' G E (hG0 G hG) (hGN G hG) hE
    dsimp only at hS
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hLow, hHigh⟩ := hS
    apply OAI.DescentFiberCost.finite_element_count_real (dualRowsBelow _) (Z₀ ^ 2) (one_le_pow₀ hZ₀)
    intro h hh
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    exact ((mem_dualRowsBelow (zero_le_one.trans hLow) h).mp hh).2.le.trans (hHigh.trans hZS)
  have hPart (G : Id) (hG : G ∈ groups) (A₁ A₂ : Id)
      (ha : Supported A₁) (hb : Supported A₂) (hqa : Squarefree A₁) (hqb : Squarefree A₂) :
      ‖dualPairPrefix Φ Z k y G A₁ A₂‖ ≤ Cd := by
    have hCount := OAI.DescentFiberCost.finite_ideal_count_real (idealDivisors G) Z₀ hZ₀
      (hE0 (hG0 G hG)) (hDivCap G hG)
    apply (sum_norm_le_card_mul _ _ (Z₀ * (Ch * A)) ?_).trans
    · exact mul_le_mul_of_nonneg_right hCount (by positivity)
    · intro E hE
      rw [norm_mul]
      apply mul_le_mul ((norm_cutPairWeight_le Z k hZ.le hk' E A₁ A₂ (hE0 (hG0 G hG) E hE)
        ha hb hqa hqb).trans hZZ) _ (norm_nonneg _) hZ₀p.le
      apply (sum_norm_le_card_mul _ _ A ?_).trans
      · exact mul_le_mul_of_nonneg_right (hBin G hG E hE) hA
      · intro h _
        have hArg : 0 ≤ dualRadialArgument (Z ^ k / N[E]) A₁ A₂ h := by
          unfold dualRadialArgument radicalNorm
          positivity
        rw [actualDualTerm, norm_mul, norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (mul_le_one₀ (idealRowHom_norm _ _) (norm_nonneg _) (idealRowHom_norm _ _))).trans
          (by simpa only [pow_zero, div_one] using hRad Φ _ hArg)
  have hEach (G : Id) (hG : G ∈ groups) (p : Id × Id) (hp : p ∈ residualPairs cols G) :
      ‖(c (G * p.1) * star (c (G * p.2))) * dualPairPrefix Φ Z k y G p.1 p.2‖ ≤ M ^ 2 * Cd := by
    obtain ⟨hA₁, hA₂, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
    have h₁ := (mem_residualCols cols G p.1 (hG0 G hG)).mp hA₁
    have h₂ := (mem_residualCols cols G p.2 (hG0 G hG)).mp hA₂
    have hs₁ := ((supported_mul_iff _ _).mp (hCols _ h₁)).2
    have hs₂ := ((supported_mul_iff _ _).mp (hCols _ h₂)).2
    rw [norm_mul, norm_mul, norm_star, pow_two]
    exact mul_le_mul (mul_le_mul (hCoef _ h₁) (hCoef _ h₂) (norm_nonneg _) hM)
      (hPart G hG _ _ hs₁ hs₂ (hAd _ h₁).2.1.of_mul_right (hAd _ h₂).2.1.of_mul_right)
      (norm_nonneg _) (by positivity)
  have hBoundG (G : Id) (hG : G ∈ groups) :
      ‖∑ p ∈ residualPairs cols G, (c (G * p.1) * star (c (G * p.2))) * dualPairPrefix Φ Z k y G p.1 p.2‖ ≤
        Ch ^ 2 * (M ^ 2 * Cd) := by
    let T := residualCols cols G
    have hTC : (T.card : ℝ) ≤ Ch := by
      apply OAI.DescentFiberCost.finite_ideal_count_real T (Z₀ ^ 2) (one_le_pow₀ hZ₀)
      · intro A₁ hA₁
        exact ((supported_mul_iff _ _).mp (hCols _ ((mem_residualCols cols G A₁ (hG0 G hG)).mp hA₁))).2.1
      · intro A₁ hA₁
        exact ((residualCols_norm_le cols (b * X) G A₁ (hG0 G hG) hA₁ hCap).trans
          (div_le_self (zero_le_one.trans hBX) (OAI.CompletedGauss.norm_at_least_one _ (hG0 G hG)))).trans hCap0
    have hPC : ((residualPairs cols G).card : ℝ) ≤ Ch ^ 2 := by
      have hSub : residualPairs cols G ⊆ T ×ˢ T := fun p hp => by
        obtain ⟨hA₁,hA₂,_⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_product.mpr ⟨hA₁,hA₂⟩
      apply (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans
      rw [Finset.card_product, Nat.cast_mul, ← pow_two]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hTC 2
    exact (sum_norm_le_card_mul _ _ _ (hEach G hG)).trans (mul_le_mul_of_nonneg_right hPC (by unfold Cd Cg Ch; positivity))
  have hAll : ‖smallCommonDualPrefix Φ Z k y cols c‖ ≤ C * M ^ 2 := by
    unfold smallCommonDualPrefix
    refine (sum_norm_le_card_mul _ _ _ hBoundG).trans ?_
    refine (mul_le_mul_of_nonneg_right hGC (by unfold Cd Cg Ch; positivity)).trans_eq ?_
    unfold C
    ring
  exact (div_le_self (norm_nonneg _) hX).trans (hAll.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))

#print axioms normalized_prefix_bounded_scales

end GoldbachBoundedPrefixScales
