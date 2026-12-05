import GbSexticAnalyticArithmetic

open scoped BigOperators Classical SchwartzMap
open OAI.ActualEisensteinCubic (O)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CompletedGauss (primaryGenerator)
open OAI.CanonicalRowCompletion (idealRowHom idealRowHom_argument_mul idealRowHom_norm)
open OAI.DisjointSexticGauss
open GoldbachSexticPhaseBins
open GoldbachSexticCrossedDualPhase (commonCrossedRowFactor norm_common_crossed_row_factor)
open GoldbachSexticLatticeBands (rowNorm)
open GoldbachSexticRadicalReindex
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open UniqueFactorizationMonoid (moebius)

namespace GoldbachSexticBandKernel

abbrev Id := Ideal O

noncomputable def gaussAmplitude (right : Bool) (A : Id) : ℂ :=
  if SixthPowerFree A then supportedRadicalGauss A *
    (if right then star (idealRowHom (-1) A) else 1) else 0

theorem norm_gaussAmplitude_le_one (right : Bool) (A : Id) : ‖gaussAmplitude right A‖ ≤ 1 := by
  by_cases h : SixthPowerFree A
  · rw [gaussAmplitude, ite_eq_left h]
    by_cases hs : Supported A
    · rw [supportedRadicalGauss, dite_eq_left hs, norm_mul, norm_idealRadicalGauss A hs h, one_mul]
      cases right
      · simp
      · simpa only [ite_true, norm_star] using idealRowHom_norm (-1) A
    · rw [supportedRadicalGauss, dite_eq_right hs, zero_mul, norm_zero]
      norm_num
  · rw [gaussAmplitude, ite_eq_right h, norm_zero]
    norm_num

noncomputable def rowPhase (r P Q : Id) (h : O) : ℂ :=
  commonCrossedRowFactor r (primaryGenerator P) (primaryGenerator Q) h *
    star (idealRowHom h P) * idealRowHom h Q

theorem norm_rowPhase_le_one (r P Q : Id) (h : O) : ‖rowPhase r P Q h‖ ≤ 1 := by
  rw [rowPhase, norm_mul, norm_mul, norm_star]
  calc
    _ ≤ 1 * 1 * 1 := mul_le_mul
      (mul_le_mul (norm_common_crossed_row_factor r _ _ h) (idealRowHom_norm h P) (norm_nonneg _) zero_le_one)
      (idealRowHom_norm h Q) (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem crossed_term_on_bin (W : 𝓢(ℝ, ℂ)) (X : ℝ)
    {A B r P Q U V : Id} {BinLeft BinRight : Finset Id} {b₁ b₂ : ℝ} {k l : BinKey}
    (hA : Supported A) (hB : Supported B) (hAf : SixthPowerFree A) (hBf : SixthPowerFree B)
    (ha : A ∈ binCols b₁ BinLeft k) (hb : B ∈ binCols b₂ BinRight l)
    (hAr : A.radical = r * U) (hBr : B.radical = r * V)
    (a₁ a₂ : ℂ) (h : O) :
    (a₁ * star a₂) * ((X : ℂ) * crossedPairRoot A B /
      ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) *
        (star (idealRowHom (primaryGenerator Q * h) A.radical) *
          idealRowHom (primaryGenerator P * h) B.radical * star (idealRowHom h P) * idealRowHom h Q *
          paperRadialFourier W (dualRadialArgument X A B h)) =
      ((X : ℂ) * (crtClassPhase k l * crossedClassPhase k l)) * rowPhase r P Q h *
        ((star (idealRowHom (primaryGenerator Q * h) U) *
          (gaussAmplitude false A / (Real.sqrt (radicalNorm A) : ℂ) * a₁)) *
          star (star (idealRowHom (primaryGenerator P * h) V) *
            (gaussAmplitude true B / (Real.sqrt (radicalNorm B) : ℂ) * a₂))) *
        paperRadialFourier W (dualRadialArgument X A B h) := by
  have hp := bin_pair_phases hA hB ha hb
  rw [crossedPairRoot, fixedPairRoot, crossedRadicalPhase, hp.1, hp.2,
    hAr, hBr, map_mul, map_mul]
  have hsqrt : star (Real.sqrt (radicalNorm B) : ℂ) = (Real.sqrt (radicalNorm B) : ℂ) :=
    Complex.conj_ofReal _
  simp only [gaussAmplitude, ite_eq_left hAf, ite_eq_left hBf, Bool.false_eq_true, ite_false,
    ite_true, rowPhase, commonCrossedRowFactor, star_mul, star_star, Complex.ofReal_mul,
    mul_one, div_eq_mul_inv, star_inv₀, hsqrt]
  ring

noncomputable def crossedWeight (X : ℝ) (k l : BinKey) (r P Q : Id) (h : O) : ℂ :=
  (X : ℂ) * (crtClassPhase k l * crossedClassPhase k l) *
    ((moebius r : ℂ) * rowPhase r P Q h)

theorem crossedWeight_norm_le {X : ℝ} (hX : 0 ≤ X) {r P Q A B : Id} {h : O}
    {BinLeft BinRight : Finset Id} {b₁ b₂ : ℝ} {k l : BinKey}
    (hA : Supported A) (hB : Supported B)
    (ha : A ∈ binCols b₁ BinLeft k) (hb : B ∈ binCols b₂ BinRight l) :
    ‖crossedWeight X k l r P Q h‖ ≤ X := by
  obtain ⟨hphase₁, hphase₂⟩ := bin_pair_phase_norms hA hB ha hb
  simp only [crossedWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX,
    hphase₁, hphase₂, mul_one]
  calc
    X * (‖(moebius r : ℂ)‖ * ‖rowPhase r P Q h‖) ≤ X * (1 * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (OAI.QuadraticInitialBound.norm_ideal_moebius_le_one r)
          (norm_rowPhase_le_one r P Q h) (norm_nonneg _) zero_le_one) hX
    _ = X := by ring

theorem normalized_argument_of_band {X K S₁ S₂ : ℝ} {A B r U V : Id} (h : O)
    (hA : Supported A) (hB : Supported B) (hK : 0 < K) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hAr : A.radical = r * U) (hBr : B.radical = r * V) :
    dualRadialArgument X A B h =
      (X * K / (S₁ * S₂)) * ((rowNorm h : ℝ) / K /
        (((Ideal.absNorm (r * U) : ℝ) / S₁) * ((Ideal.absNorm (r * V) : ℝ) / S₂))) := by
  calc
    _ = (X * K / (S₁ * S₂)) * ((rowNorm h : ℝ) / K) /
        ((radicalNorm A / S₁) * (radicalNorm B / S₂)) :=
      GoldbachSexticPoissonDyads.normalized_poisson_argument X K S₁ S₂ _ _ _
        hK hS₁ hS₂ (radicalNorm_pos A hA) (radicalNorm_pos B hB)
    _ = _ := by rw [radicalNorm, radicalNorm, hAr, hBr, mul_div_assoc]

noncomputable def bandKernel (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ) (A B : Id) : ℂ :=
  ((X : ℂ) * crossedPairRoot A B /
    ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) * crossedDualBand W X A B j

theorem coprime_band_add_unit_eq_sum (cols : Finset Id) (F : Id → Id → ℂ) :
    (∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2), F p.1 p.2) +
      (if (⊤ : Id) ∈ cols then F ⊤ ⊤ else 0) =
      ∑ A ∈ cols, ∑ B ∈ cols, if IsCoprime A B then F A B else 0 := by
  have hfilter : cols.offDiag.filter (fun p => IsCoprime p.1 p.2) =
      (cols ×ˢ cols).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    tauto
  rw [hfilter, Finset.sum_filter, Finset.sum_product]
  simpa only [and_self] using sum_coprime_offDiag_add_unit cols cols F

theorem coprime_band_eq_mobius_handles (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ)
    (left right : Finset Id) (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (a : Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right,
      if IsCoprime A B then (a A * star (a B)) * bandKernel W X j A B else 0) =
      ∑ r ∈ sharedRadicalDivisors left right, (moebius r : ℂ) *
        ∑ u ∈ handleCols left r, ∑ v ∈ handleCols right r,
          (a (restore u) * star (a (restore v))) * bandKernel W X j (restore u) (restore v) := by
  let F (x y : Id × Id) := bandKernel W X j (x.2 * x.1) (y.2 * y.1)
  have hmul (I : Id) (hI : Supported I) : I.radical * radicalExcess I = I := by
    have hr : (1 : Id) ∣ I.radical := one_dvd _
    have he := restore_radicalHandle 1 I hI hr
    rw [restore, radicalHandle_radical 1 I hr] at he
    exact he
  calc
    _ = ∑ A ∈ left, ∑ B ∈ right,
        if IsCoprime A.radical B.radical then
          (a A * star (a B)) * F (radicalExcess A, A.radical) (radicalExcess B, B.radical) else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      simp only [F, hmul A (hleft A hA), hmul B (hright B hB),
        isCoprime_radicals_iff]
    _ = _ := by
      simpa only [F, restore] using crossed_sum_eq_mobius_handles left right hleft hright a a F

end GoldbachSexticBandKernel

#print axioms GoldbachSexticBandKernel.norm_gaussAmplitude_le_one
#print axioms GoldbachSexticBandKernel.norm_rowPhase_le_one
#print axioms GoldbachSexticBandKernel.crossed_term_on_bin
#print axioms GoldbachSexticBandKernel.crossedWeight_norm_le
#print axioms GoldbachSexticBandKernel.normalized_argument_of_band
#print axioms GoldbachSexticBandKernel.coprime_band_add_unit_eq_sum
#print axioms GoldbachSexticBandKernel.coprime_band_eq_mobius_handles
