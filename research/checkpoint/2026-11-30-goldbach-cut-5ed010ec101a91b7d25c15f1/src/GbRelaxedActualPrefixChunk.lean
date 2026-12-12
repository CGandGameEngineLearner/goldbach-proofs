import GbRelaxedProjectedShellHeight
import GbRelaxedFinitePrefixScales
import GbActualFinitePrefixIdentity

namespace GoldbachRelaxedActualPrefixChunk

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CanonicalCoefficientClass (initialBase initialBase_norm IsBaseRayTwist)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.ConcretePrimeRowBridge (idealGenerator idealGenerator_ne_zero span_idealGenerator)
open OAI.CompletedGauss (primaryGenerator norm_at_least_one)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors primeSupport)
open OAI.SecondPassArithmetic (normHeightTwist normHeightTwist_norm_le)
open GoldbachActualLargeGcdRegroup GoldbachActualMovingDivisorPool GoldbachActualSmallCommonFrequencyTail
open GoldbachActualModerateProjectedKeys GoldbachActualFarGramShift GoldbachActualSixthProjectionMask
open GoldbachRelaxedProjectedShellHeight GoldbachProjectedPrefixOuterBounds GoldbachFiniteSixthDyadicBands
open GoldbachProjectedDualColumnIdentity GoldbachProjectedLargeDualBand GoldbachActualFiniteKeyIntegrand
open GoldbachRelaxedFinitePrefixScales GoldbachCommonPoissonAggregation GoldbachIntegratedFourierBudget
open GoldbachSexticDirectDetector (outsideColumns)
open GoldbachActualFinitePrefixIdentity
open UniqueFactorizationMonoid (moebius)
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate ContDiff SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

set_option maxHeartbeats 3000000 in
theorem relaxed_actual_finite_prefix_chunk_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (Φ : 𝓢(ℝ, ℂ)) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ degree : ℕ,
    ∀ (W : ℝ → ℂ), Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℕ) (θ Z k y r ν w : ℝ), 1 < Z →
      7 / 8 ≤ k → 181 / 200 ≤ y → 0 ≤ r →
      0 ≤ ν → ν ≤ 7 / 100 → w ≤ 1 / 100000 →
      k + 2 * r ≤ 991 / 1000 → y + ν + r ≤ 1 →
      b ≤ Z ^ w → b * Z ^ y ≤ D → L ≤ Z ^ (1 / 4000 : ℝ) →
    ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
    ∀ (m f : O), f ≠ 0 → N[J[f]] ≤ Z ^ ν →
      m * excludedGenerator (reflectionExcludedPrimes q) ≠ 0 →
      N[J[m * excludedGenerator (reflectionExcludedPrimes q)]] ≤ Z ^ (3 / 50 : ℝ) →
    ∀ G E : Id, G ∈ outsideSquarefreeIdeals (reflectionExcludedPrimes q) D →
      N[G] ≤ Z ^ (3 / 100 : ℝ) → E ∈ idealDivisors G →
      W (1 / (Z ^ y / N[G])) = 0 →
    ∃ (parts : Finset Id) (shells : Finset ℕ) (value : Id → ℕ → ℝ → ℂ),
      (∀ Q ∈ parts, Q ≠ 0 ∧ N[Q] ≤ Z ^ 2) ∧
      (shells.card : ℝ) ≤ shellCountConstant * Z ^ (1 / 5000 : ℝ) ∧
      (∀ Q ∈ parts, ∀ j ∈ shells,
        AEStronglyMeasurable (value Q j) volume ∧ ∀ η,
          ‖value Q j η‖ ≤
            ((C * (1 + ‖θ‖) ^ (2 * degree) * Z ^ (1 - r + 2999 / 20000)) /
              (Z ^ (1 / 400 : ℝ) * N[G] * N[Q])) *
              ((1 + ‖η‖) ^ (2 * degree) * heightDensity (2 * degree) η)) ∧
      finitePrefixChunk (q := q) (normHeightTwist Ψ θ) m f W Φ b (Z ^ y) (Z ^ k) D G E
        (dualRowsBelow (factoredDualCap Z k y G E)) =
        ∑ Q ∈ parts, ∑ j ∈ shells, ∫ η : ℝ, value Q j η := by
  obtain ⟨L, hL, degree, hBand⟩ := relaxed_shell_projected_height_bound q χ a b ha hb
  obtain ⟨CΦ, hCΦ, hFourier⟩ := reciprocal_columns_separation_density Φ a b (2 * degree)
  let A : ℝ := 1 + ∑ p : Coord, ∑ s : Coord, ‖prefixRay p s‖
  have hA : 0 < A := by
    have h₀ : 0 ≤ ∑ p : Coord, ∑ s : Coord, ‖prefixRay p s‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [A]
    linarith
  have hRay (p s : Coord) : ‖prefixRay p s‖ ≤ A := by
    have hp : (∑ t : Coord, ‖prefixRay p t‖) ≤ ∑ r : Coord, ∑ t : Coord, ‖prefixRay r t‖ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ p)
    have hs : ‖prefixRay p s‖ ≤ ∑ t : Coord, ‖prefixRay p t‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
    exact (hs.trans hp).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨L, hL, degree, ?_⟩
  intro W hsW hW
  obtain ⟨C, hC, hBandW⟩ := hBand W W hsW hW hsW hW
  refine ⟨C * (A * CΦ), by positivity, ?_⟩
  intro D θ Z k y r ν w hZ hk hy hr hν hν' hw hrow hcol hbZ hD hLZ
    Ψ hΨ m f hf hfc hm hmc G E hG hGc hE hUnit
  let S := reflectionExcludedPrimes q
  let g := Real.logb Z N[G]
  let e := Real.logb Z N[E]
  let Yexp := y - g
  let x := 2 * Yexp - (k - e) + 1 / 500
  let X := Z ^ y
  let K := Z ^ k
  let Y := X / N[G]
  let Hcap := factoredDualCap Z k y G E
  let H := dualRowsBelow Hcap
  let bands := Finset.range (Nat.log 2 ⌊Hcap⌋₊ + 1)
  have hz := zero_lt_one.trans hZ
  have hgData := outsideSquarefree_admissible S D (reflectionExcludedPrimes_bad q) G hG
  have hG' : Supported G := ⟨hgData.1, hgData.2.2⟩
  have hEd := (mem_idealDivisors hG'.1).mp hE
  have hE0 : E ≠ 0 := ne_zero_of_dvd_ne_zero hG'.1 hEd
  have hk' : k ≤ 1 := by linarith only [hrow, hr]
  have hy' : y ≤ 1 := by linarith only [hcol, hν, hr]
  obtain ⟨hg, hg', he, heg, hgEq, heEq, hYe, hYe', hx, hH, hH'⟩ :=
    relaxed_finite_prefix_scales hZ hk hk' hy hy' G E hG'.1 hGc hE
  have hYeq : Y = Z ^ Yexp := by
    dsimp only [Y, X, Yexp]
    rw [Real.rpow_sub hz, hgEq]
  have hXeq : Z ^ (Yexp + g) = X := by
    dsimp only [Yexp, X]
    rw [sub_add_cancel]
  have hYeX : Z ^ Yexp ≤ X := Real.rpow_le_rpow_of_exponent_le hZ.le (sub_le_self y hg)
  have hB₁ : 1 ≤ b * X :=
    one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hZ.le (by linarith only [hy]))
  have hB₂ : 1 ≤ b * Y := by
    rw [hYeq]
    exact one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hZ.le (by linarith only [hYe]))
  have hD₁ : b * Y ≤ D := hYeq ▸ ((mul_le_mul_of_nonneg_left hYeX (zero_le_one.trans hb)).trans hD)
  have hB₂cap : b * Y ≤ Z ^ (2 : ℕ) := by
    rw [hYeq, ← Real.rpow_natCast]
    calc
      _ ≤ Z ^ w * Z ^ Yexp := mul_le_mul_of_nonneg_right hbZ (by positivity)
      _ = Z ^ (w + Yexp) := (Real.rpow_add hz _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num; linarith only [hw, hYe'])
  obtain ⟨v, hv, hv₀, hvN⟩ := exists_divisor_quotient_shift G E hG' hEd
  let l := idealGenerator E
  have hl : l ≠ 0 := idealGenerator_ne_zero E hE0
  have hDiv : N[J[v]] * N[J[l]] = N[G] := by
    simpa only [l, span_idealGenerator] using hvN
  let shift := f ^ 2 * l * v ^ 2
  have hshift : shift ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf) hl) (pow_ne_zero _ hv₀)
  let mask := m * excludedGenerator S
  obtain ⟨phase, hPhase, hPhaseEq⟩ := base_ray_factor q χ Ψ hΨ
  let P (side : Bool) (u : O) : ProjectedProfile :=
    if h : u ≠ 0 then actualKeyProfile G hG'.1 mask hm shift hshift u h side phase
    else actualKeyProfile G hG'.1 mask hm shift hshift 1 (by norm_num) side phase
  have hP (side : Bool) (u : O) (hu : u ≠ 0) :
      (P side u).shift = shift ∧ (P side u).mask = actualProjectionMask G mask u ∧
        (P side u).right = side ∧ (P side u).phase = phase := by
    simp only [P, dite_eq_left hu]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hPsi (z : O) : ‖normHeightTwist Ψ θ z‖ ≤ 1 :=
    (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hHN (h : O) (hh : h ∈ H) : h ≠ 0 ∧ N[J[h]] ≤ Hcap := by
    obtain ⟨h₀, hlt⟩ := (mem_dualRowsBelow (zero_le_one.trans hH) h).mp hh
    exact ⟨h₀, hlt.le⟩
  obtain ⟨U, F, hU, hF, hReindex⟩ := finite_sixth_dyadic_reindex H Hcap hH hHN
  let R (h : O) := (K / N[E]) * N[J[h]] / Y ^ 2
  have hR (h : O) (hh : h ∈ H) : 0 < R h := by
    have hN := norm_at_least_one J[h] (Ideal.span_singleton_eq_bot.not.mpr (hHN h hh).1)
    have hEpos := zero_lt_one.trans_le (norm_at_least_one E hE0)
    have hYpos : 0 < Y := by rw [hYeq]; positivity
    unfold R
    exact div_pos (mul_pos (div_pos (by dsimp [K]; positivity) hEpos) (zero_lt_one.trans_le hN))
      (pow_pos hYpos _)
  let ψ (h : O) : 𝓢(ℝ, ℂ) := if hh : h ∈ H then Classical.choose (hFourier (R h) (hR h hh)) else 0
  have hFourier' (h : O) (hh : h ∈ H) := Classical.choose_spec (hFourier (R h) (hR h hh))
  let T₀ := divisorPool (outsideColumns (primeSupport G ∪ S) D b Y)
  let T (u : O) := divisorPool (outsideColumns (primeSupport (P false u).mask ∪ S) D b Y)
  let pf := K / (N[E] * X * Y)
  let scalar (Q : Id) (u d : O) (p s : Coord) :=
    prefixScalar (q := q) (normHeightTwist Ψ θ) m f G E Q p s (fun h η => ψ h η) (d * u ^ 6)
  let value (Q : Id) (j : ℕ) (η : ℝ) := ∑ p : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
    if Q ∈ T u then physicalKeyTerm χ D W W θ Y (P false u) (P true u) d p s Q pf (scalar Q u d p s) η else 0
  have hQS (Q : Id) (hQ : Q ∈ T₀) := actual_divisor_pool_support_cap q D b Y hB₂ G hQ
  refine ⟨T₀, bands, value, fun Q hQ => ⟨(hQS Q hQ).1.1, (hQS Q hQ).2.trans hB₂cap⟩,
    shell_count hZ.le (zero_le_one.trans hH) hH' bands (by exact Finset.Subset.rfl), ?_, ?_⟩
  · intro Q hQT j hj
    have hQ := (hQS Q hQT).1
    have hQn := norm_at_least_one Q hQ.1
    refine ⟨?_, ?_⟩
    · apply Integrable.aestronglyMeasurable
      apply integrable_finsetSum
      intro p _
      apply integrable_finsetSum
      intro s _
      apply integrable_finsetSum
      intro u _
      apply integrable_finsetSum
      intro d _
      by_cases hp : Q ∈ T u
      · let cf := commonSourceFactor S (normHeightTwist Ψ θ) m f G
        let a := (moebius E : ℂ) * (cf * star cf) * prefixRay p s * (moebius Q : ℂ)
        refine (physical_key_term_integrable χ D W W θ Y (P false u) (P true u) d p s Q pf a
            (ψ (d * u ^ 6)) (ψ (d * u ^ 6)).integrable).congr ?_
        filter_upwards with η
        rw [ite_eq_left hp]
        rfl
      · simp only [ite_eq_right hp]
        exact integrable_zero _ _ _
    · intro η
      let jQ := Real.logb Z N[Q]
      let c := Real.logb Z (dyadicResidualCap Hcap j)
      have hQR : 0 ≤ jQ := Real.logb_nonneg hZ hQn
      have hQeq : N[Q] = Z ^ jQ :=
        (Real.rpow_logb hz hZ.ne' (zero_lt_one.trans_le hQn)).symm
      have hC₀ := one_le_dyadic_residual_cap Hcap hH j
      have hc : 0 ≤ c := Real.logb_nonneg hZ hC₀
      have hcEq : Z ^ c = dyadicResidualCap Hcap j :=
        Real.rpow_logb hz hZ.ne' (zero_lt_one.trans_le hC₀)
      have hcx : c ≤ x := (Real.rpow_le_rpow_left_iff hZ).mp
        (hcEq.symm ▸ dyadic_residual_cap_le Hcap j)
      let padded (p s : Coord) (u d : O) (t : ℝ) : ℂ :=
        if Q ∈ T u then scalar Q u d p s t else 0
      have hScalar (p s : Coord) (u : O) (hu : u ∈ U j) (d : O) (hd : d ∈ F j u) :
          ‖padded p s u d η‖ ≤ (A * CΦ) * heightDensity (2 * degree) η := by
        have hh := (hF j u hu d hd).2.2.1
        have hψ : ‖ψ (d * u ^ 6) η‖ ≤ CΦ * heightDensity (2 * degree) η := by
          simpa only [ψ, dite_eq_left hh] using (hFourier' (d * u ^ 6) hh).2 η
        by_cases hQT' : Q ∈ T u
        · simp only [padded, ite_eq_left hQT']
          exact (norm_prefix_scalar_le _ hPsi m f G E Q hG' hgData.2.1 p s
            (fun h η => ψ h η) (d * u ^ 6) η).trans
            ((mul_le_mul (hRay p s) hψ (norm_nonneg _) hA.le).trans_eq (mul_assoc _ _ _).symm)
        · simp only [padded, ite_eq_right hQT', norm_zero]
          exact mul_nonneg (by positivity) (heightDensity_nonneg _ _)
      have hProfile (side : Bool) (u : O) (hu : u ∈ U j) :
          (P side u).shift = shift ∧ (P side u).mask = actualProjectionMask G mask u ∧
            ∀ t, odd t → ‖(P side u).phase t‖ ≤ 1 := by
        obtain ⟨ht, hmask, _, hphase⟩ := hP side u (hU j u hu).1
        exact ⟨ht, hmask, fun t _ => hphase ▸ hPhase t⟩
      have hU' (u : O) (hu : u ∈ U j) : ∃ d ∈ F j u,
          Z ^ c / 2 ≤ N[J[d]] ∧ N[J[d * u ^ 6]] ≤ Z ^ x := by
        obtain ⟨d, hd⟩ := (hU j u hu).2
        obtain ⟨_, _, _, hNd, hdc, _⟩ := hF j u hu d hd
        exact ⟨d, hd, hcEq.symm ▸ hdc, hNd⟩
      have hF' (u : O) (hu : u ∈ U j) (d : O) (hd : d ∈ F j u) :
          d ≠ 0 ∧ N[J[d]] ≤ Z ^ c ∧
            ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[d]).count P < 6 := by
        obtain ⟨hd₀, hfree, _, _, _, hdc⟩ := hF j u hu d hd
        exact ⟨hd₀, hcEq.symm ▸ hdc, hfree⟩
      have hZcap : x ≤ 2 * Yexp - k + e + 1 / 500 := by dsimp [x]; linarith
      have hNorm := hBandW Z k Yexp x c w ν g e jQ r (A * CΦ) θ η hZ hk hr hrow hYe
        (by dsimp [Yexp]; linarith only [hcol]) hν hν' hg hg' he heg hQR hZcap hc hcx hw hbZ
        (by positivity) hLZ D (hYeq ▸ hD₁) G Q hQ hgEq.ge hQeq mask f v l hl hDiv hfc hmc
        (U j) (F j) hU' hF' (P false) (P true) (hProfile false) (hProfile true)
        (fun p s u d => padded p s u d η) hScalar
      rw [hgEq] at hNorm
      have hPf : pf = Z ^ k / (Z ^ e * Z ^ (Yexp + g) * Z ^ Yexp) := by
        dsimp only [pf, K]
        rw [hYeq, heEq, hXeq]
      refine (le_of_eq ?_).trans hNorm
      apply congrArg (fun z : ℂ => ‖z‖)
      symm
      unfold value
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro d hd
      rw [← hPf, ← hYeq]
      have ht₁ := (hProfile false u hu).1
      have ht₂ := (hProfile true u hu).1
      by_cases hp : Q ∈ T u
      · have hWeight : actualKeyWeight χ Q shift pf (fun u d => padded p s u d η) u d =
            actualKeyWeight χ Q shift pf (fun u d => scalar Q u d p s η) u d := by
          unfold actualKeyWeight
          change (pf : ℂ) * padded p s u d η * _ * _ = (pf : ℂ) * scalar Q u d p s η * _ * _
          rw [show padded p s u d η = scalar Q u d p s η from ite_eq_left hp]
        rw [hWeight, ite_eq_left hp]
        exact (physical_key_term_eq χ D W W θ Y (P false u) (P true u) d p s Q hQ shift
          ht₁ ht₂ pf (fun u d => scalar Q u d p s) u η).symm
      · have hWeight : actualKeyWeight χ Q shift pf (fun u d => padded p s u d η) u d = 0 := by
          unfold actualKeyWeight
          change (pf : ℂ) * padded p s u d η * _ * _ = 0
          rw [show padded p s u d η = 0 from ite_eq_right hp, mul_zero, zero_mul, zero_mul]
        rw [hWeight, zero_mul, ite_eq_right hp]
  · have hPExact (u : O) (hu : u ≠ 0) :
        (P false u).shift = shift ∧ (P true u).shift = shift ∧
        (P false u).right = false ∧ (P true u).right = true ∧
        (P false u).mask = actualProjectionMask G mask u ∧ (P true u).mask = (P false u).mask ∧
        ∀ z : O, Ψ z = star (χ (Ideal.absNorm J[z])) * (P false u).phase (residue z) ∧
          Ψ z = star (χ (Ideal.absNorm J[z])) * (P true u).phase (residue z) := by
      obtain ⟨ht₁, hm₁, hr₁, hp₁⟩ := hP false u hu
      obtain ⟨ht₂, hm₂, hr₂, hp₂⟩ := hP true u hu
      exact ⟨ht₁, ht₂, hr₁, hr₂, hm₁, hm₂.trans hm₁.symm,
        fun z => ⟨hp₁.symm ▸ hPhaseEq z, hp₂.symm ▸ hPhaseEq z⟩⟩
    have hYpos : 0 < Y := by rw [hYeq]; positivity
    apply finite_prefix_chunk_eq_projected χ D Ψ m f v W Φ a b X K θ ha (by dsimp [X]; positivity)
      hB₁ hD G E hG hYpos hB₂ hD₁ hv hsW hUnit hm (P false) (P true) hPExact H bands U F
      (fun j _ u hu => (hU j u hu).1) (fun j _ u hu d hd => (hF j u hu d hd).2.2.1)
      hReindex (fun h η => ψ h η) (fun h => (ψ h).integrable)
    intro h hh
    simpa only [ψ, dite_eq_left hh] using (hFourier' h hh).1

#print axioms relaxed_actual_finite_prefix_chunk_bound

end GoldbachRelaxedActualPrefixChunk
