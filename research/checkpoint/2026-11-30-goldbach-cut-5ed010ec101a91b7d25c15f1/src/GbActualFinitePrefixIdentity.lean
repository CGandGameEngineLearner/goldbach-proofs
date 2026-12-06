import GbActualFiniteKeyIntegrand
import GbFiniteProjectedIntegralAssembly
import GbRawFinitePrefixPair
import GbFiniteSixthDyadicBands

namespace GoldbachActualFinitePrefixIdentity

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open OAI.CompletedGauss (primaryGenerator norm_at_least_one)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport idealDivisors)
open OAI.ConcretePrimeRowBridge (mem_outsideIdealsUpTo)
open OAI.SecondPassArithmetic (normHeightTwist)
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open OAI.FourierBridge (logPhase)
open GoldbachRawFinitePrefixPair GoldbachActualSmallCommonFrequencyTail GoldbachActualFarGramShift
open GoldbachActualMaskedPairKernel GoldbachActualFiniteFrequencyProjection GoldbachFiniteProjectedIntegralAssembly
open GoldbachActualMovingDivisorPool GoldbachActualSixthProjectionMask GoldbachActualFiniteKeyIntegrand
open GoldbachProjectedLargeDualBand GoldbachSexticDirectDetector GoldbachActualLargeGcdRegroup GoldbachSexticGcdEnergy
open UniqueFactorizationMonoid (moebius)
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

noncomputable def prefixRay : Coord → Coord → ℂ := MixedCrossSeparation.quadraticRayPair

noncomputable def prefixScalar {q : ℕ} (Ψ : O →* ℂ) (m f : O) (G E Q : Id)
    (r s : Coord) (ψ : O → ℝ → ℂ) (h : O) (η : ℝ) : ℂ :=
  let cf := commonSourceFactor (reflectionExcludedPrimes q) Ψ m f G
  ((moebius E : ℂ) * (cf * star cf) * prefixRay r s * (moebius Q : ℂ)) * ψ h η

theorem norm_prefix_scalar_le {q : ℕ} (Ψ : O →* ℂ) (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (m f : O)
    (G E Q : Id) (hG : Supported G) (hGsq : Squarefree G) (r s : Coord)
    (ψ : O → ℝ → ℂ) (h : O) (η : ℝ) :
    ‖prefixScalar (q := q) Ψ m f G E Q r s ψ h η‖ ≤ ‖prefixRay r s‖ * ‖ψ h η‖ := by
  have hc := norm_common_source_factor_le_one (reflectionExcludedPrimes q) Ψ hΨ m f G hG hGsq
  unfold prefixScalar
  simp only [norm_mul, norm_star]
  calc
    _ ≤ 1 * (1 * 1) * ‖prefixRay r s‖ * 1 * ‖ψ h η‖ := by
      gcongr
      · exact OAI.QuadraticInitialBound.norm_ideal_moebius_le_one E
      · exact OAI.QuadraticInitialBound.norm_ideal_moebius_le_one Q
    _ = _ := by simp

noncomputable def finitePrefixChunk {q : ℕ} (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (b X K : ℝ) (cap : ℕ) (G E : Id) (H : Finset O) : ℂ :=
  let S := reflectionExcludedPrimes q
  let c := outsideCoefficient S Ψ m f W X
  (X : ℂ)⁻¹ * ∑ p ∈ residualPairs (outsideColumns S cap b X) G,
    (c (G * p.1) * star (c (G * p.2))) *
      (cutPairWeight K E p.1 p.2 * ∑ h ∈ H, actualDualTerm Φ (K / N[E]) p.1 p.2 h)

theorem gcd_index_outside_squarefree (S : Finset Id) (cap : ℕ) (b X : ℝ) (G : Id)
    (hG : G ∈ gcdIndices (outsideColumns S cap b X)) : G ∈ outsideSquarefreeIdeals S cap := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hG
  have hA := (Finset.mem_offDiag.mp hp).1
  have hA' := (Finset.mem_filter.mp hA).1
  obtain ⟨hAO, hAS⟩ := Finset.mem_filter.mp hA'
  obtain ⟨hAN, hc, hAvoid⟩ := mem_outsideIdealsUpTo.mp hAO
  have hdvd : p.1 ⊔ p.2 ∣ p.1 := Ideal.dvd_iff_le.mpr le_sup_left
  have hsq := hAS.squarefree_of_dvd hdvd
  have hGN := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hsq.ne_zero)
  exact Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr
    ⟨hGN, (Nat.le_of_dvd hAN (map_dvd Ideal.absNorm hdvd)).trans hc,
      fun P hP hPG => hAvoid P hP (hPG.trans hdvd)⟩, hsq⟩

private theorem finite_chunk_interchange {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (C : ι → ℂ) (f : ι → κ → ℂ) (w : ℂ) :
    w * (∑ a ∈ S, C a * ∑ e ∈ T, f a e) = ∑ e ∈ T, w * ∑ a ∈ S, C a * f a e := by
  calc
    _ = w * (∑ a ∈ S, ∑ e ∈ T, C a * f a e) := by
      exact congrArg (w * ·) (Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _))
    _ = w * (∑ e ∈ T, ∑ a ∈ S, C a * f a e) := congrArg (w * ·) Finset.sum_comm
    _ = _ := Finset.mul_sum _ _ _

set_option maxHeartbeats 1000000 in
theorem small_common_prefix_eq_chunk_sum {q : ℕ} (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (b Z k y : ℝ) (cap : ℕ) :
    let S := reflectionExcludedPrimes q
    let X := Z ^ y
    let K := Z ^ k
    let cols := outsideColumns S cap b X
    let c := outsideCoefficient S Ψ m f W X
    (X : ℂ)⁻¹ * smallCommonDualPrefix Φ Z k y cols c =
      ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ)),
        ∑ E ∈ idealDivisors G, finitePrefixChunk (q := q) Ψ m f W Φ b X K cap G E
          (dualRowsBelow (factoredDualCap Z k y G E)) := by
  let S := reflectionExcludedPrimes q
  let X := Z ^ y
  let K := Z ^ k
  let cols := outsideColumns S cap b X
  let c := outsideCoefficient S Ψ m f W X
  let gs := (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ))
  let C (G : Id) (p : Id × Id) := c (G * p.1) * star (c (G * p.2))
  let B (G : Id) (p : Id × Id) (E : Id) :=
    cutPairWeight K E p.1 p.2 * ∑ h ∈ dualRowsBelow (factoredDualCap Z k y G E),
      actualDualTerm Φ (K / N[E]) p.1 p.2 h
  change (X : ℂ)⁻¹ * (∑ G ∈ gs, ∑ p ∈ residualPairs cols G,
    C G p * ∑ E ∈ idealDivisors G, B G p E) =
      ∑ G ∈ gs, ∑ E ∈ idealDivisors G, (X : ℂ)⁻¹ *
        (∑ p ∈ residualPairs cols G, C G p * B G p E)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun G _ => finite_chunk_interchange
    (residualPairs cols G) (idealDivisors G) (C G) (B G) (X : ℂ)⁻¹)

set_option maxHeartbeats 2500000 in
/-- One original common ideal and one row divisor give precisely the finite
secondary-key integral. Its weights and windows are those of the physical
column estimates, including the two opposite Fourier height shifts. -/
theorem finite_prefix_chunk_eq_projected {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (Ψ : O →* ℂ) (m f v : O) (W : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ))
    (a b X K θ : ℝ) (ha : 0 < a) (_hX : 0 < X) (hBX : 1 ≤ b * X) (hcap : b * X ≤ cap)
    (G E : Id) (hG : G ∈ outsideSquarefreeIdeals (reflectionExcludedPrimes q) cap)
    (hY : 0 < X / N[G]) (hBY : 1 ≤ b * (X / N[G])) (hBYcap : b * (X / N[G]) ≤ cap)
    (hSplit : primaryGenerator G = idealGenerator E * v)
    (hs : Function.support W ⊆ Set.Icc a b) (hUnit : W (1 / (X / N[G])) = 0)
    (hm : m * excludedGenerator (reflectionExcludedPrimes q) ≠ 0)
    (P₁ P₂ : O → ProjectedProfile)
    (hP : ∀ u : O, u ≠ 0 →
      (P₁ u).shift = f ^ 2 * idealGenerator E * v ^ 2 ∧ (P₂ u).shift = f ^ 2 * idealGenerator E * v ^ 2 ∧
      (P₁ u).right = false ∧ (P₂ u).right = true ∧
      (P₁ u).mask = actualProjectionMask G (m * excludedGenerator (reflectionExcludedPrimes q)) u ∧
      (P₂ u).mask = (P₁ u).mask ∧
      ∀ z : O, Ψ z = star (χ (Ideal.absNorm J[z])) * (P₁ u).phase (residue z) ∧
        Ψ z = star (χ (Ideal.absNorm J[z])) * (P₂ u).phase (residue z))
    (H : Finset O) (D : Finset ℕ) (U : ℕ → Finset O) (F : ℕ → O → Finset O)
    (hU : ∀ j ∈ D, ∀ u ∈ U j, u ≠ 0)
    (hF : ∀ j ∈ D, ∀ u ∈ U j, ∀ d ∈ F j u, d * u ^ 6 ∈ H)
    (hReindex : ∀ c : O → ℂ, (∑ h ∈ H, c h) = ∑ j ∈ D, ∑ u ∈ U j, ∑ d ∈ F j u, c (d * u ^ 6))
    (ψ : O → ℝ → ℂ) (hψ : ∀ h : O, Integrable (ψ h))
    (hSep : ∀ h ∈ H, ∀ x y : ℝ, 0 < x → 0 < y → |Real.log x| ≤ max |Real.log a| |Real.log b| →
      |Real.log y| ≤ max |Real.log a| |Real.log b| →
      paperRadialFourier Φ ((((K / N[E]) * N[J[h]] / (X / N[G]) ^ 2)) / (x * y)) =
        ∫ η : ℝ, (logPhase η (-Real.log x) * logPhase η (-Real.log y)) * ψ h η) :
    let S := reflectionExcludedPrimes q
    let Y := X / N[G]
    let p := K / (N[E] * X * Y)
    let T₀ := divisorPool (outsideColumns (primeSupport G ∪ S) cap b Y)
    let T (u : O) := divisorPool (outsideColumns (primeSupport (P₁ u).mask ∪ S) cap b Y)
    finitePrefixChunk (q := q) (normHeightTwist Ψ θ) m f W Φ b X K cap G E H =
      ∑ Q ∈ T₀, ∑ j ∈ D, ∫ η : ℝ, ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
        if Q ∈ T u then physicalKeyTerm χ cap W W θ Y (P₁ u) (P₂ u) d r s Q p
          (prefixScalar (q := q) (normHeightTwist Ψ θ) m f G E Q r s ψ (d * u ^ 6)) η else 0 := by
  let S := reflectionExcludedPrimes q
  let Y := X / N[G]
  let R := K / N[E]
  let t := f ^ 2 * idealGenerator E * v ^ 2
  let p := K / (N[E] * X * Y)
  let Ψθ := normHeightTwist Ψ θ
  let c := outsideCoefficient S Ψθ m f W X
  let cf := commonSourceFactor S Ψθ m f G
  let mulE : ℂ := (moebius E : ℂ) * (R : ℂ) * (cf * star cf)
  let pairs := residualPairs (outsideColumns S cap b X) G
  let B := outsideColumns (primeSupport G ∪ S) cap b Y
  let T₀ := divisorPool B
  let T (u : O) := divisorPool (outsideColumns (primeSupport (P₁ u).mask ∪ S) cap b Y)
  let Freq (h : O) := R * N[J[h]] / Y ^ 2
  let dterm (h : O) (a b : Id) := actualDualTerm Φ R a b h
  let coeff (a b : Id) := c (G * a) * star (c (G * b))
  let pair (h : O) (a b : Id) := reducedPhysicalPair (q := q) Ψθ m t h W W Y Φ (Freq h) prefixRay a b
  let key (u d : O) (r s : Coord) (Q : Id) (η : ℝ) :=
    physicalKeyTerm χ cap W W θ Y (P₁ u) (P₂ u) d r s Q p
      (prefixScalar (q := q) Ψθ m f G E Q r s ψ (d * u ^ 6)) η
  have hg := outsideSquarefree_admissible S cap (reflectionExcludedPrimes_bad q) G hG
  have hGS : Supported G := ⟨hg.1, hg.2.2⟩
  have hPairEq : pairs = coprimePairs B :=
    residual_pairs_eq S cap (reflectionExcludedPrimes_prime q) b X hBX hcap G hG hBY
  have hAd (A : Id) (hA : A ∈ B) :=
    outsideSquarefree_admissible (primeSupport G ∪ S) cap
      ((reflectionExcludedPrimes_bad q).trans Finset.subset_union_right) A (Finset.mem_filter.mp hA).1
  have hGmul (A : Id) (hA : A ∈ B) : Squarefree (G * A) := by
    have h := (mem_residual_outside_columns_iff S cap (reflectionExcludedPrimes_prime q)
      b X hBX hcap G hG A).mpr (by
        obtain ⟨hA₁, hA₂⟩ := Finset.mem_filter.mp hA
        exact ⟨by simpa only [Finset.union_comm] using hA₁,
          by
            change N[A] ≤ max 1 (b * Y) at hA₂
            rw [max_eq_right (show 1 ≤ b * Y from hBY)] at hA₂
            exact hA₂⟩)
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ((mem_residualCols _ _ _ hg.1).mp h)).1).2
  have hRaw (h : O) (z : Id × Id) (hz : z ∈ coprimePairs B) :
      coeff z.1 z.2 * (cutPairWeight K E z.1 z.2 * dterm h z.1 z.2) = mulE * pair h z.1 z.2 := by
    obtain ⟨hA, hB'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    have h₁ := hAd _ hA
    have h₂ := hAd _ hB'
    have hSq₁ := hGmul _ hA
    have hSq₂ := hGmul _ hB'
    exact cut_pair_term_eq_reduced S Ψθ m f W Φ X K G E z.1 z.2 hGS ⟨h₁.1,h₁.2.2⟩ ⟨h₂.1,h₂.2.2⟩
      hg.2.1 h₁.2.1 h₂.2.1 hSq₁ hSq₂ (OAI.CanonicalQuadraticSieve.ideals_coprime_of_relprime _ _
        (squarefree_mul_iff.mp hSq₁).1) (OAI.CanonicalQuadraticSieve.ideals_coprime_of_relprime _ _
        (squarefree_mul_iff.mp hSq₂).1) hY.ne' v h hSplit
  have hQ j (hj : j ∈ D) (u : O) (hu : u ∈ U j) : T u ⊆ T₀ := by
    have hP' := hP u (hU j hj u hu)
    change divisorPool (outsideColumns (primeSupport (P₁ u).mask ∪ S) cap b Y) ⊆ T₀
    rw [hP'.2.2.2.2.1]
    exact actual_divisor_pool_subset q cap b Y hg.1 hm (hU j hj u hu)
  have hKey (u d : O) (r s : Coord) (Q : Id) : Integrable (key u d r s Q) :=
    physical_key_term_integrable χ cap W W θ Y (P₁ u) (P₂ u) d r s Q p
      ((moebius E : ℂ) * (cf * star cf) * prefixRay r s * (moebius Q : ℂ)) (ψ (d * u ^ 6)) (hψ _)
  have hScalarEq : (X : ℂ)⁻¹ * mulE * (Y : ℂ)⁻¹ =
      (p : ℂ) * ((moebius E : ℂ) * (cf * star cf)) := by
    dsimp only [mulE, p, R]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hFreq (j : ℕ) (hj : j ∈ D) (u : O) (hu : u ∈ U j) (d : O) (hd : d ∈ F j u) :
      ((X : ℂ)⁻¹ * mulE) * (∑ z ∈ coprimePairs B, pair (d * u ^ 6) z.1 z.2) =
        ∫ η : ℝ, ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T u, key u d r s Q η := by
    have hu0 := hU j hj u hu
    obtain ⟨hP₁, hP₂, hRight₁, hRight₂, hMask₁, hMask₂, hBase⟩ := hP u hu0
    have hProj := actual_frequency_projection χ cap Ψ m t d u hu0 W W a b Y (Freq (d * u ^ 6)) θ ha hY
      hBY hBYcap hs hs hUnit G hg.1 hm (P₁ u) (P₂ u) hP₁ hP₂ hRight₁ hRight₂
      (fun z => (hBase z).1) (fun z => (hBase z).2) hMask₁ hMask₂ prefixRay Φ (ψ (d * u ^ 6))
      (hψ _) (hSep _ (hF j hj u hu d hd))
    dsimp only at hProj
    change _ * (∑ z ∈ coprimePairs B, pair (d * u ^ 6) z.1 z.2) = _
    rw [hProj, ← mul_assoc, hScalarEq, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with η
    dsimp only [key, physicalKeyTerm, prefixScalar]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    exact Finset.sum_congr rfl (fun Q _ => by ring)
  change finitePrefixChunk (q := q) Ψθ m f W Φ b X K cap G E H =
    ∑ Q ∈ T₀, ∑ j ∈ D, ∫ η : ℝ, ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
      if Q ∈ T u then key u d r s Q η else 0
  calc
    _ = (X : ℂ)⁻¹ * ∑ z ∈ coprimePairs B, ∑ h ∈ H, mulE * pair h z.1 z.2 := by
      unfold finitePrefixChunk
      dsimp only
      change (X : ℂ)⁻¹ * (∑ z ∈ pairs, coeff z.1 z.2 *
        (cutPairWeight K E z.1 z.2 * ∑ h ∈ H, dterm h z.1 z.2)) = _
      rw [hPairEq]
      apply congrArg ((X : ℂ)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun h _ => hRaw h z hz)
    _ = ∑ h ∈ H, ((X : ℂ)⁻¹ * mulE) * ∑ z ∈ coprimePairs B, pair h z.1 z.2 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j ∈ D, ∑ u ∈ U j, ∑ d ∈ F j u,
        ∫ η : ℝ, ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T u, key u d r s Q η := by
      rw [hReindex]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.sum_congr rfl (hFreq j hj u hu)
    _ = _ := projected_finite_integral_reorder D U F T T₀ hQ key hKey

#print axioms norm_prefix_scalar_le
#print axioms small_common_prefix_eq_chunk_sum
#print axioms finite_prefix_chunk_eq_projected

end GoldbachActualFinitePrefixIdentity
