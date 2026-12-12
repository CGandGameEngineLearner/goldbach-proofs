import GbActualPrefixHeightTwist
import GbExactFiniteProjectedKernel
import GbActualModerateProjectedKeys

namespace GoldbachActualFiniteFrequencyProjection

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open OAI.CompletedGauss (primaryGenerator)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.SecondPassArithmetic (normHeightTwist)
open OAI.InitialMeanSquare (outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open OAI.FourierBridge (logPhase)
open GoldbachActualFarGramShift GoldbachActualSixthProjectionMask GoldbachSexticDirectDetector
open GoldbachActualMaskedPairKernel GoldbachActualMovingDivisorPool GoldbachActualPrefixHeightTwist
open GoldbachExactFiniteProjectedKernel GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open GoldbachPoissonColumnWindowNormalization GoldbachProjectedRayNormColumns GoldbachActualModerateProjectedKeys
open GoldbachActualLargeGcdRegroup MeasureTheory
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

noncomputable def actualFiniteColumn {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W : ℝ → ℂ) (θ Y : ℝ) (P : ProjectedProfile) (d : O) (r : Coord) (Q : Id) : ℂ :=
  if hQ : Q = 0 then 0 else
    secondaryFactor χ Q P.shift d *
      projectedColumn χ cap (reciprocalSqrtWindow W) θ (Y / N[Q]) (removeCommon hQ (rayProject P r)) d

theorem actual_finite_column_of_supported {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W : ℝ → ℂ) (θ Y : ℝ) (P : ProjectedProfile) (d : O) (r : Coord) (Q : Id) (hQ : Supported Q) :
    actualFiniteColumn χ cap W θ Y P d r Q =
      secondaryFactor χ Q P.shift d *
        projectedColumn χ cap (reciprocalSqrtWindow W) θ (Y / N[Q]) (removeCommon hQ.1 (rayProject P r)) d := by
  simp only [actualFiniteColumn, dite_eq_right hQ.1]

theorem reduced_ray_column_height {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ) (W : ℝ → ℂ)
    (θ t Y : ℝ) (P : ProjectedProfile) (d : O) (r : Coord) (Q : Id) :
    reducedRayColumn χ cap (normTwistedSource W t) θ Y P d r Q =
      actualFiniteColumn χ cap W (θ + t) Y P d r Q := by
  unfold reducedRayColumn actualFiniteColumn
  split
  · rfl
  · rw [projected_column_height]
    rfl

noncomputable def reducedPhysicalPair {q : ℕ} (Ψ : O →* ℂ) (m t h : O) (W₁ W₂ : ℝ → ℂ)
    (Y : ℝ) (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (V : Coord → Coord → ℂ) (A B : Id) : ℂ :=
  let S := reflectionExcludedPrimes q
  V (residue (primaryGenerator A)) (residue (primaryGenerator B)) *
    ((reducedDualCoefficient S Ψ m t h W₁ Y false A / (Real.sqrt N[A] : ℂ)) *
      star (reducedDualCoefficient S Ψ m t h W₂ Y true B / (Real.sqrt N[B] : ℂ))) *
    paperRadialFourier Φ (R / ((N[A] / Y) * (N[B] / Y)))

set_option maxHeartbeats 1500000 in
/-- Apply the finite ray decomposition to the actual norm-height twisted
row. The fixed smooth windows are unchanged in the two final columns. -/
theorem actual_frequency_projection {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (Ψ : O →* ℂ) (m t d u : O) (hu : u ≠ 0)
    (W₁ W₂ : ℝ → ℂ) (a b Y R θ : ℝ) (ha : 0 < a) (hY : 0 < Y) (hBY : 1 ≤ b * Y)
    (hcap : b * Y ≤ cap) (hs₁ : Function.support W₁ ⊆ Set.Icc a b)
    (hs₂ : Function.support W₂ ⊆ Set.Icc a b) (hUnit : W₁ (1 / Y) = 0)
    (G : Id) (hG : G ≠ 0) (hm : m * excludedGenerator (reflectionExcludedPrimes q) ≠ 0)
    (P₁ P₂ : ProjectedProfile) (hShift₁ : P₁.shift = t) (hShift₂ : P₂.shift = t)
    (hRight₁ : P₁.right = false) (hRight₂ : P₂.right = true)
    (hP₁ : ∀ z : O, Ψ z = star (χ (Ideal.absNorm J[z])) * P₁.phase (residue z))
    (hP₂ : ∀ z : O, Ψ z = star (χ (Ideal.absNorm J[z])) * P₂.phase (residue z))
    (hMask₁ : P₁.mask = actualProjectionMask G (m * excludedGenerator (reflectionExcludedPrimes q)) u)
    (hMask₂ : P₂.mask = P₁.mask) (V : Coord → Coord → ℂ)
    (Φ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (hSep : ∀ x y : ℝ, 0 < x → 0 < y → |Real.log x| ≤ max |Real.log a| |Real.log b| →
      |Real.log y| ≤ max |Real.log a| |Real.log b| →
      paperRadialFourier Φ (R / (x * y)) = ∫ η : ℝ,
        (logPhase η (-Real.log x) * logPhase η (-Real.log y)) * ψ η) :
    let S := reflectionExcludedPrimes q
    let T₀ := outsideColumns (primeSupport G ∪ S) cap b Y
    let T := outsideColumns (primeSupport P₁.mask ∪ S) cap b Y
    (∑ p ∈ coprimePairs T₀,
      reducedPhysicalPair (q := q) (normHeightTwist Ψ θ) m t (d * u ^ 6) W₁ W₂ Y Φ R V p.1 p.2) =
      (Y : ℂ)⁻¹ * ∫ η : ℝ,
        (∑ r : Coord, ∑ s : Coord, V r s * ∑ Q ∈ divisorPool T, (moebius Q : ℂ) *
          (actualFiniteColumn χ cap W₁ (-η + θ) Y P₁ d r Q *
            star (actualFiniteColumn χ cap W₂ (η + θ) Y P₂ d s Q))) * ψ η := by
  let S := reflectionExcludedPrimes q
  let T₀ := outsideColumns (primeSupport G ∪ S) cap b Y
  let T := outsideColumns (primeSupport P₁.mask ∪ S) cap b Y
  let Wθ₁ := normTwistedSource W₁ θ
  let Wθ₂ := normTwistedSource W₂ θ
  let Q (A B : Id) := V (residue (primaryGenerator A)) (residue (primaryGenerator B))
  let K (A B : Id) := paperRadialFourier Φ (R / ((N[A] / Y) * (N[B] / Y)))
  let L (A B : Id) := Q A B * K A B * ((Real.sqrt N[A] : ℂ)⁻¹ * star ((Real.sqrt N[B] : ℂ)⁻¹))
  have hBad : fixedBadPrimes ⊆ primeSupport G ∪ S :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hSupport (A : Id) (hA : A ∈ T₀) : Supported A := by
    have h := outsideSquarefree_admissible (primeSupport G ∪ S) cap hBad A (Finset.mem_filter.mp hA).1
    exact ⟨h.1,h.2.2⟩
  have hWindow : Wθ₁ (1 / Y) = 0 := by
    simp only [Wθ₁, normTwistedSource, hUnit, mul_zero]
  have hLeft :
      (∑ p ∈ coprimePairs T₀, reducedPhysicalPair (q := q) (normHeightTwist Ψ θ) m t (d * u ^ 6)
        W₁ W₂ Y Φ R V p.1 p.2) = ∑ p ∈ coprimePairs T₀, L p.1 p.2 *
        (reducedDualCoefficient S Ψ m t (d * u ^ 6) Wθ₁ Y P₁.right p.1 *
          star (reducedDualCoefficient S Ψ m t (d * u ^ 6) Wθ₂ Y P₂.right p.2)) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hHeight := reduced_dual_pair_height S Ψ m t (d * u ^ 6) W₁ W₂ Y θ hY false true
      p.1 p.2 (hSupport _ hA) (hSupport _ hB)
    unfold reducedPhysicalPair
    simp only [div_eq_mul_inv, star_mul, hRight₁, hRight₂]
    change Q p.1 p.2 * _ * K p.1 p.2 = _
    calc
      _ = L p.1 p.2 * (reducedDualCoefficient S (normHeightTwist Ψ θ) m t (d * u ^ 6) W₁ Y false p.1 *
          star (reducedDualCoefficient S (normHeightTwist Ψ θ) m t (d * u ^ 6) W₂ Y true p.2)) := by
        dsimp only [L]
        ring
      _ = _ := congrArg (L p.1 p.2 * ·) hHeight
  have hMask := reduced_dual_pair_sum_eq_project_term χ Ψ m t d u hu cap b Y Wθ₁ Wθ₂ G hG hm
    P₁ P₂ hShift₁ hShift₂ hP₁ hP₂ hMask₁ L
  have hMatch :
      (∑ p ∈ coprimePairs T, L p.1 p.2 * (projectTerm χ Wθ₁ 0 Y P₁ d p.1 *
        star (projectTerm χ Wθ₂ 0 Y P₂ d p.2))) =
      ∑ p ∈ coprimePairs T, Q p.1 p.2 * ((projectTerm χ Wθ₁ 0 Y P₁ d p.1 / (Real.sqrt N[p.1] : ℂ)) *
        star (projectTerm χ Wθ₂ 0 Y P₂ d p.2 / (Real.sqrt N[p.2] : ℂ))) * K p.1 p.2 := by
    apply Finset.sum_congr rfl
    intro p _
    simp only [L, div_eq_mul_inv, star_mul]
    ring
  have hProjected := finite_dual_kernel_eq_projected_columns χ cap Wθ₁ Wθ₂ a b Y R ha hY hBY hcap
    ((normTwistedSource_support _ _).trans hs₁) ((normTwistedSource_support _ _).trans hs₂) hWindow
    P₁ P₂ hMask₂.symm d V Φ ψ hψ hSep
  refine hLeft.trans (hMask.trans (hMatch.trans (hProjected.trans ?_)))
  apply congrArg ((Y : ℂ)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with η
  simp only [Wθ₁, Wθ₂, reduced_ray_column_height]

#print axioms actual_frequency_projection

end GoldbachActualFiniteFrequencyProjection
