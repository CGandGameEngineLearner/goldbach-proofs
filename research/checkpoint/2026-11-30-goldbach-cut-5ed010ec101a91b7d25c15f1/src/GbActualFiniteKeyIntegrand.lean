import GbActualFiniteFrequencyProjection

namespace GoldbachActualFiniteKeyIntegrand

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CompletedGauss (primaryGenerator)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.FourierBridge (logPhase_continuous_left logPhase_norm)
open GoldbachActualFiniteFrequencyProjection GoldbachActualModerateProjectedKeys GoldbachProjectedLargeDualBand
open GoldbachActualDualGaussRaySaving (sourceDualRayWeight)
open GoldbachPoissonColumnWindowNormalization GoldbachProjectedCommonDivisor GoldbachProjectedRayNormColumns
open MeasureTheory
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem norm_twisted_apply (W : ℝ → ℂ) (θ x : ℝ) : ‖normTwistedSource W θ x‖ = ‖W x‖ := by
  rw [normTwistedSource, norm_mul, logPhase_norm, one_mul]

set_option maxHeartbeats 600000 in
theorem projected_column_continuous_bounded {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W : ℝ → ℂ) (Y : ℝ) (P : ProjectedProfile) (d : O) :
    Continuous (fun θ : ℝ => projectedColumn χ cap W θ Y P d) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖projectedColumn χ cap W θ Y P d‖ ≤ B := by
  let T := outsideSquarefreeIdeals (primeSupport P.mask ∪ reflectionExcludedPrimes q) cap
  let a (I : Id) := (moebius I : ℂ) * star (χ I.absNorm) * star (idealRowHom (P.shift * d) I) *
    sourceDualRayWeight P.right P.phase (residue (primaryGenerator I))
  let x (I : Id) := N[I] / Y
  have hEq (θ : ℝ) : projectedColumn χ cap W θ Y P d = ∑ I ∈ T, a I * normTwistedSource W θ (x I) := rfl
  constructor
  · simp only [hEq]
    apply continuous_finsetSum
    intro I _
    unfold normTwistedSource
    exact ((logPhase_continuous_left _).mul_const _).const_mul _
  · refine ⟨∑ I ∈ T, ‖a I‖ * ‖W (x I)‖,
      Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
    intro θ
    rw [hEq]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun I _ => by rw [norm_mul, norm_twisted_apply]))

theorem actual_finite_column_continuous_bounded {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W : ℝ → ℂ) (Y : ℝ) (P : ProjectedProfile) (d : O) (r : Coord) (Q : Id) :
    Continuous (fun θ : ℝ => actualFiniteColumn χ cap W θ Y P d r Q) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖actualFiniteColumn χ cap W θ Y P d r Q‖ ≤ B := by
  by_cases hQ : Q = 0
  · simp only [actualFiniteColumn, dite_eq_left hQ]
    exact ⟨continuous_const, 0, le_rfl, fun _ => by rw [norm_zero]⟩
  · simp only [actualFiniteColumn, dite_eq_right hQ]
    obtain ⟨h, B, hB, hb⟩ := projected_column_continuous_bounded χ cap (reciprocalSqrtWindow W)
      (Y / N[Q]) (removeCommon hQ (rayProject P r)) d
    exact ⟨h.const_mul _, ‖secondaryFactor χ Q P.shift d‖ * B, by positivity, fun θ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb θ) (norm_nonneg _)⟩

noncomputable def physicalKeyTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W₁ W₂ : ℝ → ℂ) (θ Y : ℝ) (P₁ P₂ : ProjectedProfile) (d : O)
    (r s : Coord) (Q : Id) (p : ℝ) (A : ℝ → ℂ) (η : ℝ) : ℂ :=
  ((p : ℂ) * A η) *
    (actualFiniteColumn χ cap W₁ (-η + θ) Y P₁ d r Q *
      star (actualFiniteColumn χ cap W₂ (η + θ) Y P₂ d s Q))

theorem physical_key_term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W₁ W₂ : ℝ → ℂ) (θ Y : ℝ) (P₁ P₂ : ProjectedProfile) (d : O)
    (r s : Coord) (Q : Id) (hQ : Supported Q) (t : O)
    (h₁ : P₁.shift = t) (h₂ : P₂.shift = t) (p : ℝ) (A : O → O → ℝ → ℂ) (u : O) (η : ℝ) :
    physicalKeyTerm χ cap W₁ W₂ θ Y P₁ P₂ d r s Q p (A u d) η =
      actualKeyWeight χ Q t p (fun u d => A u d η) u d *
        (projectedColumn χ cap (reciprocalSqrtWindow W₁) (-η + θ) (Y / N[Q]) (removeCommon hQ.1 (rayProject P₁ r)) d *
          conj (projectedColumn χ cap (reciprocalSqrtWindow W₂) (η + θ) (Y / N[Q])
            (removeCommon hQ.1 (rayProject P₂ s)) d)) := by
  unfold physicalKeyTerm actualKeyWeight
  rw [actual_finite_column_of_supported _ _ _ _ _ _ _ _ _ hQ,
    actual_finite_column_of_supported _ _ _ _ _ _ _ _ _ hQ, star_mul]
  have h₁' : secondaryFactor χ Q P₁.shift d = secondaryFactor χ Q t d :=
    congrArg (fun v => secondaryFactor χ Q v d) h₁
  have h₂' : secondaryFactor χ Q P₂.shift d = secondaryFactor χ Q t d :=
    congrArg (fun v => secondaryFactor χ Q v d) h₂
  rw [h₁', h₂']
  change _ = (p : ℂ) * A u d η * secondaryFactor χ Q t d * star (secondaryFactor χ Q t d) *
    (projectedColumn χ cap (reciprocalSqrtWindow W₁) (-η + θ) (Y / N[Q]) (removeCommon hQ.1 (rayProject P₁ r)) d *
      star (projectedColumn χ cap (reciprocalSqrtWindow W₂) (η + θ) (Y / N[Q]) (removeCommon hQ.1 (rayProject P₂ s)) d))
  ring

theorem physical_key_term_integrable {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W₁ W₂ : ℝ → ℂ) (θ Y : ℝ) (P₁ P₂ : ProjectedProfile) (d : O) (r s : Coord)
    (Q : Id) (p : ℝ) (c : ℂ) (ψ : ℝ → ℂ) (hψ : Integrable ψ) :
    Integrable (physicalKeyTerm χ cap W₁ W₂ θ Y P₁ P₂ d r s Q p (fun η => c * ψ η)) := by
  let L (η : ℝ) := actualFiniteColumn χ cap W₁ (-η + θ) Y P₁ d r Q
  let R (η : ℝ) := actualFiniteColumn χ cap W₂ (η + θ) Y P₂ d s Q
  let f (η : ℝ) := (p : ℂ) * c * (L η * star (R η))
  obtain ⟨hL, B₁, hB₁, hB₁'⟩ := actual_finite_column_continuous_bounded χ cap W₁ Y P₁ d r Q
  obtain ⟨hR, B₂, hB₂, hB₂'⟩ := actual_finite_column_continuous_bounded χ cap W₂ Y P₂ d s Q
  have hL' : Continuous L := hL.comp (continuous_id.neg.add continuous_const)
  have hR' : Continuous R := hR.comp (continuous_id.add continuous_const)
  have hf : Continuous f := (hL'.mul hR'.star).const_mul _
  have hF : Integrable (fun η => f η * ψ η) := by
    apply hψ.bdd_mul hf.aestronglyMeasurable (c := ‖(p : ℂ) * c‖ * (B₁ * B₂))
    refine Filter.Eventually.of_forall (fun η => ?_)
    simp only [f, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hB₁' _) (hB₂' _) (norm_nonneg _) hB₁) (by positivity)
  refine hF.congr (Filter.Eventually.of_forall (fun η => ?_))
  unfold physicalKeyTerm
  change (p : ℂ) * c * (L η * star (R η)) * ψ η = (p : ℂ) * (c * ψ η) * (L η * star (R η))
  ring

#print axioms physical_key_term_eq
#print axioms physical_key_term_integrable

end GoldbachActualFiniteKeyIntegrand
