import GbActualFarGramPoissonAssembly
import GbSquarefreeDualGaussPhase
import OAI.NumberTheory.DirichletL.Eisenstein.PrimeGaussFactors

namespace GoldbachActualFarGramShift

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CubicJacobiGlobal (symbol)
open OAI.CompletedGauss hiding O
open OAI.CubicEisenstein (normalizedCubicUnitGauss normalizedCubicUnitGauss_coprime_product
  normalizedCubicUnitGauss_eq_gaussTwo)
open OAI.CanonicalQuadraticSieve (Supported supported_mul_iff supported_primaryGenerator_ne_zero)
open OAI.ConcreteTraceCRT
open OAI.ActualEisensteinCoordinates (residue)
open OAI.QuadraticGaussRay (fixedGValue)
open GoldbachSquarefreeDualGaussPhase GoldbachSexticDirectDetector
open GoldbachSexticBandKernel (gaussAmplitude)
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem star_idealRowHom_pow_five (z : O) (I : Id) (hI : Supported I) :
    star (idealRowHom z I) = idealRowHom z I ^ 5 := by
  have h := idealRowHom_sixth_mask z I hI
  rw [idealRowHom_argument_pow _ _ _ hI, ← GoldbachSexticIdealPair.idealRowHom_mul_star I hI z] at h
  by_cases hzero : idealRowHom z I = 0
  · simp [hzero]
  · apply mul_left_cancel₀ hzero
    rw [← h, ← pow_succ']

theorem row_pow_add_six (z : O) (I : Id) (hI : Supported I) (j : ℕ) (hj : 0 < j) :
    idealRowHom z I ^ (j + 6) = idealRowHom z I ^ j := by
  rw [pow_add, ← idealRowHom_argument_pow z 6 I hI, idealRowHom_sixth_mask z I hI]
  split_ifs with hcop
  · rw [mul_one]
  · have hm := idealRowHom_sixth_mask z I hI
    rw [ite_eq_right hcop, idealRowHom_argument_pow z 6 I hI] at hm
    have hn : idealRowHom z I = 0 := by
      by_contra h
      exact pow_ne_zero 6 h hm
    rw [hn, zero_pow hj.ne', zero_mul]

theorem star_idealRowHom_sq (z : O) (I : Id) (hI : Supported I) :
    star (idealRowHom z I ^ 2) = idealRowHom z I ^ 4 := by
  rw [star_pow, star_idealRowHom_pow_five z I hI, ← pow_mul]
  exact row_pow_add_six z I hI 4 (by decide)

/-- The raw finite Gaussian dilation and the cubic source phase together
shift the dual sextic argument by `f² e q²`, where `g = e q`. -/
theorem combined_dual_shift (I : Id) (hI : Supported I) (f e q h : O) :
    (idealRowHom f I ^ 4 * idealRowHom (e * q) I ^ 4 * idealRowHom e I) *
      star (idealRowHom h I) =
      star (idealRowHom (f ^ 2 * e * q ^ 2 * h) I) := by
  simp only [idealRowHom_argument_mul, idealRowHom_argument_pow _ _ _ hI, star_mul,
    star_idealRowHom_sq _ I hI, star_idealRowHom_pow_five _ I hI, mul_pow]
  ring

private theorem span_primary_of_supported (I : Id) (hI : Supported I) :
    Ideal.span {primaryGenerator I} = I :=
  (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI)).1

/-- The normalized cubic Gauss coefficients factor along coprime products
with the fourth-power sextic reciprocity phase. -/
theorem source_gauss_common_factor (G A : Id) (hG : Supported G) (hA : Supported A)
    (hGsq : Squarefree G) (hAsq : Squarefree A) (hP : Squarefree (G * A))
    (hcop : IsCoprime G A) :
    squarefreeGaussCoefficient (G * A) =
      squarefreeGaussCoefficient G * squarefreeGaussCoefficient A *
        idealRowHom (primaryGenerator G) A ^ 4 := by
  let g := primaryGenerator G
  let a := primaryGenerator A
  have hg := supported_primaryGenerator_ne_zero G hG
  have ha := supported_primaryGenerator_ne_zero A hA
  have hP' : primaryGenerator (G * A) ≠ 0 := by rw [primaryGenerator_mul]; exact mul_ne_zero hg ha
  have hga : IsCoprime g a := by
    apply (Ideal.isCoprime_span_singleton_iff g a).mp
    change IsCoprime (Ideal.span {primaryGenerator G}) (Ideal.span {primaryGenerator A})
    rwa [span_primary_of_supported G hG, span_primary_of_supported A hA]
  have hs := normalizedCubicUnitGauss_coprime_product g a hg ha
    (primaryGenerator_spec _ hg).2 (primaryGenerator_spec _ ha).2 hga
  have hχ : eisEmbedding (symbol g a) = idealRowHom g A ^ 2 := by
    rw [idealRowHom_square]
    simp only [symbol, show Ideal.span {a} = A from span_primary_of_supported A hA]
  have hT := congrArg star hs
  simp only [star_star, star_mul, hχ, star_idealRowHom_sq _ _ hA] at hT
  rw [squarefreeGaussCoefficient_eq (G * A) hP hP', squarefreeGaussCoefficient_eq G hGsq hg,
    squarefreeGaussCoefficient_eq A hAsq ha,
    ← normalizedCubicUnitGauss_eq_gaussTwo (G * A) hP' hP,
    ← normalizedCubicUnitGauss_eq_gaussTwo G hg hGsq,
    ← normalizedCubicUnitGauss_eq_gaussTwo A ha hAsq, primaryGenerator_mul,
    angularFactor_mul, star_mul]
  change _ * normalizedCubicUnitGauss (g * a) = _
  rw [hT]
  ring

def commonSourceFactor (S : Finset Id) (Ψ : O →* ℂ) (m f : O) (G : Id) : ℂ :=
  columnWeight (rowTwist Ψ (m * excludedGenerator S) f 1) G

theorem outside_coefficient_common_factor (S : Finset Id) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (X : ℝ) (G A : Id) (hG : Supported G) (hA : Supported A)
    (hGsq : Squarefree G) (hAsq : Squarefree A) (hP : Squarefree (G * A))
    (hcop : IsCoprime G A) :
    outsideCoefficient S Ψ m f W X (G * A) =
      commonSourceFactor S Ψ m f G *
        (squarefreeGaussCoefficient A *
          rowTwist Ψ (m * excludedGenerator S) f 1 (primaryGenerator A) *
          idealRowHom (primaryGenerator G) A ^ 4 * W (N[A] / (X / N[G]))) := by
  simp only [outsideCoefficient, commonSourceFactor, columnWeight]
  rw [source_gauss_common_factor G A hG hA hGsq hAsq hP hcop,
    primaryGenerator_mul, map_mul, map_mul Ideal.absNorm, Nat.cast_mul, div_div_eq_mul_div]
  ring

theorem exists_divisor_quotient_shift (G E : Id) (hG : Supported G) (hE : E ∣ G) :
    ∃ q : O, primaryGenerator G = ConcretePrimeRowBridge.idealGenerator E * q ∧
      q ≠ 0 ∧ N[Ideal.span {q}] * N[E] = N[G] := by
  have hmem : primaryGenerator G ∈ E := by
    apply (Ideal.span_singleton_le_iff_mem E).mp
    rwa [span_primary_of_supported G hG, ← Ideal.dvd_iff_le]
  rw [← ConcretePrimeRowBridge.span_idealGenerator E, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, hq, fun hz => supported_primaryGenerator_ne_zero G hG (by rw [hq, hz, mul_zero]), ?_⟩
  have hs := congrArg (fun z : O => Ideal.span ({z} : Set O)) hq
  rw [span_primary_of_supported G hG, ← Ideal.span_singleton_mul_span_singleton,
    ConcretePrimeRowBridge.span_idealGenerator] at hs
  rw [hs, map_mul, Nat.cast_mul, mul_comm]

theorem norm_combined_dual_shift (f e q : O) :
    N[Ideal.span {f ^ 2 * e * q ^ 2}] =
      N[Ideal.span {f}] ^ 2 * N[Ideal.span {e}] * N[Ideal.span {q}] ^ 2 := by
  simp only [← Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]

/-- The original column coefficient times its Poisson Gauss factor has
exactly one sextic frequency, one moving coprimality mask, and one ray factor. -/
theorem outside_column_dual_phase (S : Finset Id) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (X : ℝ) (G A : Id) (hG : Supported G) (hA : Supported A)
    (hGsq : Squarefree G) (hAsq : Squarefree A) (hP : Squarefree (G * A))
    (hcop : IsCoprime G A) (e q h : O) (hsplit : primaryGenerator G = e * q)
    (right : Bool) :
    outsideCoefficient S Ψ m f W X (G * A) * gaussAmplitude right A *
        idealRowHom e A * star (idealRowHom h A) =
      commonSourceFactor S Ψ m f G *
        ((moebius A : ℂ) * fixedGValue (residue (primaryGenerator A)) *
          (if right then star (idealRowHom (-1) A) else 1) *
          Ψ (primaryGenerator A) * coprimalityMask (m * excludedGenerator S) (primaryGenerator A) *
          star (idealRowHom ((f ^ 2 * e * q ^ 2) * h) A) * W (N[A] / (X / N[G]))) := by
  let a := primaryGenerator A
  have hs : Supported (Ideal.span {a}) := by
    rw [show Ideal.span {a} = A from span_primary_of_supported A hA]
    exact hA
  have hRow := rowTwist_extract_sixth_mask Ψ (m * excludedGenerator S) f 1 a hs
  rw [show Ideal.span {a} = A from span_primary_of_supported A hA,
    mul_one, idealRowHom_argument_pow f 4 A hA] at hRow
  have hAmp : squarefreeGaussCoefficient A * gaussAmplitude right A =
      (moebius A : ℂ) * fixedGValue (residue a) * (if right then star (idealRowHom (-1) A) else 1) := by
    cases right
    · simpa only [Bool.false_eq_true, ite_false, mul_one] using squarefree_source_dual_phase A hA hAsq
    · simpa only [ite_true] using squarefree_source_dual_phase_right A hA hAsq
  rw [outside_coefficient_common_factor S Ψ m f W X G A hG hA hGsq hAsq hP hcop,
    show rowTwist Ψ (m * excludedGenerator S) f 1 (primaryGenerator A) = _ from hRow, hsplit]
  calc
    _ = commonSourceFactor S Ψ m f G *
        ((squarefreeGaussCoefficient A * gaussAmplitude right A) *
          Ψ a * coprimalityMask (m * excludedGenerator S) a *
          ((idealRowHom f A ^ 4 * idealRowHom (e * q) A ^ 4 * idealRowHom e A) *
            star (idealRowHom h A)) * W (N[A] / (X / N[G]))) := by ring
    _ = _ := by rw [hAmp, combined_dual_shift A hA]

open OAI.DisjointSexticGauss

theorem ideal_radical_eq_of_squarefree (A : Id) (hA : Supported A) (hAsq : Squarefree A) :
    A.radical = A := by
  rw [← primaryRadical_span A hA, primaryRadical]
  let p (P : PrimeIndex A) := primaryPrime P.val
  have hmem (P : PrimeIndex A) : P.val ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp P.property
  have hp (P : PrimeIndex A) : Ideal.span {p P} = P.val :=
    (primaryPrime_spec P.val (primaryPrime_ne_zero P.val (hA.2 _ (hmem P)).1)).2.2.1
  change Ideal.span {∏ P, p P} = A
  rw [OAI.FiniteGaussPhase.span_finset_prod Finset.univ p]
  simp only [hp]
  calc
    _ = ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset, P :=
      Finset.prod_coe_sort _ (fun P : Id => P)
    _ = (UniqueFactorizationMonoid.normalizedFactors A).dedup.prod := by simp [Finset.prod, Multiset.toFinset]
    _ = A := by
      rw [Multiset.dedup_eq_self.mpr ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hA.1).mp hAsq),
        Ideal.prod_normalizedFactors_eq_self hA.1]

theorem radical_excess_eq_one_of_squarefree (A : Id) (hA : Supported A) (hAsq : Squarefree A) :
    radicalExcess A = 1 := by
  have h := primaryRadical_mul_excess A hA
  rw [primaryRadical_span A hA, ideal_radical_eq_of_squarefree A hA hAsq] at h
  exact mul_left_cancel₀ hA.1 (h.trans (mul_one A).symm)

theorem squarefree_dual_geometry (A B : Id) (hA : Supported A) (hB : Supported B)
    (hAsq : Squarefree A) (hBsq : Squarefree B) (K : ℝ) (h : O) :
    radicalNorm A = N[A] ∧ radicalNorm B = N[B] ∧
    dualRadialArgument K A B h = K * N[Ideal.span {h}] / (N[A] * N[B]) ∧
    oppositeExcessPhase A B = 1 ∧
    fixedPairRoot A B =
      MixedCrossSeparation.quadraticRayPair
        (residue (primaryGenerator A)) (residue (primaryGenerator B)) *
        (gaussAmplitude false A * star (gaussAmplitude true B)) := by
  have hRA := ideal_radical_eq_of_squarefree A hA hAsq
  have hRB := ideal_radical_eq_of_squarefree B hB hBsq
  have hNA : radicalNorm A = N[A] := by rw [radicalNorm, hRA]
  have hNB : radicalNorm B = N[B] := by rw [radicalNorm, hRB]
  refine ⟨hNA, hNB, by rw [dualRadialArgument, hNA, hNB]; rfl, ?_, ?_⟩
  · rw [oppositeExcessPhase, radical_excess_eq_one_of_squarefree A hA hAsq,
      radical_excess_eq_one_of_squarefree B hB hBsq]
    simp only [map_one, star_one, mul_one]
  · have hAf : SixthPowerFree A := by
      intro D hD
      exact hAsq D (by simpa only [pow_two] using (pow_dvd_pow D (by decide : (2 : ℕ) ≤ 6)).trans hD)
    have hBf : SixthPowerFree B := by
      intro D hD
      exact hBsq D (by simpa only [pow_two] using (pow_dvd_pow D (by decide : (2 : ℕ) ≤ 6)).trans hD)
    rw [fixedPairRoot, primaryRadical_eq_primaryGenerator A hA, hRA,
      primaryRadical_eq_primaryGenerator B hB, hRB]
    simp only [gaussAmplitude, hAf, hBf, ite_true, Bool.false_eq_true, ite_false, mul_one, star_mul,
      star_star]
    ring

theorem norm_common_source_factor_le_one (S : Finset Id) (Ψ : O →* ℂ)
    (hΨ : ∀ x, ‖Ψ x‖ ≤ 1) (m f : O) (G : Id) (hG : Supported G) (hGsq : Squarefree G) :
    ‖commonSourceFactor S Ψ m f G‖ ≤ 1 := by
  rw [commonSourceFactor, columnWeight, norm_mul,
    norm_squarefreeGaussCoefficient_of_admissible ⟨hG.1, hGsq, hG.2⟩, one_mul]
  exact rowTwist_norm Ψ hΨ _ _ _ _

def reducedDualCoefficient (S : Finset Id) (Ψ : O →* ℂ) (m shift h : O)
    (W : ℝ → ℂ) (X : ℝ) (right : Bool) (A : Id) : ℂ :=
  (moebius A : ℂ) * fixedGValue (residue (primaryGenerator A)) *
    (if right then star (idealRowHom (-1) A) else 1) *
    Ψ (primaryGenerator A) * coprimalityMask (m * excludedGenerator S) (primaryGenerator A) *
    star (idealRowHom (shift * h) A) * W (N[A] / X)

/-- Each actual Poisson frequency coefficient is a product of two
reduced column coefficients, coupled only by the fixed finite ray sign. -/
theorem squarefree_dual_pair_factor (S : Finset Id) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (X : ℝ) (G A B : Id) (hG : Supported G) (hA : Supported A)
    (hB : Supported B) (hGsq : Squarefree G) (hAsq : Squarefree A) (hBsq : Squarefree B)
    (hGA : Squarefree (G * A)) (hGB : Squarefree (G * B))
    (hGcA : IsCoprime G A) (hGcB : IsCoprime G B)
    (e q h : O) (hsplit : primaryGenerator G = e * q) :
    let coeff := outsideCoefficient S Ψ m f W X
    let cf := commonSourceFactor S Ψ m f G
    let step := f ^ 2 * e * q ^ 2
    (coeff (G * A) * star (coeff (G * B))) *
      (idealRowHom e A * star (idealRowHom e B)) *
      (fixedPairRoot A B * oppositeExcessPhase A B) *
      (star (idealRowHom h A) * idealRowHom h B) =
        (cf * star cf) *
          MixedCrossSeparation.quadraticRayPair
            (residue (primaryGenerator A)) (residue (primaryGenerator B)) *
          (reducedDualCoefficient S Ψ m step h W (X / N[G]) false A *
            star (reducedDualCoefficient S Ψ m step h W (X / N[G]) true B)) := by
  dsimp only
  let coeff := outsideCoefficient S Ψ m f W X
  let cf := commonSourceFactor S Ψ m f G
  let ray := MixedCrossSeparation.quadraticRayPair
    (residue (primaryGenerator A)) (residue (primaryGenerator B))
  let step := f ^ 2 * e * q ^ 2
  let term (right : Bool) (I : Id) :=
    coeff (G * I) * gaussAmplitude right I * idealRowHom e I * star (idealRowHom h I)
  have hL : term false A = cf * reducedDualCoefficient S Ψ m step h W (X / N[G]) false A :=
    outside_column_dual_phase S Ψ m f W X G A hG hA hGsq hAsq hGA hGcA e q h hsplit false
  have hR : term true B = cf * reducedDualCoefficient S Ψ m step h W (X / N[G]) true B :=
    outside_column_dual_phase S Ψ m f W X G B hG hB hGsq hBsq hGB hGcB e q h hsplit true
  have hgeo := squarefree_dual_geometry A B hA hB hAsq hBsq 1 h
  change (coeff (G * A) * star (coeff (G * B))) *
      (idealRowHom e A * star (idealRowHom e B)) *
      (fixedPairRoot A B * oppositeExcessPhase A B) *
      (star (idealRowHom h A) * idealRowHom h B) =
    (cf * star cf) * ray *
      (reducedDualCoefficient S Ψ m step h W (X / N[G]) false A *
        star (reducedDualCoefficient S Ψ m step h W (X / N[G]) true B))
  calc
    _ = ray * (term false A * star (term true B)) := by
      rw [hgeo.2.2.2.1, hgeo.2.2.2.2, mul_one]
      simp only [term, ray, star_mul, star_star]
      ring
    _ = _ := by rw [hL, hR, star_mul]; ring

end

end GoldbachActualFarGramShift

#print axioms GoldbachActualFarGramShift.combined_dual_shift
#print axioms GoldbachActualFarGramShift.outside_coefficient_common_factor
#print axioms GoldbachActualFarGramShift.outside_column_dual_phase
#print axioms GoldbachActualFarGramShift.squarefree_dual_geometry
#print axioms GoldbachActualFarGramShift.squarefree_dual_pair_factor
