import GbProjectedRayNormColumns

namespace GoldbachExactFiniteProjectedKernel

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase OAI.CompletedHeight
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator norm_at_least_one)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open OAI.ConcretePrimeRowBridge (mem_outsideIdealsUpTo)
open OAI.IdealMobiusDivisorSum (primeSupport idealDivisors mem_idealDivisors)
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open OAI.FourierBridge
open GoldbachSexticDirectDetector GoldbachActualLargeGcdRegroup GoldbachProjectedLargeDualBand
open GoldbachProjectedCommonDivisor GoldbachProjectedRayNormColumns GoldbachPoissonColumnWindowNormalization
open GoldbachFiniteRayPairProjection GoldbachPoissonTwoColumnSeparation MeasureTheory
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem mem_divisor_pool_outside_squarefree {S : Finset Id} {cap : ℕ} {b Y : ℝ} {Q : Id}
    (hQ : Q ∈ divisorPool (outsideColumns S cap b Y)) : Q ∈ outsideSquarefreeIdeals S cap := by
  obtain ⟨A, hA, hQA⟩ := Finset.mem_biUnion.mp hQ
  have hs := Finset.mem_filter.mp (Finset.mem_filter.mp hA).1
  obtain ⟨hAO, hAs⟩ := hs
  have hQA' := (mem_idealDivisors hAs.ne_zero).mp hQA
  have hSQ := hAs.squarefree_of_dvd hQA'
  have hd : Q.absNorm ∣ A.absNorm := map_dvd Ideal.absNorm hQA'
  obtain ⟨hA1, hA2, hA3⟩ := mem_outsideIdealsUpTo.mp hAO
  have hQ1 : 0 < Q.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hSQ.ne_zero)
  exact Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr
    ⟨hQ1, (Nat.le_of_dvd hA1 hd).trans hA2, fun I hI hd' => hA3 I hI (hd'.trans hQA')⟩, hSQ⟩

noncomputable def reducedRayColumn {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ) (W : ℝ → ℂ)
    (θ Y : ℝ) (P : ProjectedProfile) (d : O) (r : Coord) (Q : Id) : ℂ :=
  if hQ : Q = 0 then 0 else
    ((moebius Q : ℂ) * star (χ Q.absNorm) * star (idealRowHom (P.shift * d) Q)) *
      projectedColumn χ cap (reciprocalSqrtWindow W) θ (Y / N[Q]) (removeCommon hQ (rayProject P r)) d

set_option maxHeartbeats 1500000 in
/-- A finite squarefree pair with the reciprocal radial kernel is exactly an
integral of individual projected columns. No ray, unit or common-divisor mask
is discarded. Both profiles use the same set of original allowed ideals. -/
theorem finite_dual_kernel_eq_projected_columns {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W₁ W₂ : ℝ → ℂ) (a b Y R : ℝ) (ha : 0 < a) (hY : 0 < Y)
    (hBY : 1 ≤ b * Y) (hcap : b * Y ≤ cap) (hs₁ : Function.support W₁ ⊆ Set.Icc a b)
    (hs₂ : Function.support W₂ ⊆ Set.Icc a b) (hUnit : W₁ (1 / Y) = 0)
    (P₁ P₂ : ProjectedProfile) (hMask : P₁.mask = P₂.mask) (d : O) (Q : Coord → Coord → ℂ)
    (Φ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (hSep : ∀ x y : ℝ, 0 < x → 0 < y → |Real.log x| ≤ max |Real.log a| |Real.log b| →
      |Real.log y| ≤ max |Real.log a| |Real.log b| →
      paperRadialFourier Φ (R / (x * y)) = ∫ θ : ℝ,
        (logPhase θ (-Real.log x) * logPhase θ (-Real.log y)) * ψ θ) :
      let T := outsideColumns (primeSupport P₁.mask ∪ reflectionExcludedPrimes q) cap b Y
      (∑ p ∈ (T ×ˢ T).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2),
        Q (residue (primaryGenerator p.1)) (residue (primaryGenerator p.2)) *
          ((projectTerm χ W₁ 0 Y P₁ d p.1 / (Real.sqrt N[p.1] : ℂ)) *
            star (projectTerm χ W₂ 0 Y P₂ d p.2 / (Real.sqrt N[p.2] : ℂ))) *
          paperRadialFourier Φ (R / ((N[p.1] / Y) * (N[p.2] / Y)))) =
        (Y : ℂ)⁻¹ * ∫ θ : ℝ,
          (∑ r : Coord, ∑ s : Coord, Q r s * ∑ D ∈ divisorPool T, (moebius D : ℂ) *
            (reducedRayColumn χ cap W₁ (-θ) Y P₁ d r D *
              star (reducedRayColumn χ cap W₂ θ Y P₂ d s D))) * ψ θ := by
  let S := primeSupport P₁.mask ∪ reflectionExcludedPrimes q
  let T := outsideColumns S cap b Y
  let pL (I : Id) := projectTerm χ W₁ 0 Y P₁ d I / (Real.sqrt N[I] : ℂ)
  let pR (I : Id) := projectTerm χ W₂ 0 Y P₂ d I / (Real.sqrt N[I] : ℂ)
  let ray (I : Id) := residue (primaryGenerator I)
  let x (I : Id) := -Real.log (N[I] / Y)
  let K (I B : Id) : ℂ := ∫ θ : ℝ, (logPhase θ (x I) * logPhase θ (x B)) * ψ θ
  let Z := (Real.sqrt Y : ℂ)⁻¹
  have hZ : Z * star Z = (Y : ℂ)⁻¹ := by
    change (↑(Real.sqrt Y) : ℂ)⁻¹ * conj ((↑(Real.sqrt Y) : ℂ)⁻¹) = (Y : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hY.le]
  have hT (I : Id) (hI : I ∈ T) : I ≠ 0 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2.ne_zero
  have hOne : pL 1 * star (pR 1) = 0 := by
    have hW : normTwistedSource W₁ 0 (N[(1 : Id)] / Y) = 0 := by
      rw [map_one, Nat.cast_one]
      simp only [normTwistedSource, hUnit, mul_zero]
    simp only [pL, projectTerm, hW, mul_zero, zero_div, zero_mul]
  have hSame : outsideColumns (primeSupport P₂.mask ∪ reflectionExcludedPrimes q) cap b Y = T := by
    simp only [← hMask, T, S]
  have hL (r : Coord) (D : Id) (hD : D ∈ divisorPool T) (θ : ℝ) :
      (∑ I ∈ T.filter (fun I => D ∣ I), if ray I = r then pL I * logPhase θ (x I) else 0) =
        Z * reducedRayColumn χ cap W₁ (-θ) Y P₁ d r D := by
    have hDo := mem_divisor_pool_outside_squarefree hD
    have hD0 := (Finset.mem_filter.mp hDo).2.ne_zero
    rw [reducedRayColumn, dite_eq_right hD0, ← mul_assoc]
    exact normalized_ray_restricted_column_eq χ cap W₁ θ b Y hY hBY hcap (hs₁.trans Set.Icc_subset_Iic_self)
      P₁ r d D hDo
  have hR' (s : Coord) (D : Id) (hD : D ∈ divisorPool T) (θ : ℝ) :
      (∑ I ∈ T.filter (fun I => D ∣ I), if ray I = s then pR I * logPhase (-θ) (x I) else 0) =
        Z * reducedRayColumn χ cap W₂ θ Y P₂ d s D := by
    have hDo := mem_divisor_pool_outside_squarefree (show D ∈ divisorPool T from hD)
    have hDo' : D ∈ outsideSquarefreeIdeals (primeSupport P₂.mask ∪ reflectionExcludedPrimes q) cap := by
      simpa only [← hMask] using hDo
    have hD0 := (Finset.mem_filter.mp hDo').2.ne_zero
    rw [reducedRayColumn, dite_eq_right hD0, ← mul_assoc]
    have hh := normalized_ray_restricted_column_eq χ cap W₂ (-θ) b Y hY hBY hcap (hs₂.trans Set.Icc_subset_Iic_self)
      P₂ s d D hDo'
    dsimp only at hh
    rw [hSame] at hh
    simpa only [neg_neg] using hh
  have hDif (I B : Id) (hI : I ∈ T) (hB : B ∈ T) :
      (pL I * star (pR B)) * paperRadialFourier Φ (R / ((N[I] / Y) * (N[B] / Y))) =
        (pL I * star (pR B)) * K I B := by
    by_cases hI0 : W₁ (N[I] / Y) = 0
    · simp only [pL, projectTerm, normTwistedSource, hI0, mul_zero, zero_div, zero_mul]
    by_cases hB0 : W₂ (N[B] / Y) = 0
    · simp only [pR, projectTerm, normTwistedSource, hB0, mul_zero, zero_div, star_zero, zero_mul]
    have hIN := div_pos (zero_lt_one.trans_le (norm_at_least_one _ (hT _ hI))) hY
    have hBN := div_pos (zero_lt_one.trans_le (norm_at_least_one _ (hT _ hB))) hY
    rw [hSep _ _ hIN hBN (supported_column_log_bound ha hs₁ hI0) (supported_column_log_bound ha hs₂ hB0)]
  let pairs := (T ×ˢ T).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2)
  have hPair (p : Id × Id) (hp : p ∈ pairs) :
      Q (ray p.1) (ray p.2) * (pL p.1 * star (pR p.2)) *
        paperRadialFourier Φ (R / ((N[p.1] / Y) * (N[p.2] / Y))) =
      Q (ray p.1) (ray p.2) * (pL p.1 * star (pR p.2)) * K p.1 p.2 := by
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    calc
      _ = Q (ray p.1) (ray p.2) * ((pL p.1 * star (pR p.2)) *
        paperRadialFourier Φ (R / ((N[p.1] / Y) * (N[p.2] / Y)))) := mul_assoc _ _ _
      _ = Q (ray p.1) (ray p.2) * ((pL p.1 * star (pR p.2)) * K p.1 p.2) :=
        congrArg (fun w : ℂ => Q (ray p.1) (ray p.2) * w) (hDif p.1 p.2 hA hB)
      _ = _ := (mul_assoc _ _ _).symm
  dsimp only
  change (∑ p ∈ pairs, Q (ray p.1) (ray p.2) * (pL p.1 * star (pR p.2)) *
    paperRadialFourier Φ (R / ((N[p.1] / Y) * (N[p.2] / Y)))) = _
  have firstEq : (∑ p ∈ pairs, Q (ray p.1) (ray p.2) * (pL p.1 * star (pR p.2)) *
      paperRadialFourier Φ (R / ((N[p.1] / Y) * (N[p.2] / Y)))) =
      ∑ p ∈ pairs, Q (ray p.1) (ray p.2) * (pL p.1 * star (pR p.2)) * K p.1 p.2 :=
    Finset.sum_congr rfl hPair
  have midEq := ray_pair_kernel_eq_integral_projection T T hT ray ray Q pL pR hOne x x ψ hψ K
    (fun _ _ _ _ _ _ => rfl)
  refine firstEq.trans (midEq.trans ?_)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  let A (r : Coord) (D : Id) :=
    ∑ I ∈ T.filter (fun I => D ∣ I),
      @ite ℂ (ray I = r) (Classical.propDecidable _) (pL I * logPhase θ (x I)) 0
  let B (s : Coord) (D : Id) :=
    ∑ I ∈ T.filter (fun I => D ∣ I),
      @ite ℂ (ray I = s) (Classical.propDecidable _) (pR I * logPhase (-θ) (x I)) 0
  let L := reducedRayColumn χ cap W₁ (-θ) Y P₁ d
  let R' := reducedRayColumn χ cap W₂ θ Y P₂ d
  let f (r s : Coord) (D : Id) := (moebius D : ℂ) * (L r D * star (R' s D))
  have hA (r : Coord) (D : Id) (hD : D ∈ divisorPool T) : A r D = Z * L r D := by
    refine Eq.trans ?_ (hL r D hD θ)
    apply Finset.sum_congr rfl
    intro I _
    congr 1
  have hB (s : Coord) (D : Id) (hD : D ∈ divisorPool T) : B s D = Z * R' s D := by
    refine Eq.trans ?_ (hR' s D hD θ)
    apply Finset.sum_congr rfl
    intro I _
    congr 1
  have hInner (r s : Coord) : (∑ D ∈ divisorPool T, (moebius D : ℂ) * (A r D * star (B s D))) =
      (Y : ℂ)⁻¹ * ∑ D ∈ divisorPool T, f r s D := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    rw [hA r D hD, hB s D hD, star_mul, ← hZ]
    change (moebius D : ℂ) * ((Z * L r D) * (star (R' s D) * star Z)) =
      (Z * star Z) * ((moebius D : ℂ) * (L r D * star (R' s D)))
    ring
  have hSum : (∑ r : Coord, ∑ s : Coord, Q r s * ∑ D ∈ divisorPool T,
      (moebius D : ℂ) * (A r D * star (B s D))) =
    (Y : ℂ)⁻¹ * ∑ r : Coord, ∑ s : Coord, Q r s * ∑ D ∈ divisorPool T, f r s D := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact (congrArg ((Q r s) * ·) (hInner r s)).trans (mul_left_comm _ _ _)
  refine (congrArg (fun z : ℂ => z * ψ θ) hSum).trans (mul_assoc _ _ _)

#print axioms finite_dual_kernel_eq_projected_columns

end GoldbachExactFiniteProjectedKernel
