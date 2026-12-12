import GbSexticBandKernel

open scoped BigOperators Classical SchwartzMap
open OAI.ActualEisensteinCubic (O eisEmbedding_norm_sq_eq_absNorm_span)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.DisjointSexticGauss
open OAI.ConcreteTraceCRT (eisEmbedding)
open OAI.EisensteinSchwartzPoisson (paperRadialFourier paperRadialFourier_lattice_tail
  paperRadialFourier_lattice_summable_norm)
open GoldbachSexticLatticeBands (dyadicEquiv dyadicRows rowNorm)

namespace GoldbachSexticBandKernel

private theorem unitIdeal_supported : Supported (⊤ : Ideal O) := by
  rw [← Ideal.one_eq_top]
  refine ⟨one_ne_zero, ?_⟩
  intro P hP
  simp only [UniqueFactorizationMonoid.normalizedFactors_one, Multiset.notMem_zero] at hP

private theorem unitIdeal_sixthPowerFree : SixthPowerFree (⊤ : Ideal O) := by
  refine sixthPowerFree_of_factor_counts _ unitIdeal_supported.1 ?_
  intro P
  simp [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]

private theorem unitIdeal_radicalNorm : radicalNorm (⊤ : Ideal O) = 1 := by
  rw [radicalNorm, Ideal.radical_top, Ideal.absNorm_top, Nat.cast_one]

theorem exists_unit_band_abs_sum_le (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      Summable (fun j => ‖bandKernel W X j ⊤ ⊤‖) ∧
      (∑' j, ‖bandKernel W X j ⊤ ⊤‖) ≤ C * X := by
  obtain ⟨s, C, hC, ht⟩ := paperRadialFourier_lattice_tail 0
  refine ⟨C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W + 1, by positivity, ?_⟩
  intro X hX
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let F (h : O) := ‖paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2)‖
  have hF : Summable F := paperRadialFourier_lattice_summable_norm W X hX0
  let G : (Σ j : ℕ, dyadicRows j) → ℝ := fun z => F z.2.val
  have hG : Summable G :=
    (dyadicEquiv.symm.summable_iff (f := fun z : {z : O // z ≠ 0} => F z.val)).mpr
      (hF.subtype (fun z => z ≠ 0))
  have hbands : Summable (fun j => ∑ h ∈ dyadicRows j, F h) := by
    simpa only [G, tsum_fintype, Finset.sum_coe_sort] using hG.sigma' (fun _ => Summable.of_finite)
  have hpartition : (∑' j, ∑ h ∈ dyadicRows j, F h) = ∑' z : {z : O // z ≠ 0}, F z.val := by
    calc
      _ = ∑' j, ∑' z : dyadicRows j, F z.val := by
        simp only [tsum_fintype, Finset.sum_coe_sort]
      _ = ∑' z, G z := (hG.tsum_sigma' (fun _ => Summable.of_finite)).symm
      _ = _ := (dyadicEquiv.tsum_eq G).symm
  let e (z : {z : O // z ≠ 0}) : {z : O // 0 ≤ X * ‖eisEmbedding z‖ ^ 2} :=
    ⟨z.val, mul_nonneg hX0.le (sq_nonneg _)⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {z : O // 0 ≤ X * ‖eisEmbedding z‖ ^ 2} => z.val) h
  have htail : (∑' z : {z : O // z ≠ 0}, F z.val) ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
    calc
      _ ≤ ∑' z : {z : O // 0 ≤ X * ‖eisEmbedding z‖ ^ 2}, F z.val :=
        (hF.subtype (fun z => z ≠ 0)).tsum_le_tsum_of_inj e he
          (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (hF.subtype _)
      _ ≤ _ := by simpa [F, min_eq_left hX] using ht W X 0 hX0 le_rfl
  have hroot : ‖crossedPairRoot (⊤ : Ideal O) ⊤‖ ≤ 1 :=
    crossedPairRoot_norm_le_one _ _ unitIdeal_supported unitIdeal_supported
      unitIdeal_sixthPowerFree unitIdeal_sixthPowerFree
  have hterm (j : ℕ) : ‖bandKernel W X j ⊤ ⊤‖ ≤ X * ∑ h ∈ dyadicRows j, F h := by
    have hb := norm_crossedDualBand_le (⊤ : Ideal O) ⊤ W X j
    simp only [dualRadialArgument, unitIdeal_radicalNorm, one_mul, div_one, rowNorm,
      ← eisEmbedding_norm_sq_eq_absNorm_span] at hb
    simp only [bandKernel, unitIdeal_radicalNorm, Real.sqrt_one, one_mul, Complex.ofReal_one,
      div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0.le]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hroot).trans hb) hX0.le
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hbands.mul_left X)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' j, X * ∑ h ∈ dyadicRows j, F h := hs.tsum_le_tsum hterm (hbands.mul_left X)
    _ = X * ∑' z : {z : O // z ≠ 0}, F z.val := by rw [tsum_mul_left, hpartition]
    _ ≤ X * (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) := mul_le_mul_of_nonneg_left htail hX0.le
    _ ≤ _ := by rw [mul_comm]; gcongr; linarith

theorem exists_unit_band_weighted_abs_sum_le (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X → ∀ (cols : Finset (Ideal O)) (a : Ideal O → ℂ),
      (∑' j, ‖if (⊤ : Ideal O) ∈ cols then
        (a ⊤ * star (a ⊤)) * bandKernel W X j ⊤ ⊤ else 0‖) ≤
        C * X * ∑ A ∈ cols, ‖a A‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_unit_band_abs_sum_le W
  refine ⟨C, hC, ?_⟩
  intro X hX cols a
  have hCX : 0 ≤ C * X := mul_nonneg hC.le (zero_le_one.trans hX)
  by_cases htop : (⊤ : Ideal O) ∈ cols
  · simp only [ite_eq_left htop, norm_mul, norm_star, ← pow_two, tsum_mul_left]
    calc
      _ ≤ ‖a ⊤‖ ^ 2 * (C * X) := mul_le_mul_of_nonneg_left (hbound X hX).2 (sq_nonneg _)
      _ = C * X * ‖a ⊤‖ ^ 2 := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun A => ‖a A‖ ^ 2) (fun _ _ => sq_nonneg _) htop) hCX
  · simp only [ite_eq_right htop, norm_zero, tsum_zero]
    exact mul_nonneg hCX (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end GoldbachSexticBandKernel

#print axioms GoldbachSexticBandKernel.exists_unit_band_abs_sum_le
#print axioms GoldbachSexticBandKernel.exists_unit_band_weighted_abs_sum_le
