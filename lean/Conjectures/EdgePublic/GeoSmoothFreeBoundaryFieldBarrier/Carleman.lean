import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Carleman

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- 1D Fourier lower bound on `S¹ = ℝ / 2πℤ`: for any `2π`-periodic `C²` real function `g`
    and any half-integer `τ = n + 1/2` (`n : ℕ`),
    `∫_0^{2π} (g''(θ) + τ² g(θ))² dθ ≥ (1/4) ∫_0^{2π} (τ² g(θ)² + g'(θ)²) dθ`. -/
lemma circle_spectral_bound (n : ℕ) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_cd : ContDiff ℝ 2 g) :
    let τ : ℝ := (n : ℝ) + 1 / 2
    (1 / 4 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (τ ^ 2 * g θ ^ 2 + deriv g θ ^ 2)) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (deriv g) θ + τ ^ 2 * g θ) ^ 2 := by
  intro τ
  set T : ℝ := 2 * Real.pi
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hg1_cd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg_cd).2.2
  have hg2_cont : Continuous (deriv (deriv g)) :=
    (contDiff_one_iff_deriv.mp hg1_cd).2
  have hg1_per : Function.Periodic (deriv g) T := fun θ => by
    have h1 : HasDerivAt (fun x => g (x + T)) (deriv g (θ + T)) θ := by
      have := (hg_cd.differentiable (by norm_num) (θ + T)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).add_const T)
      simpa only [Function.comp_def, id_eq, mul_one] using this
    have h2 : (fun x => g (x + T)) = g := funext hg_per
    rw [h2] at h1
    exact h1.deriv.symm
  have hg2_per : Function.Periodic (deriv (deriv g)) T := fun θ => by
    have h1 : HasDerivAt (fun x => deriv g (x + T)) (deriv (deriv g) (θ + T)) θ := by
      have := (hg1_cd.differentiable one_ne_zero (θ + T)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).add_const T)
      simpa only [Function.comp_def, id_eq, mul_one] using this
    have h2 : (fun x => deriv g (x + T)) = deriv g := funext hg1_per
    rw [h2] at h1
    exact h1.deriv.symm
  -- Lift to `AddCircle T` (values in `ℂ`)
  let G0 : ℝ → ℂ := fun θ => ((g θ : ℝ) : ℂ)
  let G1 : ℝ → ℂ := fun θ => ((deriv g θ : ℝ) : ℂ)
  let G2 : ℝ → ℂ := fun θ => ((deriv (deriv g) θ : ℝ) : ℂ)
  let GLf : ℝ → ℂ := fun θ => ((deriv (deriv g) θ + τ ^ 2 * g θ : ℝ) : ℂ)
  have hG0_per : Function.Periodic G0 T := fun θ => by dsimp [G0]; rw [hg_per θ]
  have hG1_per : Function.Periodic G1 T := fun θ => by dsimp [G1]; rw [hg1_per θ]
  have hG2_per : Function.Periodic G2 T := fun θ => by dsimp [G2]; rw [hg2_per θ]
  have hGLf_per : Function.Periodic GLf T := fun θ => by dsimp [GLf]; rw [hg2_per θ, hg_per θ]
  let f0 : C(AddCircle T, ℂ) := ⟨hG0_per.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg_cd.continuous)⟩
  let f1 : C(AddCircle T, ℂ) := ⟨hG1_per.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg1_cd.continuous)⟩
  let f2 : C(AddCircle T, ℂ) := ⟨hG2_per.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg2_cont)⟩
  let fL : C(AddCircle T, ℂ) := ⟨hGLf_per.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp (hg2_cont.add (continuous_const.mul hg_cd.continuous)))⟩
  -- Fourier coefficient integration by parts: `c_j(f') = (I * j) * c_j(f)`
  have hfc_ibp : ∀ (F F' : AddCircle T → ℂ) (u u' : ℝ → ℝ)
      (hF : ∀ x : ℝ, F (x : AddCircle T) = (u x : ℂ))
      (hF' : ∀ x : ℝ, F' (x : AddCircle T) = (u' x : ℂ))
      (hu_per : Function.Periodic u T)
      (hu_d : ∀ θ, HasDerivAt u (u' θ) θ) (hu'_c : Continuous u') (j : ℤ),
      fourierCoeff F' j = (Complex.I * (j : ℂ)) * fourierCoeff F j := by
    intro F F' u u' hF hF' hu_per hu_d hu'_c j
    rw [fourierCoeff_eq_intervalIntegral F' j 0, fourierCoeff_eq_intervalIntegral F j 0]
    simp only [zero_add, hF, hF']
    have hderiv_e : ∀ x : ℝ, HasDerivAt (fun y : ℝ => fourier (-j) (y : AddCircle T))
        (-(Complex.I * (j : ℂ)) * fourier (-j) (x : AddCircle T)) x := fun x => by
      have h := hasDerivAt_fourier T (-j) x
      have hc : (2 * ↑Real.pi * Complex.I * ↑(-j) / ↑T : ℂ) = -(Complex.I * (j : ℂ)) := by
        dsimp [T]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
      rwa [hc] at h
    have hderiv_u : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (u y : ℂ)) (u' x : ℂ) x := fun x =>
      (hu_d x).ofReal_comp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => fourier (-j) (x : AddCircle T))
      (v := fun x : ℝ => (u x : ℂ))
      (u' := fun x : ℝ => -(Complex.I * (j : ℂ)) * fourier (-j) (x : AddCircle T))
      (v' := fun x : ℝ => (u' x : ℂ))
      (fun x _ => hderiv_e x)
      (fun x _ => hderiv_u x)
      ((continuous_const.mul ((fourier (-j)).continuous.comp continuous_quotient_mk')).intervalIntegrable 0 T)
      ((Complex.continuous_ofReal.comp hu'_c).intervalIntegrable 0 T)
    have hbdy : fourier (-j) ((T : ℝ) : AddCircle T) * (u T : ℂ) -
        fourier (-j) ((0 : ℝ) : AddCircle T) * (u 0 : ℂ) = 0 := by
      have h1 : ((T : ℝ) : AddCircle T) = ((0 : ℝ) : AddCircle T) := by
        exact AddCircle.coe_period T
      have h2 : u T = u 0 := by simpa using hu_per 0
      rw [h1, h2, sub_self]
    rw [hbdy, zero_sub] at hibp
    have hsimp : ∫ x in (0 : ℝ)..T, (-(Complex.I * (j : ℂ)) * fourier (-j) (x : AddCircle T)) * (u x : ℂ) =
        -(Complex.I * (j : ℂ)) * ∫ x in (0 : ℝ)..T, fourier (-j) (x : AddCircle T) * (u x : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
    rw [hsimp] at hibp
    simp only [smul_eq_mul, Complex.real_smul]
    rw [hibp]; ring
  have hc1 : ∀ j : ℤ, fourierCoeff f1 j = (Complex.I * (j : ℂ)) * fourierCoeff f0 j := fun j =>
    hfc_ibp f0 f1 g (deriv g) (fun _ => rfl) (fun _ => rfl) hg_per
      (fun θ => (hg_cd.differentiable (by norm_num) θ).hasDerivAt) hg1_cd.continuous j
  have hcL : ∀ j : ℤ, fourierCoeff fL j = (((τ ^ 2 - (j : ℝ) ^ 2 : ℝ) : ℂ)) * fourierCoeff f0 j := fun j => by
    have hc2 : fourierCoeff f2 j = (Complex.I * (j : ℂ)) * fourierCoeff f1 j :=
      hfc_ibp f1 f2 (deriv g) (deriv (deriv g)) (fun _ => rfl) (fun _ => rfl) hg1_per
        (fun θ => (hg1_cd.differentiable one_ne_zero θ).hasDerivAt) hg2_cont j
    have hc_lin : fourierCoeff fL j = fourierCoeff f2 j + (τ ^ 2 : ℂ) * fourierCoeff f0 j := by
      rw [fourierCoeff_eq_intervalIntegral fL j 0, fourierCoeff_eq_intervalIntegral f2 j 0,
        fourierCoeff_eq_intervalIntegral f0 j 0]
      simp only [zero_add, smul_eq_mul, Complex.real_smul]
      have hfL_val : ∀ x : ℝ, fL (x : AddCircle T) = ((deriv (deriv g) x + τ ^ 2 * g x : ℝ) : ℂ) := fun _ => rfl
      have hf2_val : ∀ x : ℝ, f2 (x : AddCircle T) = ((deriv (deriv g) x : ℝ) : ℂ) := fun _ => rfl
      have hf0_val : ∀ x : ℝ, f0 (x : AddCircle T) = ((g x : ℝ) : ℂ) := fun _ => rfl
      simp_rw [hfL_val, hf2_val, hf0_val]
      have hadd : ∫ x in (0 : ℝ)..T, fourier (-j) (x : AddCircle T) * ((deriv (deriv g) x + τ ^ 2 * g x : ℝ) : ℂ) =
          (∫ x in (0 : ℝ)..T, fourier (-j) (x : AddCircle T) * ((deriv (deriv g) x : ℝ) : ℂ)) +
          (τ ^ 2 : ℂ) * ∫ x in (0 : ℝ)..T, fourier (-j) (x : AddCircle T) * ((g x : ℝ) : ℂ) := by
        have hi1 : IntervalIntegrable (fun x : ℝ => fourier (-j) (x : AddCircle T) * ((deriv (deriv g) x : ℝ) : ℂ)) volume 0 T :=
          (((fourier (-j)).continuous.comp continuous_quotient_mk').mul (Complex.continuous_ofReal.comp hg2_cont)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun x : ℝ => (τ ^ 2 : ℂ) * (fourier (-j) (x : AddCircle T) * ((g x : ℝ) : ℂ))) volume 0 T :=
          (continuous_const.mul (((fourier (-j)).continuous.comp continuous_quotient_mk').mul (Complex.continuous_ofReal.comp hg_cd.continuous))).intervalIntegrable 0 T
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        congr 1; ext x; push_cast; ring
      rw [hadd]; ring
    rw [hc_lin, hc2, hc1 j]
    push_cast
    rw [show Complex.I * (j : ℂ) * (Complex.I * (j : ℂ) * fourierCoeff f0 j) =
      Complex.I ^ 2 * (j : ℂ) ^ 2 * fourierCoeff f0 j by ring, Complex.I_sq]
    ring
  -- Parseval on `f0`, `f1`, `fL`
  have hparseval : ∀ (f : C(AddCircle T, ℂ)) (u : ℝ → ℝ) (hfu : ∀ x : ℝ, f (x : AddCircle T) = ((u x : ℝ) : ℂ)),
      HasSum (fun j : ℤ => ‖fourierCoeff f j‖ ^ 2) ((1 / T) * ∫ θ in (0 : ℝ)..T, u θ ^ 2) := by
    intro f u hfu
    have hs := hasSum_sq_fourierCoeff (f.toLp 2 AddCircle.haarAddCircle ℂ)
    have hfc_eq : ∀ j : ℤ, fourierCoeff (↑↑(f.toLp 2 AddCircle.haarAddCircle ℂ) : AddCircle T → ℂ) j =
        fourierCoeff f j := fun j => by
      unfold fourierCoeff
      exact integral_congr_ae ((f.coeFn_toLp AddCircle.haarAddCircle).mono fun t ht => by
        dsimp only; rw [ht])
    have hint_eq : ∫ t : AddCircle T, ‖(↑↑(f.toLp 2 AddCircle.haarAddCircle ℂ) : AddCircle T → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle =
        (1 / T) * ∫ θ in (0 : ℝ)..T, u θ ^ 2 := by
      have hc1 : ∫ t : AddCircle T, ‖(↑↑(f.toLp 2 AddCircle.haarAddCircle ℂ) : AddCircle T → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle =
          ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
        integral_congr_ae ((f.coeFn_toLp AddCircle.haarAddCircle).mono fun t ht => by
          dsimp only; rw [ht])
      rw [hc1, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0]
      simp only [zero_add, smul_eq_mul, one_div]
      refine congrArg (T⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ => ?_)
      rw [hfu θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [hfc_eq, hint_eq] using hs
  have hs0 := hparseval f0 g (fun _ => rfl)
  have hs1 := hparseval f1 (deriv g) (fun _ => rfl)
  have hsL := hparseval fL (fun θ => deriv (deriv g) θ + τ ^ 2 * g θ) (fun _ => rfl)
  -- Pointwise spectral gap: for `τ = n + 1/2` and every `j : ℤ`, `(1/4)(τ² + j²) ≤ (τ² - j²)²`
  have hgap : ∀ j : ℤ, (1 / 4 : ℝ) * (τ ^ 2 * ‖fourierCoeff f0 j‖ ^ 2 + ‖fourierCoeff f1 j‖ ^ 2) ≤
      ‖fourierCoeff fL j‖ ^ 2 := by
    intro j
    rw [hc1 j, hcL j, norm_mul, norm_mul, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    have h1 : (1 / 4 : ℝ) * (τ ^ 2 + (j : ℝ) ^ 2) ≤ (τ ^ 2 - (j : ℝ) ^ 2) ^ 2 := by
      have hhalf : (1 / 2 : ℝ) ≤ abs (τ - |(j : ℝ)|) := by
        have hm : ∃ m : ℤ, τ - |(j : ℝ)| = (m : ℝ) + 1 / 2 := by
          refine ⟨(n : ℤ) - |j|, ?_⟩
          dsimp [τ]; push_cast; ring
        obtain ⟨m, hm⟩ := hm
        rw [hm]
        rcases le_or_gt 0 m with hm0 | hm0
        · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hm0)
          rw [abs_of_neg (by linarith)]; linarith
      have hsq_half : (1 / 4 : ℝ) ≤ (τ - |(j : ℝ)|) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (τ - |(j : ℝ)|)]) hhalf
        rw [sq_abs] at this; linarith
      have hplus : τ ^ 2 + (j : ℝ) ^ 2 ≤ (τ + |(j : ℝ)|) ^ 2 := by
        have hτ : 0 ≤ τ := by dsimp [τ]; positivity
        have hj : 0 ≤ |(j : ℝ)| := abs_nonneg _
        nlinarith [sq_abs (j : ℝ)]
      have hfac : (τ ^ 2 - (j : ℝ) ^ 2) ^ 2 = (τ - |(j : ℝ)|) ^ 2 * (τ + |(j : ℝ)|) ^ 2 := by
        rw [← sq_abs (j : ℝ)]; ring
      rw [hfac]
      nlinarith [hsq_half, hplus, sq_nonneg (τ - |(j : ℝ)|), sq_nonneg (τ + |(j : ℝ)|)]
    have h_abs : (|(j : ℝ)|) ^ 2 = (j : ℝ) ^ 2 := sq_abs _
    rw [sq_abs (τ ^ 2 - (j : ℝ) ^ 2)]
    nlinarith [sq_nonneg ‖fourierCoeff f0 j‖, h_abs]
  have hsum_lhs : HasSum (fun j : ℤ => (1 / 4 : ℝ) * (τ ^ 2 * ‖fourierCoeff f0 j‖ ^ 2 + ‖fourierCoeff f1 j‖ ^ 2))
      ((1 / 4 : ℝ) * ((1 / T) * ∫ θ in (0 : ℝ)..T, (τ ^ 2 * g θ ^ 2 + deriv g θ ^ 2))) := by
    have hs := ((hs0.mul_left (τ ^ 2)).add hs1).mul_left (1 / 4 : ℝ)
    have heq : (1 / 4 : ℝ) * (τ ^ 2 * ((1 / T) * ∫ θ in (0 : ℝ)..T, g θ ^ 2) +
        (1 / T) * ∫ θ in (0 : ℝ)..T, deriv g θ ^ 2) =
        (1 / 4 : ℝ) * ((1 / T) * ∫ θ in (0 : ℝ)..T, (τ ^ 2 * g θ ^ 2 + deriv g θ ^ 2)) := by
      have hadd := intervalIntegral.integral_add (μ := (volume : Measure ℝ))
        ((continuous_const (y := τ ^ 2) |>.mul (hg_cd.continuous.pow 2)).intervalIntegrable 0 T)
        ((hg1_cd.continuous.pow 2).intervalIntegrable 0 T)
      have hcm := intervalIntegral.integral_const_mul (μ := (volume : Measure ℝ)) (τ ^ 2) (fun θ => g θ ^ 2) (a := 0) (b := T)
      rw [show ∫ θ in (0 : ℝ)..T, (τ ^ 2 * g θ ^ 2 + deriv g θ ^ 2) =
          (∫ θ in (0 : ℝ)..T, τ ^ 2 * g θ ^ 2) + ∫ θ in (0 : ℝ)..T, deriv g θ ^ 2 from hadd, hcm]
      ring
    rwa [heq] at hs
  have hle := hsum_lhs.tsum_eq ▸ hsL.tsum_eq ▸ hsum_lhs.summable.tsum_le_tsum hgap hsL.summable
  have hT_inv : 0 < 1 / T := by positivity
  have h1 : (1 / T) * ((1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..T, (τ ^ 2 * g θ ^ 2 + deriv g θ ^ 2)) ≤
      (1 / T) * ∫ θ in (0 : ℝ)..T, (deriv (deriv g) θ + τ ^ 2 * g θ) ^ 2 := by
    linarith [hle]
  exact le_of_mul_le_mul_left h1 hT_inv

end Carleman
end GeoFreeBdy
