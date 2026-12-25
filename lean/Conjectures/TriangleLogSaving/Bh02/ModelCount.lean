import Conjectures.TriangleLogSaving.Bh02.ZetaBounds
import Conjectures.TriangleLogSaving.Bh02.DirichletMean
import Conjectures.TriangleLogSaving.Bh02.EulerMaclaurin
import Conjectures.TriangleLogSaving.Bh02.RandomSelect
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerron

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

def invZeta (w : ℂ) : ℂ := if w = 1 then 0 else (riemannZeta w)⁻¹

lemma invZeta_eq_inv {w : ℂ} (hw : w ≠ 1) : invZeta w = (riemannZeta w)⁻¹ :=
  ite_eq_right hw

lemma invZeta_one : invZeta 1 = 0 := by simp [invZeta]

lemma invZeta_conj (w : ℂ) : invZeta (starRingEnd ℂ w) = starRingEnd ℂ (invZeta w) := by
  by_cases hw : w = 1
  · subst hw; simp [invZeta]
  · have hwc : starRingEnd ℂ w ≠ 1 := fun h => hw (by
      have := congrArg (starRingEnd ℂ) h; simpa using this)
    rw [invZeta_eq_inv hwc, invZeta_eq_inv hw, riemannZeta_conj, map_inv₀]

lemma invZeta_differentiableAt (hRH : RiemannHypothesis) {w : ℂ} (hw : 1 / 2 < w.re) :
    DifferentiableAt ℂ invZeta w := by
  by_cases h1 : w = 1
  · subst h1
    let g : ℂ → ℂ := fun z => if z = 1 then 1 else (z - 1) * riemannZeta z
    have hg_cont : ContinuousAt g 1 := by
      rw [continuousAt_iff_punctured_nhds]
      have h : Tendsto g (𝓝[≠] 1) (𝓝 (g 1)) := by
        simp only [g, ↓reduceIte]
        refine riemannZeta_residue_one.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (ite_eq_right hz).symm
      exact h
    have hne : g 1 ≠ 0 := by simp [g]
    have hev : (fun z => (z - 1) / g z) =ᶠ[𝓝 (1 : ℂ)] invZeta := by
      filter_upwards [hg_cont.eventually_ne hne] with z hgz
      by_cases hz : z = 1
      · subst hz; simp [invZeta]
      · simp only [g, ite_eq_right hz, invZeta_eq_inv hz] at hgz ⊢
        have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
        field_simp [hz1]
    have hg_lim : Tendsto (fun z : ℂ => (invZeta z - invZeta 1) / (z - 1)) (𝓝[≠] 1) (𝓝 1) := by
      have h1_ev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (invZeta z - invZeta 1) / (z - 1) = (g z)⁻¹ := by
        filter_upwards [self_mem_nhdsWithin, (hg_cont.eventually_ne hne).filter_mono nhdsWithin_le_nhds] with z hz hgz
        have hzne : z ≠ 1 := hz
        simp only [invZeta_one, sub_zero, invZeta_eq_inv hzne, g] at hgz ⊢
        rw [ite_eq_right hzne] at hgz ⊢
        rw [div_eq_mul_inv, ← mul_inv, mul_comm]
      have hlim : Tendsto (fun z : ℂ => (g z)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 ((g 1)⁻¹)) :=
        (hg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))).inv₀ hne
      simp only [g, ↓reduceIte, inv_one] at hlim
      exact hlim.congr' (h1_ev.mono fun _ h => h.symm)
    exact (hasDerivAt_iff_tendsto_slope.mpr (by
      refine hg_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      simp [slope_def_field]) : HasDerivAt invZeta 1 1).differentiableAt
  · have hnz : riemannZeta w ≠ 0 := LindelofRH.zeta_ne_zero_of_RH hRH hw h1
    have hdiff : DifferentiableAt ℂ (fun z => (riemannZeta z)⁻¹) w :=
      (differentiableAt_riemannZeta h1).inv hnz
    exact hdiff.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds h1] with z hz
      exact invZeta_eq_inv hz)

lemma invZeta_bound (hRH : RiemannHypothesis) {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, β - 1 / 2 + η ≤ s.re →
      ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C * (1 + |s.im|) ^ η := by
  obtain ⟨C1, hC1, hbd1⟩ := inv_zeta_le_rpow hRH hη0 hη1
  let B : Set ℂ := Metric.closedBall (β : ℂ) (1 / 4)
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_cont : ContinuousOn (fun s : ℂ => ‖invZeta (s + 1 - (β : ℂ))‖) B := by
    intro s hs
    have hre : 1 / 2 < (s + 1 - (β : ℂ)).re := by
      have := Complex.abs_re_le_norm (s - (β : ℂ))
      rw [Metric.mem_closedBall, dist_eq_norm] at hs
      have h1 := (abs_le.mp (this.trans hs)).1
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => invZeta (w + 1 - (β : ℂ))) s :=
      (invZeta_differentiableAt hRH hre).comp s ((differentiableAt_id.add_const (1 : ℂ)).sub_const (β : ℂ))
    exact hdiff.continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hB_compact.exists_bound_of_continuousOn hB_cont
  let C : ℝ := max C1 (max M 1)
  refine ⟨C, lt_of_lt_of_le one_pos ((le_max_right M 1).trans (le_max_right _ _)), fun s hs => ?_⟩
  have h1pow : 1 ≤ (1 + |s.im|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hη0.le
  by_cases hdist : 1 / 4 ≤ ‖s - (β : ℂ)‖
  · have hre : 1 / 2 + η ≤ (s + 1 - (β : ℂ)).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
    have him : (s + 1 - (β : ℂ)).im = s.im := by simp
    have hd : 1 / 4 ≤ ‖(s + 1 - (β : ℂ)) - 1‖ := by
      have : (s + 1 - (β : ℂ)) - 1 = s - (β : ℂ) := by ring
      rwa [this]
    have hw1 : s + 1 - (β : ℂ) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hd; linarith
    rw [invZeta_eq_inv hw1]
    calc ‖(riemannZeta (s + 1 - (β : ℂ)))⁻¹‖
        ≤ C1 * (1 + |(s + 1 - (β : ℂ)).im|) ^ η := hbd1 _ hre hd
      _ = C1 * (1 + |s.im|) ^ η := by rw [him]
      _ ≤ C * (1 + |s.im|) ^ η := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hdist
    have hmem : s ∈ B := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist.le
    have hMs := hM s hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hMs
    calc ‖invZeta (s + 1 - (β : ℂ))‖ ≤ M := hMs
      _ ≤ C := (le_max_left M 1).trans (le_max_right _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |s.im|) ^ η := mul_le_mul_of_nonneg_left h1pow (by positivity)

private lemma rect_inv_sub_one {σ₁ T : ℝ} (hσ₁ : σ₁ < 1) (hT : 0 < T) :
    (∫ x in σ₁..2, (((x : ℂ) - (T : ℂ) * I) - 1)⁻¹) -
      (∫ x in σ₁..2, (((x : ℂ) + (T : ℂ) * I) - 1)⁻¹) +
      I * (∫ y in (-T)..T, ((2 : ℂ) + (y : ℂ) * I - 1)⁻¹) -
      I * (∫ y in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - 1)⁻¹) =
    2 * (Real.pi : ℂ) * I := by
  have hvert : ∀ (a : ℝ), a ≠ 0 →
      (∫ y in (-T)..T, ((a : ℂ) + (y : ℂ) * I)⁻¹) =
      ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
    intro a ha
    let F : ℝ → ℂ := fun y =>
      (((1 / 2) * Real.log (a ^ 2 + y ^ 2) : ℝ) : ℂ) * (-I) +
        ((Real.arctan (y / a) : ℝ) : ℂ)
    have hF : ∀ y ∈ Set.uIcc (-T) T,
        HasDerivAt F ((a : ℂ) + (y : ℂ) * I)⁻¹ y := by
      intro y _
      have hpos : 0 < a ^ 2 + y ^ 2 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (a ^ 2 + t ^ 2))
          (y / (a ^ 2 + y ^ 2)) y := by
        have ha1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * y) y := by
          exact ((hasDerivAt_pow 2 y).const_add (a ^ 2)).congr_deriv (by ring)
        exact (((Real.hasDerivAt_log hpos.ne').comp y ha1).const_mul (1 / 2)).congr_deriv (by
          field_simp [hpos.ne'])
      have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + y ^ 2)) y := by
        have ha2 : HasDerivAt (fun t : ℝ => t / a) (1 / a) y := (hasDerivAt_id y).div_const a
        refine ((Real.hasDerivAt_arctan (y / a)).comp y ha2).congr_deriv ?_
        have h1 : 1 + (y / a) ^ 2 = (a ^ 2 + y ^ 2) / a ^ 2 := by field_simp [ha]
        rw [h1]; field_simp [ha, hpos.ne']
      refine ((h1.ofReal_comp.mul_const (-I)).add h2.ofReal_comp).congr_deriv ?_
      have hden : (a : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; exact ha this
      have hsq : ((a : ℂ) + (y : ℂ) * I) * ((a : ℂ) - (y : ℂ) * I) = ((a ^ 2 + y ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      refine eq_inv_of_mul_eq_one_left ?_
      calc (((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * (-I) + ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) *
            ((a : ℂ) + (y : ℂ) * I)
          = (((a : ℂ) - (y : ℂ) * I) / ((a ^ 2 + y ^ 2 : ℝ) : ℂ)) * ((a : ℂ) + (y : ℂ) * I) := by
            push_cast; ring
        _ = ((a : ℂ) + (y : ℂ) * I) * ((a : ℂ) - (y : ℂ) * I) / ((a ^ 2 + y ^ 2 : ℝ) : ℂ) := by ring
        _ = 1 := by rw [hsq, div_self (Complex.ofReal_ne_zero.mpr hpos.ne')]
    have hc : Continuous (fun y : ℝ => ((a : ℂ) + (y : ℂ) * I)⁻¹) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun y h => by
        have := congrArg Complex.re h; simp at this; exact ha this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show a ^ 2 + (-T) ^ 2 = a ^ 2 + T ^ 2 by ring, neg_div, Real.arctan_neg]
    push_cast; ring
  have hhoriz : ∀ (s : ℝ), s ≠ 0 →
      (∫ x in σ₁..2, (((x : ℂ) + (s : ℂ) * I) - 1)⁻¹) =
      (((1 / 2) * Real.log ((1 ^ 2 + s ^ 2) / ((σ₁ - 1) ^ 2 + s ^ 2)) : ℝ) : ℂ) -
        ((Real.arctan (1 / s) + Real.arctan ((1 - σ₁) / s) : ℝ) : ℂ) * I := by
    intro s hs
    let F : ℝ → ℂ := fun x =>
      (((1 / 2) * Real.log ((x - 1) ^ 2 + s ^ 2) : ℝ) : ℂ) -
        ((Real.arctan ((x - 1) / s) : ℝ) : ℂ) * I
    have hF : ∀ x ∈ Set.uIcc σ₁ 2,
        HasDerivAt F ((((x : ℂ) + (s : ℂ) * I) - 1)⁻¹) x := by
      intro x _
      have hpos : 0 < (x - 1) ^ 2 + s ^ 2 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log ((t - 1) ^ 2 + s ^ 2))
          ((x - 1) / ((x - 1) ^ 2 + s ^ 2)) x := by
        have ha1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 + s ^ 2) (2 * (x - 1)) x := by
          have := (((hasDerivAt_id x).sub_const 1).pow 2).add_const (s ^ 2)
          exact this.congr_deriv (by dsimp only [id]; ring)
        have hpos_ne : (x - 1) ^ 2 + s ^ 2 ≠ 0 := hpos.ne'
        refine ((ha1.log hpos_ne).const_mul (1 / 2)).congr_deriv ?_
        rw [show (1 / 2 : ℝ) * (2 * (x - 1) / ((x - 1) ^ 2 + s ^ 2)) =
          (x - 1) / ((x - 1) ^ 2 + s ^ 2) by field_simp [hpos_ne]]
      have h2 : HasDerivAt (fun t : ℝ => Real.arctan ((t - 1) / s))
          (s / ((x - 1) ^ 2 + s ^ 2)) x := by
        have ha2 : HasDerivAt (fun t : ℝ => (t - 1) / s) (1 / s) x :=
          ((hasDerivAt_id x).sub_const 1).div_const s
        refine ha2.arctan.congr_deriv ?_
        have hd : 1 + ((x - 1) / s) ^ 2 = ((x - 1) ^ 2 + s ^ 2) / s ^ 2 := by field_simp [hs]; ring
        rw [hd]; field_simp [hs, hpos.ne']
      refine (h1.ofReal_comp.sub (h2.ofReal_comp.mul_const I)).congr_deriv ?_
      have hsq : (((x : ℂ) - 1) + (s : ℂ) * I) * (((x : ℂ) - 1) - (s : ℂ) * I) =
          (((x - 1) ^ 2 + s ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      refine eq_inv_of_mul_eq_one_left ?_
      calc ((((x - 1) / ((x - 1) ^ 2 + s ^ 2) : ℝ) : ℂ) -
            ((s / ((x - 1) ^ 2 + s ^ 2) : ℝ) : ℂ) * I) * (((x : ℂ) + (s : ℂ) * I) - 1)
          = ((((x : ℂ) - 1) - (s : ℂ) * I) / (((x - 1) ^ 2 + s ^ 2 : ℝ) : ℂ)) *
              (((x : ℂ) - 1) + (s : ℂ) * I) := by push_cast; ring
        _ = (((x : ℂ) - 1) + (s : ℂ) * I) * (((x : ℂ) - 1) - (s : ℂ) * I) /
              (((x - 1) ^ 2 + s ^ 2 : ℝ) : ℂ) := by ring
        _ = 1 := by rw [hsq, div_self (Complex.ofReal_ne_zero.mpr hpos.ne')]
    have hc : Continuous (fun x : ℝ => (((x : ℂ) + (s : ℂ) * I) - 1)⁻¹) :=
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun x h => by
        have := congrArg Complex.im h; simp at this; exact hs this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show (2 : ℝ) - 1 = 1 by norm_num,
      show (σ₁ - 1) / s = -((1 - σ₁) / s) by ring, Real.arctan_neg,
      show Real.log ((1 ^ 2 + s ^ 2) / ((σ₁ - 1) ^ 2 + s ^ 2)) =
        Real.log (1 ^ 2 + s ^ 2) - Real.log ((σ₁ - 1) ^ 2 + s ^ 2) from
        Real.log_div (by positivity) (by positivity)]
    push_cast; ring
  have hbot : (∫ x in σ₁..2, (((x : ℂ) - (T : ℂ) * I) - 1)⁻¹) =
      (((1 / 2) * Real.log ((1 ^ 2 + T ^ 2) / ((σ₁ - 1) ^ 2 + T ^ 2)) : ℝ) : ℂ) +
        ((Real.arctan (1 / T) + Real.arctan ((1 - σ₁) / T) : ℝ) : ℂ) * I := by
    have h := hhoriz (-T) (by linarith)
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, neg_sq, div_neg, Real.arctan_neg] at h
    rw [h]; push_cast; ring
  have htop := hhoriz T hT.ne'
  have hright : (∫ y in (-T)..T, ((2 : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      ((2 * Real.arctan T : ℝ) : ℂ) := by
    have h := hvert 1 one_ne_zero
    simp only [Complex.ofReal_one, div_one] at h
    rw [← h]; refine intervalIntegral.integral_congr fun y _ => by ring_nf
  have hleft : (∫ y in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      -((2 * Real.arctan (T / (1 - σ₁)) : ℝ) : ℂ) := by
    have h := hvert (σ₁ - 1) (by linarith)
    rw [show (∫ y in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      ∫ y in (-T)..T, (((σ₁ - 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ by
      refine intervalIntegral.integral_congr fun y _ => by push_cast; ring_nf, h,
      show T / (σ₁ - 1) = -(T / (1 - σ₁)) by
        field_simp [show σ₁ - 1 ≠ 0 by linarith, show 1 - σ₁ ≠ 0 by linarith]; ring,
      Real.arctan_neg]
    push_cast; ring
  rw [hbot, htop, hright, hleft]
  have hpi1 : Real.arctan T + Real.arctan (1 / T) = Real.pi / 2 := by
    rw [one_div, Real.arctan_inv_of_pos hT]; ring
  have hpi2 : Real.arctan (T / (1 - σ₁)) + Real.arctan ((1 - σ₁) / T) = Real.pi / 2 := by
    rw [show (1 - σ₁) / T = (T / (1 - σ₁))⁻¹ by field_simp [hT.ne', show 1 - σ₁ ≠ 0 by linarith],
      Real.arctan_inv_of_pos (div_pos hT (by linarith))]; ring
  have htot : 2 * (Real.arctan T + Real.arctan (1 / T) +
      Real.arctan (T / (1 - σ₁)) + Real.arctan ((1 - σ₁) / T)) = 2 * Real.pi := by linarith
  have htotC : ((2 * (Real.arctan T + Real.arctan (1 / T) +
      Real.arctan (T / (1 - σ₁)) + Real.arctan ((1 - σ₁) / T)) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) :=
    congrArg (fun r : ℝ => (r : ℂ)) htot
  have hrew :
      (((((1 / 2) * Real.log ((1 ^ 2 + T ^ 2) / ((σ₁ - 1) ^ 2 + T ^ 2)) : ℝ) : ℂ) +
        ((Real.arctan (1 / T) + Real.arctan ((1 - σ₁) / T) : ℝ) : ℂ) * I) -
      ((((1 / 2) * Real.log ((1 ^ 2 + T ^ 2) / ((σ₁ - 1) ^ 2 + T ^ 2)) : ℝ) : ℂ) -
        ((Real.arctan (1 / T) + Real.arctan ((1 - σ₁) / T) : ℝ) : ℂ) * I) +
      I * ((2 * Real.arctan T : ℝ) : ℂ) -
      I * -((2 * Real.arctan (T / (1 - σ₁)) : ℝ) : ℂ)) =
      ((2 * (Real.arctan T + Real.arctan (1 / T) +
        Real.arctan (T / (1 - σ₁)) + Real.arctan ((1 - σ₁) / T)) : ℝ) : ℂ) * I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]; ring
  rw [hrew, htotC, Complex.ofReal_mul, Complex.ofReal_ofNat]

def f0 (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (β - 1))

def g0 (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (β - 1)

lemma f0_eq_sum_divisors (β : ℝ) {n : ℕ} (hn : n ≠ 0) :
    f0 β n = ∑ d ∈ n.divisors, g0 β d := by
  have hsum_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 →
      (∑ d ∈ (a * b).divisors, g0 β d) =
      (∑ d ∈ a.divisors, g0 β d) * (∑ d ∈ b.divisors, g0 β d) := by
    intro a b hco ha hb
    have hdiv_eq : (a * b).divisors =
        (a.divisors ×ˢ b.divisors).image (fun x : ℕ × ℕ => x.1 * x.2) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨Nat.gcd d a, Nat.gcd d b,
          ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩,
          (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hco).mpr hd⟩
      · rintro ⟨d1, d2, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul hd1 hd2, Nat.mul_ne_zero ha hb⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨d1, d2⟩ h1 ⟨e1, e2⟩ h2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
      have hd1 : d1 ∣ a := h1.1.1
      have hd2 : d2 ∣ b := h1.2.1
      have he1 : e1 ∣ a := h2.1.1
      have he2 : e2 ∣ b := h2.2.1
      have h1e : d1 = e1 := Nat.dvd_antisymm
        ((hco.coprime_dvd_left hd1 |>.coprime_dvd_right he2).dvd_of_dvd_mul_right ⟨d2, heq.symm⟩)
        ((hco.coprime_dvd_left he1 |>.coprime_dvd_right hd2).dvd_of_dvd_mul_right ⟨e2, heq⟩)
      exact Prod.ext h1e (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero ha)) (h1e ▸ heq))
    rw [hdiv_eq, Finset.sum_image (by simpa [Finset.coe_product] using hinj), Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
    have hd1a : d1 ∣ a := (Nat.mem_divisors.mp hd1).1
    have hd2b : d2 ∣ b := (Nat.mem_divisors.mp hd2).1
    have hd10 : d1 ≠ 0 := by rintro rfl; exact ha (zero_dvd_iff.mp hd1a)
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.mp hd2b)
    unfold g0
    rw [ite_eq_right (Nat.mul_ne_zero hd10 hd20), ite_eq_right hd10, ite_eq_right hd20,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        ((hco.coprime_dvd_left hd1a).coprime_dvd_right hd2b),
      Int.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hf_mult : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 →
      f0 β (a * b) = f0 β a * f0 β b := by
    intro a b hco ha hb; unfold f0
    rw [ite_eq_right (Nat.mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
      Nat.primeFactors_mul ha hb, Finset.prod_union hco.disjoint_primeFactors]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn) with h1 | hgt
    · rw [← h1]; simp [f0, g0]
    · set p := n.minFac
      set e := n.factorization p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have he : 1 ≤ e := Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn⟩))
      set a := p ^ e
      set b := n / a
      have hadvd : a ∣ n := Nat.ordProj_dvd n p
      have hmul : a * b = n := Nat.mul_div_cancel' hadvd
      have ha0 : a ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn hmul.symm
      have hco : Nat.Coprime a b := (hp.coprime_iff_not_dvd.mpr fun hpb => by
        have := (hp.pow_dvd_iff_le_factorization hn).mp (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left a hpb)
        omega).pow_left e
      have ha_ge : 2 ≤ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hb_lt : b < n := by
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hb0)
          _ = n := hmul
      rw [← hmul, hf_mult a b hco ha0 hb0, hsum_mult a b hco ha0 hb0, ih b hb_lt hb0]
      congr 1
      dsimp only [a]
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hsum_pp : (∑ j ∈ Finset.range (e + 1), g0 β (p ^ j)) = 1 - (p : ℝ) ^ (β - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
        rw [hk, Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero : ∑ j ∈ Finset.range k, g0 β (p ^ (j + 1 + 1)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          unfold g0
          rw [ite_eq_right (pow_ne_zero _ hp.ne_zero),
            ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
            ite_eq_right (by omega : j + 1 + 1 ≠ 1), Int.cast_zero, zero_mul]
        rw [hzero, zero_add]
        unfold g0
        rw [pow_zero, pow_one, ite_eq_right one_ne_zero, ite_eq_right hp.ne_zero,
          ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
        simp; ring
      rw [hsum_pp]
      unfold f0
      rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow (by omega) hp,
        Finset.prod_singleton]

lemma LSeries_g0 {β : ℝ} {s : ℂ} (hs : β < s.re) :
    LSeries (fun n => (g0 β n : ℂ)) s = (riemannZeta (s + 1 - (β : ℂ)))⁻¹ := by
  have hre : 1 < (s + 1 - (β : ℂ)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
  have heq : LSeries (fun n => (g0 β n : ℂ)) s =
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s + 1 - (β : ℂ)) := by
    unfold LSeries; refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      unfold g0; rw [ite_eq_right hn]
      have hpow : (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) = (n : ℂ) ^ ((β : ℂ) - 1) := by
        rw [Complex.ofReal_cpow hn0.le]; push_cast; rfl
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, hpow, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc, ← Complex.cpow_neg, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
      congr 2; ring
  rw [heq]
  have hmul := LSeries_one_mul_Lseries_moebius hre
  rw [LSeries_one_eq_riemannZeta hre] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

lemma LSeriesSummable_g0 {β : ℝ} {s : ℂ} (hs : β < s.re) :
    LSeriesSummable (fun n => (g0 β n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := β) hs ⟨1, fun n hn => ?_⟩
  rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold g0; rw [ite_eq_right (by omega)]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)]
  have hmo : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact mul_le_of_le_one_left (by positivity) hmo

lemma LSeries_g0_div {β : ℝ} {s : ℂ} (hs : β - 1 < s.re) :
    LSeries (fun n => ((g0 β n / (n : ℝ) : ℝ) : ℂ)) s = (riemannZeta (s + 2 - (β : ℂ)))⁻¹ := by
  have hre : β < (s + 1).re := by simp; linarith
  rw [show s + 2 - (β : ℂ) = (s + 1) + 1 - (β : ℂ) by ring, ← LSeries_g0 hre]
  unfold LSeries; refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_natCast, div_div]
    congr 1
    rw [show s + 1 = 1 + s by ring, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]

lemma LSeriesSummable_g0_div {β : ℝ} {s : ℂ} (hs : β - 1 < s.re) :
    LSeriesSummable (fun n => ((g0 β n / (n : ℝ) : ℝ) : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := β - 1) hs ⟨1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold g0; rw [ite_eq_right (by omega), abs_div, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hn0 _), abs_of_pos hn0]
  have hmo : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (β - 1) / (n : ℝ)
      ≤ 1 * (n : ℝ) ^ (β - 1) / (n : ℝ) := by gcongr
    _ = (n : ℝ) ^ (β - 1 - 1) := by
        rw [one_mul, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1

lemma rect_shift_H (hRH : RiemannHypothesis) {β η x y T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hη0 : 0 < η) (hσ₁_lt0 : β - 1 / 2 + η < 0)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hT : 1 ≤ T) (M₀ : ℕ) :
    let σ₁ : ℝ := β - 1 / 2 + η
    let H : ℂ → ℂ := fun s =>
      (∑ m ∈ Finset.Icc 1 M₀,
        if s = 0 then (Real.log (x / ((m : ℝ) * y)) : ℂ)
        else (((x / (m : ℝ) : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s) +
      (x : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1)
    let f : ℂ → ℂ := fun s => invZeta (s + 1 - (β : ℂ)) * H s
    (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, f ((2 : ℂ) + (t : ℂ) * I)) -
      invZeta (2 - (β : ℂ)) * (x : ℂ) =
    (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, f ((σ₁ : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ) * I)) * (∫ σ in σ₁..2, f ((σ : ℂ) - (T : ℂ) * I)) +
      (1 / (2 * (Real.pi : ℂ) * I)) * (∫ σ in σ₁..2, f ((σ : ℂ) + (T : ℂ) * I)) := by
  intro σ₁ H f
  have hσ₁_lt1 : σ₁ < 1 := by dsimp only [σ₁]; linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  let c : ℂ := invZeta (2 - (β : ℂ)) * (x : ℂ)
  let sumPart : ℂ → ℂ := fun w =>
    ∑ m ∈ Finset.Icc 1 M₀,
      if w = 0 then (Real.log (x / ((m : ℝ) * y)) : ℂ)
      else (((x / (m : ℝ) : ℝ) : ℂ) ^ w - (y : ℂ) ^ w) / w
  let g : ℂ → ℂ := fun w =>
    invZeta (w + 1 - (β : ℂ)) * sumPart w +
    (x : ℂ) * (invZeta (w + 1 - (β : ℂ)) * dslope (fun z : ℂ => (y : ℂ) ^ (z - 1)) 1 w +
      dslope (fun z : ℂ => invZeta (z + 1 - (β : ℂ))) 1 w)
  have hg_eq_ne1 : ∀ w : ℂ, w ≠ 1 → g w = f w - c / (w - 1) := by
    intro w hw
    have h1 : (1 : ℂ) + 1 - (β : ℂ) = 2 - (β : ℂ) := by ring
    change invZeta (w + 1 - (β : ℂ)) * sumPart w +
        (x : ℂ) * (invZeta (w + 1 - (β : ℂ)) * dslope (fun z : ℂ => (y : ℂ) ^ (z - 1)) 1 w +
          dslope (fun z : ℂ => invZeta (z + 1 - (β : ℂ))) 1 w) =
      invZeta (w + 1 - (β : ℂ)) * (sumPart w + (x : ℂ) * (y : ℂ) ^ (w - 1) / (w - 1)) - c / (w - 1)
    dsimp only [c]
    simp only [dslope_of_ne _ hw, slope_def_field, sub_self, Complex.cpow_zero, h1]
    have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    generalize sumPart w = S
    field_simp [hsub]; ring
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | β - 1 / 2 < s.re} := by
    have hopen : IsOpen {z : ℂ | β - 1 / 2 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem1 : (1 : ℂ) ∈ {z : ℂ | β - 1 / 2 < z.re} := by simp; linarith
    have hiz_on : DifferentiableOn ℂ (fun z : ℂ => invZeta (z + 1 - (β : ℂ))) {z : ℂ | β - 1 / 2 < z.re} := by
      intro z hz
      have hre : 1 / 2 < (z + 1 - (β : ℂ)).re := by
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
        linarith [show β - 1 / 2 < z.re from hz]
      exact ((invZeta_differentiableAt hRH hre).comp z
        ((differentiableAt_id.add_const (1 : ℂ)).sub_const (β : ℂ))).differentiableWithinAt
    have hd1_on : DifferentiableOn ℂ (dslope (fun z : ℂ => (y : ℂ) ^ (z - 1)) 1) Set.univ :=
      (differentiableOn_dslope (isOpen_univ.mem_nhds trivial)).mpr
        (fun z _ => ((differentiableAt_id.sub_const (1 : ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))).differentiableWithinAt)
    have hd2_on : DifferentiableOn ℂ (dslope (fun z : ℂ => invZeta (z + 1 - (β : ℂ))) 1)
        {z : ℂ | β - 1 / 2 < z.re} :=
      (differentiableOn_dslope (hopen.mem_nhds hmem1)).mpr hiz_on
    intro s hs
    have hiz_d : DifferentiableAt ℂ (fun w => invZeta (w + 1 - (β : ℂ))) s :=
      (hiz_on s hs).differentiableAt (hopen.mem_nhds hs)
    have hsum_d : DifferentiableAt ℂ sumPart s := by
      dsimp only [sumPart]
      refine DifferentiableAt.fun_sum fun m hm => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hxm0 : (0 : ℝ) < x / m := div_pos hx0 hm0
      let φ : ℂ → ℂ := fun w => ((x / (m : ℝ) : ℝ) : ℂ) ^ w - (y : ℂ) ^ w
      have hφ_eq : (fun w : ℂ => if w = 0 then (Real.log (x / ((m : ℝ) * y)) : ℂ) else φ w / w) =
          dslope φ 0 := by
        ext w; by_cases hw : w = 0
        · subst hw
          simp only [↓reduceIte, dslope_same]
          have hd1 : HasDerivAt (fun z : ℂ => ((x / (m : ℝ) : ℝ) : ℂ) ^ z)
              (Complex.log ((x / (m : ℝ) : ℝ) : ℂ)) 0 := by
            simpa using HasDerivAt.const_cpow (hasDerivAt_id 0)
              (Or.inl (Complex.ofReal_ne_zero.mpr hxm0.ne'))
          have hd2 : HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) (Complex.log (y : ℂ)) 0 := by
            simpa using HasDerivAt.const_cpow (hasDerivAt_id 0)
              (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne'))
          have hdφ : HasDerivAt φ (Complex.log ((x / (m : ℝ) : ℝ) : ℂ) - Complex.log (y : ℂ)) 0 :=
            hd1.sub hd2
          rw [hdφ.deriv, ← Complex.ofReal_log hxm0.le, ← Complex.ofReal_log hy0.le,
            ← Complex.ofReal_sub, ← Real.log_div hxm0.ne' hy0.ne', div_div]
        · simp [dslope_of_ne _ hw, slope_def_field, hw, φ]
      rw [hφ_eq]
      have hφ_diff : DifferentiableOn ℂ φ Set.univ := fun w _ =>
        ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hxm0.ne'))).sub
          (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')))).differentiableWithinAt
      exact ((differentiableOn_dslope (isOpen_univ.mem_nhds trivial)).mpr hφ_diff s trivial).differentiableAt
        (isOpen_univ.mem_nhds trivial)
    have hd1_d : DifferentiableAt ℂ (dslope (fun z : ℂ => (y : ℂ) ^ (z - 1)) 1) s :=
      (hd1_on s trivial).differentiableAt (isOpen_univ.mem_nhds trivial)
    have hd2_d : DifferentiableAt ℂ (dslope (fun z : ℂ => invZeta (z + 1 - (β : ℂ))) 1) s :=
      (hd2_on s hs).differentiableAt (hopen.mem_nhds hs)
    exact ((hiz_d.mul hsum_d).add (((hiz_d.mul hd1_d).add hd2_d).const_mul (x : ℂ))).differentiableWithinAt
  have hsplit_int : ∀ (γ : ℝ → ℂ) (a b : ℝ),
      (∀ t ∈ Set.uIcc a b, β - 1 / 2 < (γ t).re ∧ γ t ≠ 1) →
      ContinuousOn γ (Set.uIcc a b) →
      (∫ t in a..b, g (γ t)) =
      (∫ t in a..b, f (γ t)) - c * ∫ t in a..b, (γ t - 1)⁻¹ := by
    intro γ a b hγ hγc
    have hcg : ContinuousOn (fun t => g (γ t)) (Set.uIcc a b) :=
      hg_diff.continuousOn.comp hγc fun t ht => (hγ t ht).1
    have hcc : ContinuousOn (fun t => c / (γ t - 1)) (Set.uIcc a b) := by
      simp_rw [div_eq_mul_inv]
      exact continuousOn_const.mul ((hγc.sub continuousOn_const).inv₀ fun t ht => sub_ne_zero.mpr (hγ t ht).2)
    have hcf : ContinuousOn (fun t => f (γ t)) (Set.uIcc a b) :=
      (hcg.add hcc).congr fun t ht => by
        change f (γ t) = g (γ t) + c / (γ t - 1)
        rw [hg_eq_ne1 (γ t) (hγ t ht).2]; ring
    have heq : Set.EqOn (fun t => g (γ t)) (fun t => f (γ t) - c / (γ t - 1)) (Set.uIcc a b) :=
      fun t ht => hg_eq_ne1 (γ t) (hγ t ht).2
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub hcf.intervalIntegrable hcc.intervalIntegrable]
    simp_rw [div_eq_mul_inv]; rw [intervalIntegral.integral_const_mul]
  let z0 : ℂ := (σ₁ : ℂ) - (T : ℂ) * I
  let w0 : ℂ := (2 : ℂ) + (T : ℂ) * I
  have hrect_g := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z0 w0 (by
    refine hg_diff.mono fun s hs => ?_
    rw [Complex.mem_reProdIm] at hs
    have hre_mem := hs.1
    have hz0r : z0.re = σ₁ := by simp [z0]
    have hw0r : w0.re = 2 := by simp [w0]
    rw [hz0r, hw0r, Set.uIcc_of_le (by linarith : σ₁ ≤ 2)] at hre_mem
    show β - 1 / 2 < s.re; dsimp only [σ₁] at hre_mem; linarith [hre_mem.1])
  have hrect_c := rect_inv_sub_one hσ₁_lt1 hT0
  have hbot_eq := hsplit_int (fun x : ℝ => (x : ℂ) - (T : ℂ) * I) σ₁ 2 (fun σ hσ => by
    rw [Set.uIcc_of_le (by linarith : σ₁ ≤ 2)] at hσ
    refine ⟨?_, fun h => by have := congrArg Complex.im h; simp at this; linarith⟩
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    dsimp only [σ₁] at hσ; linarith [hσ.1])
    (Complex.continuous_ofReal.sub continuous_const).continuousOn
  have htop_eq := hsplit_int (fun x : ℝ => (x : ℂ) + (T : ℂ) * I) σ₁ 2 (fun σ hσ => by
    rw [Set.uIcc_of_le (by linarith : σ₁ ≤ 2)] at hσ
    refine ⟨?_, fun h => by have := congrArg Complex.im h; simp at this; linarith⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    dsimp only [σ₁] at hσ; linarith [hσ.1])
    (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hright_eq := hsplit_int (fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) (-T) T (fun y _ =>
    ⟨by simp; linarith, fun h => by have := congrArg Complex.re h; norm_num at this⟩)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hleft_eq := hsplit_int (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) (-T) T (fun y _ =>
    ⟨by simp; dsimp only [σ₁]; linarith, fun h => by have := congrArg Complex.re h; simp at this; linarith⟩)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hz0 : z0.re = σ₁ ∧ z0.im = -T := by simp [z0]
  have hw0 : w0.re = 2 ∧ w0.im = T := by simp [w0]
  simp only [hz0.1, hz0.2, hw0.1, hw0.2, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
    Complex.ofReal_ofNat, smul_eq_mul] at hrect_g
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hrect_g
  have hmain : (∫ x in σ₁..2, f ((x : ℂ) - (T : ℂ) * I)) -
      (∫ x in σ₁..2, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-T)..T, f ((σ₁ : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * c := by
    linear_combination hrect_g + c * hrect_c
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv := congrArg ((1 / (2 * (Real.pi : ℂ) * I)) * ·) hmain
  field_simp [hpi_ne, Complex.I_ne_zero] at hdiv ⊢
  linear_combination hdiv

end Bh02Proof
