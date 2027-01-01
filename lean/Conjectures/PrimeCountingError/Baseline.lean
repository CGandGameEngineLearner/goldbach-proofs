import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

/-
Prime-counting error project. Abel summation and prime-power bounds
use Mathlib.NumberTheory.Chebyshev. The logarithmic integral starts at 2.
Schoenfeld (1976), doi:10.1090/S0025-5718-1976-0457374-X.
The explicit conditional input is Conjectures.Goldbach.RhSchoenfeldPsi.
-/

noncomputable section
namespace PrimeCountingBaselineAux
open Real Filter Asymptotics Set MeasureTheory
open scoped Topology Interval

private def primeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private def liFromTwo (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

private def piErr (x : ℝ) : ℝ := primeCount x - liFromTwo x

private def thetaErr (x : ℝ) : ℝ := Chebyshev.theta x - x

private def psiErr (x : ℝ) : ℝ := Chebyshev.psi x - x

private def piScale (x : ℝ) : ℝ := Real.sqrt x * Real.log x

private def psiScale (x : ℝ) : ℝ := Real.sqrt x * (Real.log x) ^ 2

private lemma log_inv_cont {x : ℝ} (hx : 1 < x) :
    ContinuousAt (fun t : ℝ => (log t)⁻¹) x :=
  (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos hx).ne'

private lemma liFromTwo_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt liFromTwo ((log x)⁻¹) x := by
  have h : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun t : ℝ => (log t)⁻¹) y :=
    fun _ hy => log_inv_cont hy
  have hi : IntervalIntegrable (fun t : ℝ => (log t)⁻¹) volume 2 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx fun z hz =>
      (h z (show 1 < z by linarith [hz.1])).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi h x (show 1 < x by linarith))
    (log_inv_cont (by linarith))

private lemma thetaErr_II {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => thetaErr t / (t * log t ^ 2)) volume 2 x := by
  simp only [div_eq_mul_inv]
  have hi : IntervalIntegrable thetaErr volume 2 x :=
    Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable 2 x)
  apply hi.mul_continuousOn
  rw [uIcc_of_le hx]
  intro z hz
  have hz' : 1 < z := by linarith [hz.1]
  have hlog := log_pos hz'
  have hz0 : 0 < z := by linarith
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

private lemma piErr_abel {x : ℝ} (hx : 2 ≤ x) :
    piErr x = thetaErr x / log x +
      (∫ t in (2 : ℝ)..x, thetaErr t / (t * log t ^ 2)) + 2 / log 2 := by
  have hc : ContinuousOn (fun t : ℝ => t / (t * log t ^ 2)) (Icc 2 x) := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    have hl : 0 < log t := log_pos (by linarith [ht.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx hc
  have hid : (∫ t in (2 : ℝ)..x, t / (t * log t ^ 2)) =
      (liFromTwo x - x / log x) - (liFromTwo 2 - 2 / log 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => liFromTwo t - t / log t) _ hi
    intro t ht
    rw [uIcc_of_le hx] at ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (show 1 < t by linarith [ht.1])).ne'
    convert (liFromTwo_deriv ht.1).sub ((hasDerivAt_id' t).div (hasDerivAt_log h0) hl) using 1
    field_simp
    ring
  have hθ := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have h2 : liFromTwo 2 = 0 := by simp [liFromTwo]
  simp only [piErr, primeCount, thetaErr, sub_div,
    Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
    intervalIntegral.integral_sub hθ hi, hid, h2]
  ring

private lemma sqrt_eventually : ∀ᶠ x : ℝ in atTop, 1 ≤ √x :=
  (eventually_ge_atTop 1).mono fun _ hx => one_le_sqrt.mpr hx

private lemma log_eventually : ∀ᶠ x : ℝ in atTop, 1 ≤ log x :=
  tendsto_log_atTop.eventually (eventually_ge_atTop 1)

private lemma const_bigO_sqrt (c : ℝ) : (fun _ : ℝ => c) =O[atTop] sqrt := by
  apply IsBigO.of_bound ‖c‖
  filter_upwards [sqrt_eventually] with x hx
  rw [Real.norm_eq_abs (√x), abs_of_nonneg (sqrt_nonneg _)]
  exact le_mul_of_one_le_right (norm_nonneg _) hx

private lemma integral_inv_sqrt {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    (∫ t : ℝ in a..x, (√t)⁻¹) = 2 * √x - 2 * √a := by
  have hi : IntervalIntegrable (fun t : ℝ => (√t)⁻¹) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc hax <|
      continuous_sqrt.continuousOn.inv₀ fun _ ht => (sqrt_pos.mpr (by linarith [ht.1])).ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2 * √t) _ hi
  intro t ht
  rw [uIcc_of_le hax] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hs := sqrt_pos.mpr ht0
  convert (Real.hasDerivAt_sqrt ht0.ne').const_mul 2 using 1
  field_simp

private lemma integral_bigO_sqrt_mul {f w : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hi : ∀ x, 2 ≤ x → IntervalIntegrable f volume 2 x)
    (hw : ∀ᶠ x in atTop, 1 ≤ w x)
    (hm : MonotoneOn w (Ici 2))
    (hf : ∀ᶠ t in atTop, |f t| ≤ C * w t * (√t)⁻¹) :
    (fun x => ∫ t in (2 : ℝ)..x, f t) =O[atTop] (fun x => √x * w x) := by
  obtain ⟨a, ha⟩ := ((eventually_ge_atTop (2 : ℝ)).and hf).exists_forall_of_atTop
  have ha2 := (ha a le_rfl).1
  have hia := hi a ha2
  apply IsBigO.of_bound (|∫ t in (2 : ℝ)..a, f t| + 2*C)
  filter_upwards [eventually_ge_atTop a, hw, sqrt_eventually] with x hax hwx hs
  have hwi : 1 ≤ √x * w x := one_le_mul_of_one_le_of_one_le hs hwx
  have hw0 : 0 ≤ w x := by linarith
  have hx2 := ha2.trans hax
  have hij := hia.symm.trans (hi x hx2)
  have hinv : IntervalIntegrable (fun t : ℝ => (√t)⁻¹) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc hax <|
      continuous_sqrt.continuousOn.inv₀ fun _ ht => (sqrt_pos.mpr (by linarith [ht.1])).ne'
  have bound : |∫ t in a..x, f t| ≤ 2*C * (√x * w x) := by
    calc
      _ ≤ ∫ t in a..x, |f t| := intervalIntegral.abs_integral_le_integral_abs hax
      _ ≤ ∫ t in a..x, C * w x * (√t)⁻¹ := by
        apply intervalIntegral.integral_mono_on hax hij.abs (hinv.const_mul _)
        intro t ht
        apply (ha t ht.1).2.trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm (ha2.trans ht.1) hx2 ht.2) hc) (by positivity)
      _ = C * w x * (2 * √x - 2 * √a) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sqrt ha2 hax]
      _ ≤ C * w x * (2 * √x) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = 2*C * (√x * w x) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hwi),
    ← intervalIntegral.integral_add_adjacent_intervals hia hij, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (le_mul_of_one_le_right (abs_nonneg _) hwi) bound)

private lemma sqrt_littleO_piScale : sqrt =o[atTop] piScale := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < piScale x := by
    filter_upwards [sqrt_eventually, log_eventually] with x hs hl
    exact mul_pos (zero_lt_one.trans_le hs) (zero_lt_one.trans_le hl)
  rw [isLittleO_iff_tendsto' (hpos.mono fun _ hx he => (hx.ne' he).elim)]
  apply tendsto_log_atTop.inv_tendsto_atTop.congr'
  filter_upwards [sqrt_eventually, log_eventually] with x hs hl
  have hs0 := zero_lt_one.trans_le hs
  have hl0 := zero_lt_one.trans_le hl
  simp only [Pi.inv_apply, piScale]
  field_simp

private lemma piScale_littleO_psiScale : piScale =o[atTop] psiScale := by
  apply (sqrt_littleO_piScale.mul_isBigO (isBigO_refl log atTop)).congr' .rfl
  exact Eventually.of_forall fun x => by simp [piScale, psiScale, sq, mul_assoc]

private lemma psi_sub_theta : (fun x => psiErr x - thetaErr x) =O[atTop] sqrt := by
  apply Chebyshev.isBigO_psi_sub_theta_sqrt.congr' _ .rfl
  exact Eventually.of_forall fun x => by simp [psiErr, thetaErr]

private lemma theta_of_psi (h : psiErr =O[atTop] psiScale) : thetaErr =O[atTop] psiScale := by
  have hg := sqrt_littleO_piScale.isBigO.trans piScale_littleO_psiScale.isBigO
  apply (h.sub (psi_sub_theta.trans hg)).congr' _ .rfl
  exact Eventually.of_forall fun x => sub_sub_cancel _ _

private lemma theta_integral (h : thetaErr =O[atTop] psiScale) :
    (fun x => ∫ t in (2 : ℝ)..x, thetaErr t / (t * log t ^ 2)) =O[atTop] sqrt := by
  obtain ⟨C, hc, hC⟩ := isBigO_iff'.mp h
  have hf : ∀ᶠ t : ℝ in atTop, |thetaErr t / (t * log t ^ 2)| ≤ C * 1 * (√t)⁻¹ := by
    filter_upwards [eventually_gt_atTop 1, hC] with t ht hb
    have ht0 : 0 < t := by linarith
    have hl := log_pos ht
    simp only [Real.norm_eq_abs, psiScale, abs_of_pos (show 0 < √t * log t ^ 2 by positivity)] at hb
    rw [abs_div, abs_of_pos (show 0 < t * log t ^ 2 by positivity)]
    apply (div_le_div_of_nonneg_right hb (by positivity)).trans
    rw [← mul_assoc, mul_div_mul_right _ _ (by positivity : log t ^ 2 ≠ 0),
      mul_div_assoc, Real.sqrt_div_self, mul_one]
  simpa only [mul_one] using integral_bigO_sqrt_mul (w := fun _ => 1) hc.le
    (fun _ hx => thetaErr_II hx) (.of_forall fun _ => le_rfl)
    (fun _ _ _ _ _ => le_rfl) hf

private lemma div_log_bigO_self (f : ℝ → ℝ) : (fun x => f x / log x) =O[atTop] f := by
  apply IsBigO.of_bound 1
  filter_upwards [log_eventually] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le hx), one_mul]
  exact div_le_self (abs_nonneg _) hx

private lemma psi_remainder (h : psiErr =O[atTop] psiScale) :
    (fun x => piErr x - psiErr x / log x) =O[atTop] sqrt := by
  have hp := (div_log_bigO_self _).trans psi_sub_theta
  apply (((theta_integral (theta_of_psi h)).add (const_bigO_sqrt (2 / log 2))).sub hp).congr' _ .rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [piErr_abel hx]
  ring

private def SchoenfeldPsi : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∀ x : ℝ, (73.2 : ℝ) ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

private lemma right_half_plane (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs₁ hz
  refine hs.ne' (hRH s hz ?_ hs₁)
  rintro ⟨n, hn⟩
  rw [hn] at hs
  norm_num [Complex.mul_re] at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma schoenfeld_psi (hs : SchoenfeldPsi) (hRH : RiemannHypothesis) :
    ∀ᶠ x : ℝ in atTop, |psiErr x| ≤ psiScale x / (8 * Real.pi) := by
  filter_upwards [eventually_ge_atTop 73.2] with x hx
  have rng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  simpa only [psiErr, psiScale, Chebyshev.psi, rng] using hs (right_half_plane hRH) x hx

private lemma schoenfeld_psi_bigO (hs : SchoenfeldPsi) (hRH : RiemannHypothesis) :
    psiErr =O[atTop] psiScale := by
  apply IsBigO.of_bound (1 / (8 * Real.pi))
  filter_upwards [schoenfeld_psi hs hRH] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ psiScale x by
    unfold psiScale
    positivity)]
  exact hx.trans_eq (by ring)

private lemma baseline_of_schoenfeld (hs : SchoenfeldPsi) (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |piErr x| ≤ (1 / (8 * Real.pi) + ε) * sqrt x * log x := by
  intro ε hε
  have hr := (psi_remainder (schoenfeld_psi_bigO hs hRH)).trans_isLittleO sqrt_littleO_piScale
  filter_upwards [schoenfeld_psi hs hRH, hr.def hε, log_eventually] with x hx hrx hl
  have hpos := zero_lt_one.trans_le hl
  have hscale : 0 ≤ piScale x := mul_nonneg (sqrt_nonneg _) hpos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hscale] at hrx
  have hp : |psiErr x / log x| ≤ 1 / (8 * Real.pi) * piScale x := by
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_div_of_nonneg_right hx hpos.le).trans_eq
    unfold piScale psiScale
    field_simp
  calc
    _ ≤ |piErr x - psiErr x / log x| + |psiErr x / log x| :=
      by simpa only [sub_add_cancel] using
        abs_add_le (piErr x - psiErr x / log x) (psiErr x / log x)
    _ ≤ ε * piScale x + 1 / (8 * Real.pi) * piScale x := add_le_add hrx hp
    _ = _ := by unfold piScale; ring

end PrimeCountingBaselineAux
end

theorem Conjectures.PrimeCountingError.Baseline : (by
  classical
  exact let E : ℝ → ℝ := fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹; RiemannHypothesis → (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, |E x| ≤ ((1 / (8 * Real.pi)) + ε) * Real.sqrt x * Real.log x)) := by
  exact PrimeCountingBaselineAux.baseline_of_schoenfeld Conjectures.Goldbach.RhSchoenfeldPsi
