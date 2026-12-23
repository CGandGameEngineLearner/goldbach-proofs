import Conjectures.TriangleLogSaving.Bn03.BoxRect
import Conjectures.TriangleLogSaving.Bi02.Recovery

/-! On the line of absolute convergence, one box average acts on each
Dirichlet coefficient by multiplication by a real sinc factor. -/

noncomputable section
namespace WindowBN.Box

open MeasureTheory Set VariationBI

variable {P : ℕ → Bool} {n : ℕ} {F : ℝ × ℝ → ℂ} {h R : ℝ}

private theorem phase_add (u v d : ℝ) :
    phase (u+v) d = phase u d * phase v d := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem phase_integral (h d : ℝ) :
    (∫ v in -h..h, phase v d) = 2 * (h : ℂ) * (Real.sinc (h*d) : ℂ) := by
  by_cases hd : d = 0
  · simp [hd, phase, Complex.real_smul]
    ring
  change (∫ v in -h..h, Complex.exp (((v*d : ℝ) : ℂ)*Complex.I)) = _
  rw [intervalIntegral.integral_comp_mul_right
      (fun v : ℝ => Complex.exp ((v : ℂ)*Complex.I)) hd,
    neg_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp

private def coeff (P : ℕ → Bool) (n : ℕ) (h : ℝ) (k : ℕ) (m : ℕ) (t : ℝ) : ℂ :=
  (amp P n m : ℂ) * ((Real.sinc (h*(Real.log n - Real.log m)) : ℂ)^k *
    phase t (Real.log n - Real.log m))

private theorem coeff_avg (hh : 0 < h) (k m : ℕ) (t : ℝ) :
    (∫ v in -h..h, coeff P n h k m (t+v)) / (2 * (h : ℂ)) =
      coeff P n h (k+1) m t := by
  simp only [coeff, phase_add, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul, phase_integral, pow_succ]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

private theorem coeff_norm (k m : ℕ) (t v : ℝ) :
    ‖coeff P n h k m (t+v)‖ = ‖coeff P n h k m t‖ := by
  simp only [coeff, norm_mul, phase, Complex.norm_exp_ofReal_mul_I]

private theorem coeff_zero (hn : 1 ≤ n) (m : ℕ) (t : ℝ) :
    coeff P n h 0 m t = LSeries.term (fun j => (delta P j : ℂ)) (vert 4 t) m *
      (n : ℂ)^(vert 4 t) := by
  by_cases hm : m = 0
  · simp [coeff, amp, hm]
  have hw : phase t (Real.log n - Real.log m) = wave n t * star (wave m t) := by
    simp only [phase, wave, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hinv : (wave m t)⁻¹ = star (wave m t) :=
    inv_eq_of_mul_eq_one_right (wave_mul_star_self m t)
  rw [coeff, hw, amp, LSeries.term_of_ne_zero hm, cpow_vert_four m (by omega),
    cpow_vert_four n hn, ← div_div, div_eq_mul_inv _ (wave m t), hinv]
  push_cast
  rw [div_pow]
  ring

/-- The iterative argument only uses the Dirichlet expansion where the
entire interval required for the current average remains in the window. -/
theorem run_series (hh : 0 < h) (hn : 1 ≤ n)
    (hsum : LSeriesSummable (fun m => (delta P m : ℂ)) 4)
    (he : ∀ t : ℝ, |t| ≤ R → F (4,t) =
      LSeries (fun m => (delta P m : ℂ)) (vert 4 t) * (n : ℂ)^(vert 4 t))
    (k : ℕ) (t : ℝ) (ht : |t| + k*h ≤ R) :
    HasSum (fun m => (amp P n m : ℂ) * ((Real.sinc (h*(Real.log n - Real.log m)) : ℂ)^k *
      phase t (Real.log n - Real.log m))) (run h F k (4,t)) := by
  change HasSum (fun m => coeff P n h k m t) _
  induction k generalizing t with
  | zero =>
    rw [run, he t (by simpa using ht)]
    simp_rw [coeff_zero hn]
    have hs : LSeriesSummable (fun m => (delta P m : ℂ)) (vert 4 t) :=
      hsum.of_re_le_re (by simp)
    exact (Summable.hasSum hs).mul_right _
  | succ k ih =>
    have hle : -h ≤ h := by linarith
    have hsub (v : ℝ) (hv : v ∈ uIcc (-h) h) : |t+v| + k*h ≤ R := by
      push_cast at ht
      linarith only [ht, abs_add_le t v, abs_box hh.le hv]
    let G := fun m : ℕ => fun v : ℝ => coeff P n h k m (t+v)
    have hcont (m : ℕ) : Continuous (G m) := by unfold G coeff phase; fun_prop
    have hi (m : ℕ) : Integrable (G m) (volume.restrict (Ioc (-h) h)) :=
      (hcont m).integrableOn_Ioc
    have hs : Summable (fun m => ∫ v in Ioc (-h) h, ‖G m v‖) := by
      simp_rw [← intervalIntegral.integral_of_le hle, G, coeff_norm,
        intervalIntegral.integral_const, smul_eq_mul]
      exact (ih t (by push_cast at ht; linarith)).summable.norm.mul_left _
    have hser := hasSum_integral_of_summable_integral_norm hi hs
    simp_rw [← intervalIntegral.integral_of_le hle] at hser
    have hpoint : (∫ v in -h..h, ∑' m, G m v) =
        ∫ v in -h..h, run h F k (4,t+v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      exact (ih (t+v) (hsub v hv)).tsum_eq
    rw [hpoint] at hser
    have hav := hser.div_const (2 * (h : ℂ))
    simp_rw [G, coeff_avg hh] at hav
    exact hav

end WindowBN.Box
end
