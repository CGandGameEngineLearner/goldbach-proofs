import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.AssemblyHelpers

/- Adapted for the quarter exponent from BH04.AssemblyAnalytic by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction


lemma reg_of_A_bd (P : ℕ → Bool) (hA_bd : ∀ x : ℝ, 1 ≤ x → |A P x - x| ≤ 2 * x ^ ((1:ℝ)/4)) :
    regular P (1 / 4) 2 := by
  have hA_m : Measurable (A P) := by
    have hmono : Monotone (A P) := fun x y hxy => by
      unfold A
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
        fun _ _ _ => Nat.cast_nonneg _
    exact hmono.measurable
  have hJ_int : ∀ s : ℂ, 1 / 4 < s.re → IntegrableOn (J P s) (Set.Ici (1 : ℝ)) := fun s hs => by
    have hr := ((integrableOn_Ioi_rpow_of_lt (by linarith : (1:ℝ)/4 - s.re - 1 < -1)
      (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul 2
    have hm : AEStronglyMeasurable (J P s) (volume.restrict (Set.Ici (1 : ℝ))) :=
      ((Complex.continuous_ofReal.measurable.comp (hA_m.sub measurable_id)).aestronglyMeasurable).mul
        ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
          Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x))).aestronglyMeasurable measurableSet_Ici)
    refine hr.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
    unfold J; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc |A P x - x| * x ^ (-s - 1).re ≤ (2 * x ^ ((1:ℝ)/4)) * x ^ (-s.re - 1) := by
          simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; gcongr; exact hA_bd x hx1
      _ = 2 * x ^ ((1:ℝ)/4 - s.re - 1) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
  have hF_an : ∀ s : ℂ, 1 / 4 < s.re → AnalyticAt ℂ (F P) s := fun s hs => by
    have hdiff_g : ∀ s0 : ℂ, 1 / 4 < s0.re →
        DifferentiableAt ℂ (fun z => ∫ x in Set.Ici (1 : ℝ), J P z x) s0 := fun s0 hs0 => by
      set δ : ℝ := (s0.re - 1 / 4) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ici (1 : ℝ)))
        (F := fun z x => J P z x)
        (F' := fun z x => ((A P x - x : ℝ) : ℂ) * (-Complex.log (x : ℂ) * (x : ℂ) ^ (-z - 1)))
        (bound := fun x => 2 * (Real.log x * x ^ (-1 - δ)))
        (s := Metric.ball s0 δ) (Metric.ball_mem_nhds s0 hδ)
        (Filter.Eventually.of_forall fun z =>
          ((Complex.continuous_ofReal.measurable.comp (hA_m.sub measurable_id)).aestronglyMeasurable).mul
            ((ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
              Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x))).aestronglyMeasurable measurableSet_Ici))
        (hJ_int s0 hs0)
        (((Complex.continuous_ofReal.measurable.comp (hA_m.sub measurable_id)).aestronglyMeasurable).mul
          ((ContinuousOn.neg (ContinuousOn.clog Complex.continuous_ofReal.continuousOn fun x hx =>
            Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x)))).mul
            (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx =>
              Or.inl (by simpa using (by linarith [Set.mem_Ici.mp hx] : 0 < x))) |>.aestronglyMeasurable measurableSet_Ici))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx z hz
          have hx1 : 1 ≤ x := hx; have hx0 : 0 < x := by linarith
          have hzre : 1 / 4 + δ ≤ z.re := by
            have := (Complex.abs_re_le_norm (z - s0)).trans (mem_ball_iff_norm.mp hz).le
            simp only [Complex.sub_re] at this
            linarith [(abs_le.mp this).1, show δ = (s0.re - 1 / 4) / 2 from rfl]
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            ← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hx1),
            Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
          calc |A P x - x| * (Real.log x * x ^ (-z.re - 1))
              ≤ (2 * x ^ ((1:ℝ)/4)) * (Real.log x * x ^ (-(1 / 4 + δ) - 1)) := by
                refine mul_le_mul (hA_bd x hx1) (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.log_nonneg hx1))
                  (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hx0.le _))
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
            _ = 2 * (Real.log x * (x ^ ((1:ℝ)/4) * x ^ (-(1 / 4 + δ) - 1))) := by ring
            _ = 2 * (Real.log x * x ^ (-1 - δ)) := by rw [← Real.rpow_add hx0]; congr 3; ring)
        ((integrable_log_rpow_Ici hδ).const_mul 2)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx z _
          have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
          have hcp : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 1))
              (-Complex.log (x : ℂ) * (x : ℂ) ^ (-z - 1)) z := by
            have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
            have heq : (fun w : ℂ => (x : ℂ) ^ (-w - 1)) = fun w => Complex.exp (Complex.log (x : ℂ) * (-w - 1)) := by
              ext w; rw [Complex.cpow_def_of_ne_zero hx_ne]
            rw [heq]
            refine (((hasDerivAt_id z).neg.sub_const 1).const_mul (Complex.log (x : ℂ)) |>.cexp).congr_deriv ?_
            rw [← Complex.cpow_def_of_ne_zero hx_ne, show (-id) z = -z from rfl]; ring
          exact hcp.const_mul _)
      exact hd.2.differentiableAt
    have hdiff_F : ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ (F P) z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s ∈ {z : ℂ | 1 / 4 < z.re} from hs)] with z hz
      exact differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul (hdiff_g z hz))
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr hdiff_F
  exact ⟨by norm_num, by norm_num, hA_bd, fun s hs => ⟨hJ_int s hs, hF_an s hs, analyticAt_Z⟩⟩

end Quarter
end
