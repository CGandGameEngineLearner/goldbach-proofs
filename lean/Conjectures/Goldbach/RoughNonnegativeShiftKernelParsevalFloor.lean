import Mathlib

theorem Conjectures.Goldbach.RoughNonnegativeShiftKernelParsevalFloor : (by
  classical
  exact
    ∀ (H : ℕ) (w : Fin (H + 1) → ℝ),
      1 ≤ H →
      (∀ s, 0 ≤ w s) →
      let W : ℝ := ∑ s : Fin (H + 1), w s
      0 < W →
      let wHat : ℝ → ℂ := fun α =>
        ∑ s : Fin (H + 1),
          (w s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (2 * (s : ℕ) : ℝ) * α)
      (∀ β : ℝ, |β| ≤ 1 / (12 * (H : ℝ)) →
        W / 2 ≤ (wHat β).re ∧ W / 2 ≤ ‖wHat β‖) ∧
      (intervalIntegral (fun α => ‖wHat α‖ ^ 2) (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume =
          ∑ s : Fin (H + 1), (w s) ^ 2 ∧
        W ^ 2 / ((H : ℝ) + 1) ≤ ∑ s : Fin (H + 1), (w s) ^ 2) ∧
      (∀ (M : Set ℝ) (f : ℝ → ENNReal) (Im N L c1 eps0 cGM : ℝ),
        MeasurableSet M →
        M ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) →
        0 < N → 0 < L → 0 < c1 → 0 < eps0 → 0 < cGM →
        c1 * N * L ≤ Im →
        eps0 < c1 * L / 2 →
        (∀ α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) \ M, ‖wHat α‖ * Im ≤ eps0 * N * W) →
        ENNReal.ofReal (cGM * N * L / (12 * (H : ℝ))) ≤
          MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Icc (-1 / (12 * (H : ℝ))) (1 / (12 * (H : ℝ))))) f →
        MeasureTheory.lintegral (MeasureTheory.volume.restrict M)
            (fun α => f α * ENNReal.ofReal ‖wHat α‖) ≤
          ENNReal.ofReal (eps0 * N * W) →
        Set.Icc (-1 / (12 * (H : ℝ))) (1 / (12 * (H : ℝ))) ⊆ M ∧
        ENNReal.ofReal (1 / ((H : ℝ) + 1) - (eps0 / (c1 * L)) ^ 2) ≤ MeasureTheory.volume M ∧
        cGM * L / (24 * eps0) ≤ (H : ℝ))) := by
  intro H w hH hw W hW wHat
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have h_re_norm : ∀ β : ℝ, |β| ≤ 1 / (12 * (H : ℝ)) →
      W / 2 ≤ (wHat β).re ∧ W / 2 ≤ ‖wHat β‖ := by
    intro β hβ
    have hre : (wHat β).re = ∑ s : Fin (H + 1), w s * Real.cos (4 * Real.pi * (s : ℕ) * β) := by
      simp only [wHat, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have harg : (2 : ℂ) * Real.pi * Complex.I * (2 * (s : ℕ) : ℝ) * β =
          ((4 * Real.pi * (s : ℕ) * β : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    have hcos_lb : ∀ s : Fin (H + 1), (1 / 2 : ℝ) ≤ Real.cos (4 * Real.pi * (s : ℕ) * β) := by
      intro s
      have hs : ((s : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp s.isLt)
      have habs : |4 * Real.pi * (s : ℕ) * β| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * (s : ℕ))]
        calc 4 * Real.pi * (s : ℕ) * |β|
            ≤ 4 * Real.pi * (H : ℝ) * (1 / (12 * (H : ℝ))) := by
              gcongr
          _ = Real.pi / 3 := by field_simp; ring
      rw [← Real.cos_abs (4 * Real.pi * (s : ℕ) * β), ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        habs
    have h_low : W / 2 ≤ (wHat β).re := by
      rw [hre, show W / 2 = ∑ s : Fin (H + 1), w s * (1 / 2) by
        dsimp [W]; rw [← Finset.sum_mul]; ring]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcos_lb s) (hw s)
    exact ⟨h_low, h_low.trans (Complex.re_le_norm _)⟩
  have h_orth : ∀ s t : Fin (H + 1),
      intervalIntegral
        (fun α : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ) * α))
        (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume = if s = t then 1 else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst
      simp [intervalIntegral.integral_const]
      norm_num
    · have hk : ((s : ℤ) - (t : ℤ)) ≠ 0 := by
        intro h
        exact hst (Fin.ext (by omega))
      set c : ℂ := 2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ)
      have hc : c ≠ 0 := by
        simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
          Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, or_self, false_or]
        exact hk
      have h_eq : (fun α : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ) * α)) =
          fun α : ℝ => Complex.exp (c * α) := rfl
      rw [if_neg hst, h_eq, integral_exp_mul_complex hc]
      have h1 : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = 1 := by
        have : c * ((1 / 2 : ℝ) : ℂ) = (((s : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [c]; push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have h2 : Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) = 1 := by
        have : c * ((-1 / 2 : ℝ) : ℂ) = ((-((s : ℤ) - (t : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [c]; push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, h2, sub_self, zero_div]
  have h_wHat_cont : Continuous wHat := by
    dsimp [wHat]
    fun_prop
  have h_parseval :
      intervalIntegral (fun α => ‖wHat α‖ ^ 2) (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume =
        ∑ s : Fin (H + 1), (w s) ^ 2 := by
    have h_exp : ∀ α : ℝ, ((‖wHat α‖ ^ 2 : ℝ) : ℂ) =
        ∑ s : Fin (H + 1), ∑ t : Fin (H + 1),
          ((w s * w t : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ) * α) := by
      intro α
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (2 * (t : ℕ) : ℝ) * α) =
          -(2 * Real.pi * Complex.I * (2 * (t : ℕ) : ℝ) * α) := by
        simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj, show ((w s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (2 * (s : ℕ) : ℝ) * α)) *
          ((w t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (2 * (t : ℕ) : ℝ) * α))) =
          ((w s * w t : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (2 * (s : ℕ) : ℝ) * α) *
              Complex.exp (-(2 * Real.pi * Complex.I * (2 * (t : ℕ) : ℝ) * α))) by
        push_cast; ring, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have h_int_sum : ∀ (s : Finset (Fin (H + 1))) (g : Fin (H + 1) → ℝ → ℂ),
        (∀ i ∈ s, Continuous (g i)) →
        ∫ α in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ∑ i ∈ s, g i α =
          ∑ i ∈ s, ∫ α in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), g i α := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h_cont_a : Continuous (g a) := hg a (Finset.mem_insert_self a s)
        have h_cont_s : Continuous (fun α => ∑ i ∈ s, g i α) := by
          have : ∀ i ∈ s, Continuous (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
          fun_prop
        simp_rw [Finset.sum_insert ha]
        rw [MeasureTheory.integral_add
            ((h_cont_a.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
            ((h_cont_s.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self),
          ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
    have h_intC : intervalIntegral (fun α : ℝ => ((‖wHat α‖ ^ 2 : ℝ) : ℂ))
        (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume = ∑ s : Fin (H + 1), ((w s) ^ 2 : ℂ) := by
      simp_rw [h_exp]
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      rw [h_int_sum Finset.univ (fun s α => ∑ t : Fin (H + 1),
          ((w s * w t : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ) * α))
          (fun _ _ => by fun_prop)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_int_sum Finset.univ (fun t α =>
          ((w s * w t : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ) * α))
          (fun _ _ => by fun_prop)]
      have : ∑ t : Fin (H + 1),
            ∫ α in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
              ((w s * w t : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (2 * ((s : ℤ) - (t : ℤ)) : ℤ) * α) =
            ∑ t : Fin (H + 1), ((w s * w t : ℝ) : ℂ) * (if s = t then 1 else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), h_orth s t]
      rw [this]
      simp [sq]
    have h_re := congrArg Complex.re h_intC
    rw [intervalIntegral.integral_ofReal] at h_re
    simpa [Complex.ofReal_re, Complex.re_sum, sq] using h_re
  have h_cs : W ^ 2 / ((H : ℝ) + 1) ≤ ∑ s : Fin (H + 1), (w s) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) + 1)]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (H + 1)))) (f := w)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
    linarith
  have h_norm_le_W : ∀ α : ℝ, ‖wHat α‖ ≤ W := by
    intro α
    calc ‖wHat α‖
        ≤ ∑ s : Fin (H + 1), ‖(w s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (2 * (s : ℕ) : ℝ) * α)‖ :=
          norm_sum_le _ _
      _ = ∑ s : Fin (H + 1), w s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have harg : (2 : ℂ) * Real.pi * Complex.I * (2 * (s : ℕ) : ℝ) * α =
              ((4 * Real.pi * (s : ℕ) * α : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [norm_mul, Complex.norm_of_nonneg (hw s), harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨h_re_norm, ⟨h_parseval, h_cs⟩, ?_⟩
  intro M f Im N L c1 eps0 cGM hM_meas hM_sub hN hL hc1 heps0 hcGM hIm heps_lt h_off h_low h_high
  set I : Set ℝ := Set.Icc (-1 / (12 * (H : ℝ))) (1 / (12 * (H : ℝ)))
  set J : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hI_sub_J : I ⊆ J := by
    intro α hα
    have h1 : (1 / (12 * (H : ℝ)) : ℝ) ≤ 1 / 2 := by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      have : (2 : ℝ) ≤ 12 * (H : ℝ) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    exact ⟨by have := hα.1; rw [neg_div] at this ⊢; linarith, hα.2.trans h1⟩
  have hI_sub_M : I ⊆ M := by
    intro α hα
    by_contra hαM
    have hα_abs : |α| ≤ 1 / (12 * (H : ℝ)) := abs_le.mpr ⟨by have := hα.1; rw [neg_div] at this; exact this, hα.2⟩
    have hnorm_lb : W / 2 ≤ ‖wHat α‖ := (h_re_norm α hα_abs).2
    have h_ub : ‖wHat α‖ * Im ≤ eps0 * N * W := h_off α ⟨hI_sub_J hα, hαM⟩
    have h1 : (W / 2) * (c1 * N * L) ≤ ‖wHat α‖ * Im :=
      mul_le_mul hnorm_lb hIm (by positivity) (by positivity)
    have h2 : c1 * L / 2 ≤ eps0 := by
      have hNW : 0 < N * W := by positivity
      have hmul : (c1 * L / 2) * (N * W) ≤ eps0 * (N * W) := by linarith [h1, h_ub]
      exact le_of_mul_le_mul_right hmul hNW
    linarith
  have h_vol_M : ENNReal.ofReal (1 / ((H : ℝ) + 1) - (eps0 / (c1 * L)) ^ 2) ≤ MeasureTheory.volume M := by
    have h_int_J : ∫ α in J, ‖wHat α‖ ^ 2 = ∑ s : Fin (H + 1), (w s) ^ 2 := by
      rw [← h_parseval, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      exact MeasureTheory.integral_Icc_eq_integral_Ioc
    have h_int_split : ∫ α in J, ‖wHat α‖ ^ 2 =
        (∫ α in M, ‖wHat α‖ ^ 2) + ∫ α in J \ M, ‖wHat α‖ ^ 2 := by
      have h_union : M ∪ (J \ M) = J := Set.union_sdiff_cancel hM_sub
      have h_J_int : MeasureTheory.IntegrableOn (fun α => ‖wHat α‖ ^ 2) J MeasureTheory.volume :=
        (by fun_prop : Continuous fun α => ‖wHat α‖ ^ 2).continuousOn.integrableOn_compact isCompact_Icc
      have h := MeasureTheory.setIntegral_union (μ := MeasureTheory.volume)
        (s := M) (t := J \ M) disjoint_sdiff_self_right
        (measurableSet_Icc.diff hM_meas)
        (h_J_int.mono_set hM_sub)
        (h_J_int.mono_set Set.sdiff_subset)
      rwa [h_union] at h
    have h_M_fin : MeasureTheory.volume M ≠ ⊤ :=
      (lt_of_le_of_lt (MeasureTheory.measure_mono hM_sub) (by simp [J])).ne
    have h_JM_fin : MeasureTheory.volume (J \ M) ≠ ⊤ :=
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) (by simp [J])).ne
    have h_on_M : ∫ α in M, ‖wHat α‖ ^ 2 ≤ (MeasureTheory.volume M).toReal * W ^ 2 := by
      calc ∫ α in M, ‖wHat α‖ ^ 2
          ≤ ∫ _ in M, W ^ 2 :=
            MeasureTheory.setIntegral_mono_on
              ((by fun_prop : Continuous fun α => ‖wHat α‖ ^ 2).continuousOn.integrableOn_compact
                isCompact_Icc |>.mono_set hM_sub)
              (MeasureTheory.integrableOn_const (hs := h_M_fin))
              hM_meas
              (fun α _ => sq_le_sq' (by linarith [norm_nonneg (wHat α)]) (h_norm_le_W α))
        _ = (MeasureTheory.volume M).toReal * W ^ 2 := by
            simp [smul_eq_mul, MeasureTheory.measureReal_def]
    have h_on_JM : ∫ α in J \ M, ‖wHat α‖ ^ 2 ≤ (eps0 / (c1 * L)) ^ 2 * W ^ 2 := by
      have h_pt : ∀ α ∈ J \ M, ‖wHat α‖ ^ 2 ≤ (eps0 / (c1 * L)) ^ 2 * W ^ 2 := by
        intro α hα
        have h1 : ‖wHat α‖ * (c1 * N * L) ≤ eps0 * N * W :=
          (mul_le_mul_of_nonneg_left hIm (norm_nonneg _)).trans (h_off α hα)
        have h2 : ‖wHat α‖ ≤ (eps0 / (c1 * L)) * W := by
          have hc1NL : 0 < c1 * N * L := by positivity
          have : ‖wHat α‖ ≤ eps0 * N * W / (c1 * N * L) := (le_div_iff₀ hc1NL).mpr h1
          calc ‖wHat α‖ ≤ eps0 * N * W / (c1 * N * L) := this
            _ = (eps0 / (c1 * L)) * W := by field_simp
        have := sq_le_sq' (by linarith [norm_nonneg (wHat α), show 0 ≤ (eps0 / (c1 * L)) * W by positivity]) h2
        simpa [mul_pow] using this
      calc ∫ α in J \ M, ‖wHat α‖ ^ 2
          ≤ ∫ _ in J \ M, (eps0 / (c1 * L)) ^ 2 * W ^ 2 :=
            MeasureTheory.setIntegral_mono_on
              ((by fun_prop : Continuous fun α => ‖wHat α‖ ^ 2).continuousOn.integrableOn_compact
                isCompact_Icc |>.mono_set Set.sdiff_subset)
              (MeasureTheory.integrableOn_const (hs := h_JM_fin))
              (measurableSet_Icc.diff hM_meas)
              h_pt
        _ = (MeasureTheory.volume (J \ M)).toReal * ((eps0 / (c1 * L)) ^ 2 * W ^ 2) := by
            simp [smul_eq_mul, MeasureTheory.measureReal_def]
        _ ≤ 1 * ((eps0 / (c1 * L)) ^ 2 * W ^ 2) := by
            gcongr
            have hle : MeasureTheory.volume (J \ M) ≤ ENNReal.ofReal 1 := by
              calc MeasureTheory.volume (J \ M)
                  ≤ MeasureTheory.volume J := MeasureTheory.measure_mono Set.sdiff_subset
                _ = ENNReal.ofReal 1 := by simp [J, Real.volume_Icc]; norm_num
            exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) hle)
        _ = (eps0 / (c1 * L)) ^ 2 * W ^ 2 := one_mul _
    have h_ineq : (1 / ((H : ℝ) + 1) - (eps0 / (c1 * L)) ^ 2) * W ^ 2 ≤
        (MeasureTheory.volume M).toReal * W ^ 2 := by
      have h1 : W ^ 2 / ((H : ℝ) + 1) ≤
          (MeasureTheory.volume M).toReal * W ^ 2 + (eps0 / (c1 * L)) ^ 2 * W ^ 2 := by
        linarith [h_cs, h_int_J, h_int_split, h_on_M, h_on_JM]
      have h2 : (1 / ((H : ℝ) + 1) - (eps0 / (c1 * L)) ^ 2) * W ^ 2 =
          W ^ 2 / ((H : ℝ) + 1) - (eps0 / (c1 * L)) ^ 2 * W ^ 2 := by ring
      linarith [h1, h2]
    have h_real : 1 / ((H : ℝ) + 1) - (eps0 / (c1 * L)) ^ 2 ≤ (MeasureTheory.volume M).toReal :=
      le_of_mul_le_mul_right h_ineq (by positivity : 0 < W ^ 2)
    rw [← ENNReal.ofReal_toReal h_M_fin]
    exact ENNReal.ofReal_le_ofReal h_real
  have h_H_lb : cGM * L / (24 * eps0) ≤ (H : ℝ) := by
    have h_chain : ENNReal.ofReal (cGM * N * L / (12 * (H : ℝ)) * (W / 2)) ≤
        ENNReal.ofReal (eps0 * N * W) := by
      calc ENNReal.ofReal (cGM * N * L / (12 * (H : ℝ)) * (W / 2))
          = ENNReal.ofReal (cGM * N * L / (12 * (H : ℝ))) * ENNReal.ofReal (W / 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ (∫⁻ α in I, f α) * ENNReal.ofReal (W / 2) :=
            mul_le_mul_of_nonneg_right h_low zero_le
        _ = ∫⁻ α in I, f α * ENNReal.ofReal (W / 2) := by
            have := MeasureTheory.lintegral_const_mul' (μ := MeasureTheory.volume.restrict I)
              (ENNReal.ofReal (W / 2)) f ENNReal.ofReal_ne_top
            simpa only [mul_comm] using this.symm
        _ ≤ ∫⁻ α in I, f α * ENNReal.ofReal ‖wHat α‖ :=
            MeasureTheory.lintegral_mono_ae <|
              (MeasureTheory.ae_restrict_mem measurableSet_Icc).mono fun α hα =>
                mul_le_mul_of_nonneg_left
                  (ENNReal.ofReal_le_ofReal
                    (h_re_norm α (abs_le.mpr ⟨by have := hα.1; rw [neg_div] at this; exact this, hα.2⟩)).2)
                  zero_le
        _ ≤ ∫⁻ α in M, f α * ENNReal.ofReal ‖wHat α‖ :=
            MeasureTheory.lintegral_mono_set hI_sub_M
        _ ≤ ENNReal.ofReal (eps0 * N * W) := h_high
    have h_real : cGM * N * L / (12 * (H : ℝ)) * (W / 2) ≤ eps0 * N * W :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_chain
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 24 * eps0)]
    have h_mul : cGM * N * L * W ≤ eps0 * N * W * (24 * (H : ℝ)) := by
      have : cGM * N * L * W / (24 * (H : ℝ)) ≤ eps0 * N * W := by
        convert h_real using 1; ring
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (H : ℝ))] at this
    have hNW : 0 < N * W := by positivity
    have hmul : (cGM * L) * (N * W) ≤ ((H : ℝ) * (24 * eps0)) * (N * W) := by linarith [h_mul]
    exact le_of_mul_le_mul_right hmul hNW
  exact ⟨hI_sub_M, h_vol_M, h_H_lb⟩
