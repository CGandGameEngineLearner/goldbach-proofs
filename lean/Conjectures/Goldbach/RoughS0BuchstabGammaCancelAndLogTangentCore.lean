import Mathlib

theorem Conjectures.Goldbach.RoughS0BuchstabGammaCancelAndLogTangentCore : (by
  classical
  exact
    (∀ (u x0 x1 : ℝ),
      2 < u → 0 < x0 → x0 < x1 → x1 < 1 - 1 / u →
      let xm : ℝ := (x0 + x1) / 2
      let ym : ℝ := u * (1 - xm) - 1
      let A : ℝ := Real.log ym + (u - 1) / ym - 1
      let B : ℝ := -u / ym
      (∫ x in x0..x1, Real.log (u * (1 - x) - 1) / (x * (1 - x))) ≤
        (A * Real.log x1 - (A + B) * Real.log (1 - x1)) -
        (A * Real.log x0 - (A + B) * Real.log (1 - x0))) ∧
    (∀ (w0 w1 : ℝ),
      1 < w0 → w0 < w1 →
      let Bs : ℝ := (Real.log (w1 - 1) - Real.log (w0 - 1)) / (w1 - w0)
      let As : ℝ := Real.log (w0 - 1) - Bs * w0
      let wm : ℝ := (w0 + w1) / 2
      let Bt : ℝ := 1 / (wm - 1)
      let At : ℝ := Real.log (wm - 1) - wm / (wm - 1)
      ((As * Real.log w1 + Bs * w1) - (As * Real.log w0 + Bs * w0) ≤
        ∫ w in w0..w1, Real.log (w - 1) / w) ∧
      ((∫ w in w0..w1, Real.log (w - 1) / w) ≤
        (At * Real.log w1 + Bt * w1) - (At * Real.log w0 + Bt * w0))) ∧
    (∀ (a b t0 t1 : ℝ),
      0 < a → 0 < t0 → t0 ≤ t1 →
      (∀ t ∈ Set.Icc t0 t1, 0 < a - b * t) →
      (∫ t in t0..t1, 1 / (t * (a - b * t))) =
        (1 / a) * (Real.log (t1 / (a - b * t1)) - Real.log (t0 / (a - b * t0))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u x0 x1 hu hx0 hx01 hx1
    dsimp only
    set xm : ℝ := (x0 + x1) / 2
    set ym : ℝ := u * (1 - xm) - 1
    set A : ℝ := Real.log ym + (u - 1) / ym - 1
    set B : ℝ := -u / ym
    have hu_pos : 0 < u := by linarith
    have hx1_lt1 : x1 < 1 := by
      have : 0 < 1 / u := div_pos one_pos hu_pos
      linarith
    have hym_pos : 0 < ym := by
      have hxm_lt : xm < 1 - 1 / u := by
        dsimp only [xm]; linarith
      have : u * xm < u * (1 - 1 / u) := mul_lt_mul_of_pos_left hxm_lt hu_pos
      have : u * (1 - 1 / u) = u - 1 := by field_simp
      dsimp only [ym]; linarith
    have hpos_on : ∀ x ∈ Set.Icc x0 x1,
        0 < x ∧ 0 < 1 - x ∧ 0 < u * (1 - x) - 1 := by
      intro x hx
      refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
      have hx_lt : x < 1 - 1 / u := by linarith [hx.2]
      have : u * x < u * (1 - 1 / u) := mul_lt_mul_of_pos_left hx_lt hu_pos
      have : u * (1 - 1 / u) = u - 1 := by field_simp
      linarith
    have hmono : ∀ x ∈ Set.Icc x0 x1,
        Real.log (u * (1 - x) - 1) / (x * (1 - x)) ≤ (A + B * x) / (x * (1 - x)) := by
      intro x hx
      obtain ⟨hx_p, h1x_p, hy_p⟩ := hpos_on x hx
      have hlog : Real.log ((u * (1 - x) - 1) / ym) ≤ (u * (1 - x) - 1) / ym - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy_p hym_pos)
      rw [Real.log_div hy_p.ne' hym_pos.ne'] at hlog
      have hnum : Real.log (u * (1 - x) - 1) ≤ A + B * x := by
        have hlin : Real.log ym + ((u * (1 - x) - 1) / ym - 1) = A + B * x := by
          dsimp only [A, B]; field_simp; ring
        linarith
      exact div_le_div_of_nonneg_right hnum (mul_pos hx_p h1x_p).le
    have hcontL : ContinuousOn (fun x => Real.log (u * (1 - x) - 1) / (x * (1 - x))) (Set.Icc x0 x1) := by
      apply ContinuousOn.div
      · exact ContinuousOn.log
          ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub continuousOn_const)
          (fun x hx => (hpos_on x hx).2.2.ne')
      · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
      · intro x hx
        exact (mul_pos (hpos_on x hx).1 (hpos_on x hx).2.1).ne'
    have hcontR : ContinuousOn (fun x => (A + B * x) / (x * (1 - x))) (Set.Icc x0 x1) := by
      apply ContinuousOn.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      intro x hx
      exact (mul_pos (hpos_on x hx).1 (hpos_on x hx).2.1).ne'
    have hderiv : ∀ x ∈ Set.uIcc x0 x1,
        HasDerivAt (fun x => A * Real.log x - (A + B) * Real.log (1 - x))
          ((A + B * x) / (x * (1 - x))) x := by
      intro x hx
      rw [Set.uIcc_of_le hx01.le] at hx
      obtain ⟨hx_p, h1x_p, _⟩ := hpos_on x hx
      have h1 : HasDerivAt (fun x => A * Real.log x) (A * x⁻¹) x :=
        (Real.hasDerivAt_log hx_p.ne').const_mul A
      have h2 : HasDerivAt (fun x => (A + B) * Real.log (1 - x))
          ((A + B) * ((-1) / (1 - x))) x := by
        have hsub : HasDerivAt (fun x => 1 - x) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        exact (hsub.log h1x_p.ne').const_mul (A + B)
      convert h1.sub h2 using 1
      have hx_ne : x ≠ 0 := hx_p.ne'
      have h1x_ne : 1 - x ≠ 0 := h1x_p.ne'
      field_simp
      ring
    have hrhs : ∫ x in x0..x1, (A + B * x) / (x * (1 - x)) =
        (A * Real.log x1 - (A + B) * Real.log (1 - x1)) -
        (A * Real.log x0 - (A + B) * Real.log (1 - x0)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcontR.intervalIntegrable_of_Icc hx01.le)
    rw [← hrhs]
    exact intervalIntegral.integral_mono_on hx01.le
      (hcontL.intervalIntegrable_of_Icc hx01.le)
      (hcontR.intervalIntegrable_of_Icc hx01.le) hmono
  · intro w0 w1 hw0 hw01
    dsimp only
    set Bs : ℝ := (Real.log (w1 - 1) - Real.log (w0 - 1)) / (w1 - w0)
    set As : ℝ := Real.log (w0 - 1) - Bs * w0
    set wm : ℝ := (w0 + w1) / 2
    set Bt : ℝ := 1 / (wm - 1)
    set At : ℝ := Real.log (wm - 1) - wm / (wm - 1)
    have hw0m1 : 0 < w0 - 1 := by linarith
    have hw1m1 : 0 < w1 - 1 := by linarith
    have hwm1 : 0 < wm - 1 := by dsimp only [wm]; linarith
    have hdiff : 0 < w1 - w0 := by linarith
    have hcontL : ContinuousOn (fun w => Real.log (w - 1) / w) (Set.Icc w0 w1) := by
      apply ContinuousOn.div
      · exact ContinuousOn.log (continuousOn_id.sub continuousOn_const) (fun w hw => by linarith [hw.1])
      · exact continuousOn_id
      · intro w hw; linarith [hw.1]
    have hlin_int : ∀ (a b : ℝ),
        ∫ w in w0..w1, (a + b * w) / w = (a * Real.log w1 + b * w1) - (a * Real.log w0 + b * w0) := by
      intro a b
      have hcont : ContinuousOn (fun w => (a + b * w) / w) (Set.Icc w0 w1) :=
        ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          continuousOn_id (fun w hw => by linarith [hw.1])
      have hderiv : ∀ w ∈ Set.uIcc w0 w1,
          HasDerivAt (fun w => a * Real.log w + b * w) ((a + b * w) / w) w := by
        intro w hw
        rw [Set.uIcc_of_le hw01.le] at hw
        have hw_pos : 0 < w := by linarith [hw.1]
        have h1 : HasDerivAt (fun w => a * Real.log w) (a * w⁻¹) w :=
          (Real.hasDerivAt_log hw_pos.ne').const_mul a
        have h2 : HasDerivAt (fun w => b * w) (b * 1) w :=
          (hasDerivAt_id w).const_mul b
        convert h1.add h2 using 1
        have hw_ne : w ≠ 0 := hw_pos.ne'
        field_simp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc hw01.le)
    constructor
    · have hcontS : ContinuousOn (fun w => (As + Bs * w) / w) (Set.Icc w0 w1) :=
        ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          continuousOn_id (fun w hw => by linarith [hw.1])
      have hsec : ∀ w ∈ Set.Icc w0 w1, (As + Bs * w) / w ≤ Real.log (w - 1) / w := by
        intro w hw
        have hw_pos : 0 < w := by linarith [hw.1]
        set t : ℝ := (w - w0) / (w1 - w0)
        have ht0 : 0 ≤ t := div_nonneg (by linarith [hw.1]) hdiff.le
        have ht1 : 0 ≤ 1 - t := by
          dsimp only [t]
          have : (w - w0) / (w1 - w0) ≤ 1 := (div_le_one hdiff).mpr (by linarith [hw.2])
          linarith
        have hconc : (1 - t) * Real.log (w0 - 1) + t * Real.log (w1 - 1) ≤
            Real.log ((1 - t) * (w0 - 1) + t * (w1 - 1)) := by
          have hz : 0 < w - 1 := by linarith [hw.1]
          have harg0 : (1 - t) * (w0 - 1) + t * (w1 - 1) = w - 1 := by
            dsimp only [t]; field_simp; ring
          rw [harg0]
          have h0 := Real.log_le_sub_one_of_pos (div_pos hw0m1 hz)
          have h1 := Real.log_le_sub_one_of_pos (div_pos hw1m1 hz)
          rw [Real.log_div hw0m1.ne' hz.ne'] at h0
          rw [Real.log_div hw1m1.ne' hz.ne'] at h1
          have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 ht1)
            (mul_le_mul_of_nonneg_left h1 ht0)
          have hrhs0 : (1 - t) * ((w0 - 1) / (w - 1) - 1) + t * ((w1 - 1) / (w - 1) - 1) = 0 := by
            have hz_ne : w - 1 ≠ 0 := hz.ne'
            dsimp only [t]; field_simp; ring
          linarith
        have harg : (1 - t) * (w0 - 1) + t * (w1 - 1) = w - 1 := by
          dsimp only [t]; field_simp; ring
        have hval : (1 - t) * Real.log (w0 - 1) + t * Real.log (w1 - 1) = As + Bs * w := by
          dsimp only [t, As, Bs]; field_simp; ring
        rw [harg, hval] at hconc
        exact div_le_div_of_nonneg_right hconc hw_pos.le
      rw [← hlin_int As Bs]
      exact intervalIntegral.integral_mono_on hw01.le
        (hcontS.intervalIntegrable_of_Icc hw01.le)
        (hcontL.intervalIntegrable_of_Icc hw01.le) hsec
    · have hcontT : ContinuousOn (fun w => (At + Bt * w) / w) (Set.Icc w0 w1) :=
        ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          continuousOn_id (fun w hw => by linarith [hw.1])
      have htan : ∀ w ∈ Set.Icc w0 w1, Real.log (w - 1) / w ≤ (At + Bt * w) / w := by
        intro w hw
        have hw_pos : 0 < w := by linarith [hw.1]
        have hwm1' : 0 < w - 1 := by linarith [hw.1]
        have hlog : Real.log ((w - 1) / (wm - 1)) ≤ (w - 1) / (wm - 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hwm1' hwm1)
        rw [Real.log_div hwm1'.ne' hwm1.ne'] at hlog
        have hnum : Real.log (w - 1) ≤ At + Bt * w := by
          have hlin : Real.log (wm - 1) + ((w - 1) / (wm - 1) - 1) = At + Bt * w := by
            dsimp only [At, Bt]; field_simp; ring
          linarith
        exact div_le_div_of_nonneg_right hnum hw_pos.le
      rw [← hlin_int At Bt]
      exact intervalIntegral.integral_mono_on hw01.le
        (hcontL.intervalIntegrable_of_Icc hw01.le)
        (hcontT.intervalIntegrable_of_Icc hw01.le) htan
  · intro a b t0 t1 ha ht0 ht01 hpos
    have hcont : ContinuousOn (fun t => 1 / (t * (a - b * t))) (Set.Icc t0 t1) := by
      apply ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      intro t ht
      exact (mul_pos (show 0 < t by linarith [ht.1]) (hpos t ht)).ne'
    have hderiv : ∀ t ∈ Set.uIcc t0 t1,
        HasDerivAt (fun t => (1 / a) * (Real.log t - Real.log (a - b * t)))
          (1 / (t * (a - b * t))) t := by
      intro t ht
      rw [Set.uIcc_of_le ht01] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlin_pos : 0 < a - b * t := hpos t ht
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have h2 : HasDerivAt (fun t => Real.log (a - b * t)) ((-b) / (a - b * t)) t := by
        have hsub : HasDerivAt (fun t => a - b * t) (-b) t := by
          simpa using ((hasDerivAt_id t).const_mul b).const_sub a
        exact hsub.log hlin_pos.ne'
      convert (h1.sub h2).const_mul (1 / a) using 1
      have ha_ne : a ≠ 0 := ha.ne'
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hlin_ne : a - b * t ≠ 0 := hlin_pos.ne'
      have hlin_ne' : a - t * b ≠ 0 := by linarith
      field_simp
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc ht01)
    rw [heq]
    have ht1_pos : 0 < t1 := by linarith
    have hlin0 : 0 < a - b * t0 := hpos t0 ⟨le_rfl, ht01⟩
    have hlin1 : 0 < a - b * t1 := hpos t1 ⟨ht01, le_rfl⟩
    rw [Real.log_div ht1_pos.ne' hlin1.ne', Real.log_div ht0.ne' hlin0.ne']
    ring
