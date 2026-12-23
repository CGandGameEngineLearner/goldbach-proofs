import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

open Conjectures.Bsd.SeedTests.Window MeasureTheory

theorem Conjectures.Bsd.ClosureHwPaletteChargeBankBound : (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X d : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two), 0 ≤ P.charge X d a ∧ P.charge X d a ≤ (Real.exp (d / 2) + Real.exp (-d / 2)) * (Conjectures.Bsd.SeedTests.Window.bank X) ^ 2) := by
  classical
    intro P X d a
    have hw : width = (1 : ℝ) / 10 := rfl
    have hbank : 0 ≤ bank X := by unfold bank; positivity
    have hp_pos : 0 < P.period := P.period_pos
    have hunif_univ : P.unif Set.univ = 1 := by
      change ((ENNReal.ofReal P.period)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 P.period)) Set.univ = 1
      rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)) ENNReal.ofReal_ne_top
    letI : MeasureTheory.IsProbabilityMeasure P.unif := ⟨hunif_univ⟩
    have hn : (1 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast Nat.one_le_of_lt P.np
    have hper : P.period ≤ 1 / 10 := by
      have hpeq : P.period = (1 / 10 : ℝ) / (P.n : ℝ) := by
        simp only [Palette.period, width]
      rw [hpeq, div_le_iff₀ (by linarith : (0 : ℝ) < (P.n : ℝ))]
      linarith
    have hper_le : P.period ≤ width := by rw [hw]; exact hper
    have hxpos : ∀ x : ℝ, 0 < P.wrap x := by
      intro x
      have hxmem : P.wrap x ∈ Set.Ioc (0 : ℝ) (0 + P.period) := toIocMod_mem_Ioc P.period_pos 0 x
      simpa only [Set.mem_Ioc, zero_add] using hxmem.1
    have hpt : ∀ x : ℝ, (1 / 2 : ℝ) ≤ Real.exp (-P.wrap x) := by
      intro x
      have hxmem : P.wrap x ∈ Set.Ioc (0 : ℝ) (0 + P.period) := toIocMod_mem_Ioc P.period_pos 0 x
      have hx2 : P.wrap x ≤ P.period := by simpa only [Set.mem_Ioc, zero_add] using hxmem.2
      have he := Real.add_one_le_exp (-P.wrap x)
      linarith
    have hcast : Measurable (fun z : ℤ => (z : ℝ)) := Measurable.of_discrete
    have hdiv : Measurable (fun x : ℝ => (toIocDiv P.period_pos 0 x : ℝ)) := by
      have hfl : Measurable (fun x : ℝ => (-⌊(0 + P.period - x) / P.period⌋ : ℤ)) := by fun_prop
      have hc := hcast.comp hfl
      convert hc using 1
      funext x
      rw [toIocDiv_eq_neg_floor P.period_pos 0 x]
      simp
    have hmeas_wrap : Measurable (P.wrap) := by
      have hw' : (P.wrap) = fun x : ℝ => x - (toIocDiv P.period_pos 0 x : ℝ) * P.period := by
        funext x
        change toIocMod P.period_pos 0 x = _
        simp only [toIocMod, zsmul_eq_mul]
      rw [hw']
      exact measurable_id.sub (hdiv.mul measurable_const)
    have hgmeas : Measurable (fun x : ℝ => Real.exp (-P.wrap x)) :=
      Real.continuous_exp.measurable.comp hmeas_wrap.neg
    have hgint : Integrable (fun x : ℝ => Real.exp (-P.wrap x)) P.unif := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) hgmeas.aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-P.wrap x) ≤ Real.exp 0 :=
            Real.exp_le_exp.mpr (by linarith [hxpos x])
        _ = 1 := Real.exp_zero
    have hnorm : (1 / 2 : ℝ) ≤ P.norm := by
      have hmono := integral_mono_of_nonneg
        (μ := P.unif) (f := fun _ : ℝ => (1 / 2 : ℝ))
        (Filter.Eventually.of_forall (fun _ => by norm_num)) hgint
        (Filter.Eventually.of_forall hpt)
      have hconst : (∫ _ : ℝ, (1 / 2 : ℝ) ∂P.unif) = (1 / 2 : ℝ) := by simp
      rw [hconst] at hmono
      exact hmono
    have hnorm_pos : 0 < P.norm := lt_of_lt_of_le (by norm_num) hnorm
    have hf_pos (x : ℝ) : 0 < P.f x := by
      unfold Palette.f
      exact div_pos (Real.exp_pos _) hnorm_pos
    have hf_le (x : ℝ) : P.f x ≤ 2 := by
      unfold Palette.f
      apply (div_le_iff₀ hnorm_pos).mpr
      have he1 : Real.exp (-P.wrap x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hxpos x).le)
      linarith
    have hexp_lt_two {e : ℝ} (he : e ≤ 0.54) : Real.exp e < 2 :=
      (Real.exp_le_exp.mpr he).trans_lt <|
        (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)
    have hz_pos (x : ℝ) : 0 < P.z x := by
      unfold Palette.z
      exact Real.exp_pos _
    have hz_le (x : ℝ) : P.z x ≤ 2 := by
      unfold Palette.z
      apply (hexp_lt_two ?_).le
      have hxmem : P.wrap x ∈ Set.Ioc (0 : ℝ) (0 + P.period) := toIocMod_mem_Ioc P.period_pos 0 x
      have hx2 : P.wrap x ≤ P.period := by simpa only [Set.mem_Ioc, zero_add] using hxmem.2
      linarith
    have hfb0 (st : Style) : 0 ≤ P.fb X st := by
      have h2 : 0 ≤ P.b X st := mul_nonneg hbank (hz_pos st.1).le
      exact mul_nonneg (hf_pos st.1).le h2
    have hfb_le (st : Style) : P.fb X st ≤ 4 * bank X := by
      have hb_le : P.b X st ≤ 2 * bank X := by
        calc P.b X st = bank X * P.z st.1 := rfl
          _ ≤ bank X * 2 := mul_le_mul_of_nonneg_left (hz_le _) hbank
          _ = 2 * bank X := by ring
      have hb0 : 0 ≤ P.b X st := mul_nonneg hbank (hz_pos st.1).le
      calc P.fb X st = P.f st.1 * P.b X st := rfl
        _ ≤ 2 * (2 * bank X) := mul_le_mul (hf_le st.1) hb_le hb0 (by norm_num)
        _ = 4 * bank X := by ring
    have hm_fbat (b : Style) : Measurable (fun z : ℝ => P.fb X (P.atStyle z b)) := by
      have hmw := hmeas_wrap
      unfold Palette.fb Palette.b Palette.f Palette.z Palette.atStyle
      fun_prop

    have hmgen (b : Style) (g : ℝ → ℝ) (hgmeas : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
        (hg2 : ∀ z ∈ Set.Ioc (0 : ℝ) width, g z ≤ 2) :
        0 ≤ P.moment X b g ∧ P.moment X b g ≤ bank X := by
      have hpoint : ∀ z ∈ Set.Ioc (0 : ℝ) width, P.fb X (P.atStyle z b) * g z ≤ 8 * bank X := by
        intro z hz
        calc P.fb X (P.atStyle z b) * g z ≤ (4 * bank X) * 2 :=
              mul_le_mul (hfb_le _) (hg2 z hz) (hg0 z) (mul_nonneg (by norm_num) hbank)
          _ = 8 * bank X := by ring
      have hInt : IntegrableOn (fun z : ℝ => P.fb X (P.atStyle z b) * g z) (Set.Ioc 0 width) := by
        refine Integrable.mono' (integrableOn_const (C := (8 * bank X)) (hs := measure_Ioc_lt_top.ne))
          ((hm_fbat b).mul hgmeas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfb0 _) (hg0 z))]
        exact hpoint z hz
      have hpos : 0 ≤ P.moment X b g := by
        unfold Palette.moment
        exact setIntegral_nonneg measurableSet_Ioc (fun z _ => mul_nonneg (hfb0 _) (hg0 z))
      have hup : P.moment X b g ≤ bank X := by
        calc P.moment X b g = ∫ z in Set.Ioc (0 : ℝ) width, P.fb X (P.atStyle z b) * g z := rfl
          _ ≤ ∫ _z in Set.Ioc (0 : ℝ) width, (8 * bank X) :=
              setIntegral_mono_on hInt (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpoint
          _ = width * (8 * bank X) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num [hw]), sub_zero]
          _ ≤ bank X := by rw [hw]; linarith
      exact ⟨hpos, hup⟩
    have hm1 := hmgen a.1 (fun z : ℝ => Real.exp (-z / 2)) (by fun_prop)
      (fun z => (Real.exp_pos _).le)
      (by intro z hz; have hz1 : 0 < z := hz.1; exact (hexp_lt_two (by linarith)).le)
    have hm2 := hmgen a.2 (fun z : ℝ => Real.exp (z / 2)) (by fun_prop)
      (fun z => (Real.exp_pos _).le)
      (by
        intro z hz
        have hz2 : z ≤ width := hz.2
        exact (hexp_lt_two (by linarith [hper_le, hw])).le)
    have hm3 := hmgen a.1 (fun z : ℝ => Real.exp (z / 2)) (by fun_prop)
      (fun z => (Real.exp_pos _).le)
      (by
        intro z hz
        have hz2 : z ≤ width := hz.2
        exact (hexp_lt_two (by linarith [hper_le, hw])).le)
    have hm4 := hmgen a.2 (fun z : ℝ => Real.exp (-z / 2)) (by fun_prop)
      (fun z => (Real.exp_pos _).le)
      (by intro z hz; have hz1 : 0 < z := hz.1; exact (hexp_lt_two (by linarith)).le)
    set A := P.moment X a.1 (fun z : ℝ => Real.exp (-z / 2)) with hAdef
    set B := P.moment X a.2 (fun z : ℝ => Real.exp (z / 2)) with hBdef
    set C := P.moment X a.1 (fun z : ℝ => Real.exp (z / 2)) with hCdef
    set D := P.moment X a.2 (fun z : ℝ => Real.exp (-z / 2)) with hDdef
    have hA0 : 0 ≤ A := by rw [hAdef]; exact hm1.1
    have hB0 : 0 ≤ B := by rw [hBdef]; exact hm2.1
    have hC0 : 0 ≤ C := by rw [hCdef]; exact hm3.1
    have hD0 : 0 ≤ D := by rw [hDdef]; exact hm4.1
    have hA2 : A ≤ bank X := by rw [hAdef]; exact hm1.2
    have hB2 : B ≤ bank X := by rw [hBdef]; exact hm2.2
    have hC2 : C ≤ bank X := by rw [hCdef]; exact hm3.2
    have hD2 : D ≤ bank X := by rw [hDdef]; exact hm4.2
    have hch : P.charge X d a = Real.exp (d / 2) * (A * B) + Real.exp (-d / 2) * (C * D) := by
      rw [hAdef, hBdef, hCdef, hDdef]; rfl
    have hAB : A * B ≤ bank X ^ 2 := by
      calc A * B ≤ bank X * bank X := mul_le_mul hA2 hB2 hB0 hbank
        _ = bank X ^ 2 := by ring
    have hCD : C * D ≤ bank X ^ 2 := by
      calc C * D ≤ bank X * bank X := mul_le_mul hC2 hD2 hD0 hbank
        _ = bank X ^ 2 := by ring
    rw [hch]
    constructor
    · exact add_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hA0 hB0))
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 hD0))
    · refine (add_le_add (mul_le_mul_of_nonneg_left hAB (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hCD (Real.exp_pos _).le)).trans (le_of_eq (by ring))
