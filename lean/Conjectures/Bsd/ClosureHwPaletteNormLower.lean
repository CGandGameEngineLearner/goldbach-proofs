import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwPaletteNormLower : (∀ P : Conjectures.Bsd.SeedTests.Window.Palette, (1 / 2 : ℝ) ≤ P.norm) := by
  intro P
  have hp_pos : 0 < Conjectures.Bsd.SeedTests.Window.Palette.period P := Conjectures.Bsd.SeedTests.Window.Palette.period_pos P
  have hunif_univ : P.unif Set.univ = 1 := by
    change ((ENNReal.ofReal P.period)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 P.period)) Set.univ = 1
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)) ENNReal.ofReal_ne_top
  letI : MeasureTheory.IsProbabilityMeasure P.unif := ⟨hunif_univ⟩
  have hn : (1 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast Nat.one_le_of_lt P.np
  have hper : P.period ≤ 1 / 10 := by
    have hpeq : P.period = (1 / 10 : ℝ) / (P.n : ℝ) := by
      simp only [Conjectures.Bsd.SeedTests.Window.Palette.period, Conjectures.Bsd.SeedTests.Window.width]
    rw [hpeq, div_le_iff₀ (by linarith : (0 : ℝ) < (P.n : ℝ))]
    linarith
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
    have hw : (P.wrap) = fun x : ℝ => x - (toIocDiv P.period_pos 0 x : ℝ) * P.period := by
      funext x
      change toIocMod P.period_pos 0 x = _
      simp only [toIocMod, zsmul_eq_mul]
    rw [hw]
    exact measurable_id.sub (hdiv.mul measurable_const)
  have hgmeas : Measurable (fun x : ℝ => Real.exp (-P.wrap x)) :=
    Real.continuous_exp.measurable.comp hmeas_wrap.neg
  have hgint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-P.wrap x)) P.unif := by
    apply MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ))
      hgmeas.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-P.wrap x) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by linarith [hxpos x])
      _ = 1 := Real.exp_zero
  have hmono := MeasureTheory.integral_mono_of_nonneg
    (μ := P.unif) (f := fun _ : ℝ => (1 / 2 : ℝ))
    (Filter.Eventually.of_forall (fun _ => by norm_num)) hgint
    (Filter.Eventually.of_forall hpt)
  have hconst : (∫ _ : ℝ, (1 / 2 : ℝ) ∂P.unif) = (1 / 2 : ℝ) := by
    simp
  rw [hconst] at hmono
  exact hmono
