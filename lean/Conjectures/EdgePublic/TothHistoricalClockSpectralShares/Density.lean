import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.DensityMoments

noncomputable section
open RefreshPath MeasureTheory Usha414
open scoped Classical
namespace HC10

theorem density {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (g : Y → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    let mean := fun h : Y → ℝ => ∫ θ, h (P θ) ∂ν
    let gc := fun x => g x - mean g
    let v := mean (fun x => (gc x)^2)
    0 < v → ∃ w : ℝ → ℝ, (∀ x, 0 ≤ w x) ∧ IntegrableOn w (Set.Icc (0:ℝ) 2) ∧
      (∀ n : ℕ, mean (fun x => gc x*(kernel^[n] gc) x)/v = ∫ s in (0:ℝ)..2, (1-s)^n*w s) ∧
      (∫ s in (0:ℝ)..2, w s) = 1 ∧
      ∀ n : ℕ, mean (fun x => gc x*((op p)^[n] g) x) = v * ∫ s in (0:ℝ)..2, (1-p*s)^n*w s := by
  intro mean gc v hv
  have hs : ∀ᵐ θ ∂ν, State (P θ) := initial_states hu hlaw hPP
  have hcol : Col g := ⟨hg.comp measurable_subtype_coe, fun x _ => hb x⟩
  have hi := colIntegrable hcol hP hs
  have hci : Integrable (fun θ => gc (P θ)) ν := hi.sub (integrable_const (mean g))
  have hm : Measurable gc := hg.sub measurable_const
  have hz : (∫ θ, gc (P θ) ∂ν) = 0 := by
    unfold gc
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hsq : Integrable (fun θ => gc (P θ)^2) ν := by
    refine Integrable.of_bound ((hm.comp hP).pow_const 2).aestronglyMeasurable
      ((1+|mean g|)^2) ?_
    refine ae_of_all _ fun θ => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add_left (hb _) _)) _
  obtain ⟨w, hw, hwi, hwm⟩ := TothP3.toth_centered_spectral_density_main
    hU hP hu hlaw hPP gc hm hz hsq
  have hvw : v = ∫ s in (0:ℝ)..2, w s := by
    simpa only [v, mean, pow_zero, one_mul, Function.iterate_zero_apply, sq] using hwm 0
  have hk (k : ℕ) : (∫ θ, gc (P θ) * (kernel^[k] g) (P θ) ∂ν) =
      ∫ s in (0:ℝ)..2, (1-s)^k * w s :=
    (Density.correlation_center hP hs hci hcol hz (a := mean g) rfl k).symm.trans (hwm k)
  refine ⟨fun s => w s / v, fun s => div_nonneg (hw s) hv.le, hwi.div_const v, ?_, ?_, ?_⟩
  · intro n
    unfold mean
    rw [hwm n, ← intervalIntegral.integral_div]
    simp only [mul_div_assoc]
  · rw [intervalIntegral.integral_div, ← hvw, div_self hv.ne']
  · intro n
    have h := Density.mixed_moment hP hs hci hp.le hp' hcol hwi hk n 0
    simp only [Function.iterate_zero_apply, Density.moment, pow_zero, mul_one] at h
    unfold mean
    simp only [← mul_div_assoc, intervalIntegral.integral_div]
    rw [h, mul_div_assoc, mul_div_cancel₀ _ hv.ne']

end HC10
end
