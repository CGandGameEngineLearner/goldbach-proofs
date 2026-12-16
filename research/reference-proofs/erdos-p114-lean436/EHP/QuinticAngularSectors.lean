module

public import EHP.QuinticMagnitudeWidth

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP

private theorem adjacent_interval_integrals (f : ℝ → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫⁻ x in Icc (0:ℝ) b, f x) =
      (∫⁻ x in Icc (0:ℝ) a, f x) + ∫⁻ x in Icc a b, f x := by
  have h : (∫⁻ x in Ioc (0:ℝ) b, f x) =
      (∫⁻ x in Ioc (0:ℝ) a, f x) + ∫⁻ x in Ioc a b, f x := by
    rw [←Ioc_union_Ioc_eq_Ioc ha hb,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using h

/-- All equally spaced translates of one closed interval partition the
longer interval up to finitely many endpoints. -/
theorem lintegral_Icc_integer_multiple (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 ≤ T) (m : ℕ) :
    (∫⁻ x in Icc (0:ℝ) ((m:ℝ)*T), f x) =
      ∑ i ∈ Finset.range m, ∫⁻ x in Icc (0:ℝ) T, f (x+(i:ℝ)*T) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0:ℝ)≤m*T := mul_nonneg (Nat.cast_nonneg _) hT
    have e := lintegral_Icc_translate f 0 T ((m:ℝ)*T)
    rw [zero_add,add_comm T _] at e
    rw [Nat.cast_succ,add_mul,one_mul,adjacent_interval_integrals f hm (le_add_of_nonneg_right hT),
      ih,Finset.sum_range_succ,e]

/-- One integral over a sector suffices if its integrand counts the
widths of all the rotated slices. Both phases and both coefficient
magnitudes are arbitrary; no real-coefficient hypothesis is used. -/
theorem quintic_area_as_sector_integral (α β f g : ℝ) (m : ℕ) (hm : 0<m) :
    let T := Real.pi / m
    quinticPhaseArea α β f g =
      ∫⁻ t in Icc (0:ℝ) T, ∑ i ∈ Finset.range m,
        let θ := t + (i:ℝ)*T
        quinticMagnitudeWidth α f θ |g*Real.sin (2*θ+(α+β))| := by
  let T := Real.pi/(m:ℝ)
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  have hW : Measurable W := by
    have hc : Continuous (fun z : ℝ×ℝ => cubicPhaseTest 5 α β f g z.1 z.2) := by
      unfold cubicPhaseTest; fun_prop
    exact (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
      (measurable_const (a:=(1:ℝ≥0∞))) (measurable_const (a:=(0:ℝ≥0∞)))).lintegral_prod_right
  have hsize : (m:ℝ)*T = Real.pi := by
    have hn : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    dsimp only [T]; field_simp
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, W θ) = _
  conv_lhs => rw [←hsize,lintegral_Icc_integer_multiple W T (by dsimp [T]; positivity)]
  rw [←lintegral_finsetSum (μ:=volume.restrict (Icc (0:ℝ) T))
    (f:=fun i t => W (t+(i:ℝ)*T)) (Finset.range m)
    (fun i _ => hW.comp (measurable_id.add measurable_const))]
  apply lintegral_congr
  intro t
  apply Finset.sum_congr rfl
  intro i _
  exact quintic_slice_eq_magnitude_width_scaled α β f g _

end EHP
