import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbProduct

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set Filter Topology

variable {n m : ℕ} {A r t : ℝ}

/- Above the threshold the two endpoint values control the entire range. -/
def envelope (A r t : ℝ) :=
  if (Z+1)*r < t then max (Real.log (t-Z*r) ^ 2) (Real.log (t+Z*r) ^ 2)
  else budget (A+Z*r) r

lemma envelope_meas (A r : ℝ) : Measurable (envelope A r) := by
  unfold envelope
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_id.sub measurable_const).log.pow_const 2).max
      ((measurable_id.add measurable_const).log.pow_const 2)) measurable_const

lemma envelope_nn (A r t : ℝ) : 0 ≤ envelope A r t := by
  unfold envelope
  split
  · exact le_max_of_le_left (sq_nonneg _)
  exact budget_nn _ _

lemma intermediate {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    Real.log b ^ 2 ≤ max (Real.log a ^ 2) (Real.log c ^ 2) := by
  rcases le_total (Real.log b) 0 with h|h
  · have hh := Real.log_le_log ha hab
    exact le_max_of_le_left (by nlinarith)
  exact le_max_of_le_right (pow_le_pow_left₀ h (Real.log_le_log (ha.trans_le hab) hbc) 2)

lemma envelope_le (hr : 0 < r) (ht : t ≤ A) :
    envelope A r t ≤ budget (A+Z*r) r := by
  have hz := mul_pos Zp hr
  have aux (x : ℝ) (hl : r ≤ x) (hu : x ≤ A+Z*r) :
      Real.log x ^ 2 ≤ budget (A+Z*r) r := by
    unfold budget
    rcases le_total (Real.log x) 0 with h₃|h₃
    · have := Real.log_le_log hr hl
      nlinarith [sq_nonneg (A+Z*r),sq_nonneg (Real.log r),tail_nn]
    have := Real.log_le_sub_one_of_pos (hr.trans_le hl)
    nlinarith [sq_nonneg (Real.log r),tail_nn]
  unfold envelope
  split
  · exact max_le (aux _ (by linarith) (by linarith)) (aux _ (by linarith) (by linarith))
  exact le_rfl

lemma envelope_int {f : Y → ℂ} (hr : 0 < r) (hm : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ A) : Integrable (fun y => envelope A r ‖f y‖) μ := by
  refine Integrable.of_bound ((envelope_meas _ _).comp hm.norm).aestronglyMeasurable
    (budget (A+Z*r) r) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (envelope_nn _ _ _)]
  exact envelope_le hr (hb y)

lemma envelope_limit (A : ℝ) (ht : 0 < t) :
    Tendsto (fun r => envelope A r t) (𝓝 0) (𝓝 (Real.log t ^ 2)) := by
  have h : ContinuousAt (fun r => max (Real.log (t-Z*r) ^ 2) (Real.log (t+Z*r) ^ 2)) 0 := by
    fun_prop (disch := simpa using ht.ne')
  have h' : ∀ᶠ r : ℝ in 𝓝 0, (Z+1)*r < t :=
    (show Continuous (fun r : ℝ => (Z+1)*r) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using ht))
  have hl : Tendsto (fun r => max (Real.log (t-Z*r) ^ 2) (Real.log (t+Z*r) ^ 2))
      (𝓝 0) (𝓝 (Real.log t ^ 2)) := by simpa using h.tendsto
  exact hl.congr' (h'.mono fun r hr => (ite_eq_left hr).symm)

lemma row {a : ℂ} {b : Fin m → ℂ} (hr : 0 < r) (ha : ‖a‖ ≤ A)
    (h : ∃ i, r ≤ ‖b i‖) (hu : (∑ i, ‖b i‖) ≤ Z*r) :
    moment (samples m) (perturbSum a b) (envelope A r ‖a‖) := by
  have hd (w : Samples m) := abs_le.mp ((perturbSum_dist a b w).trans hu)
  have hs := perturbSum_budget hr (a := a) (M := A+Z*r)
    (fun w => by linarith [(hd w).2]) h
  unfold envelope
  split
  · rename_i hbig
    refine ⟨hs.1,hs.2.1,?_⟩
    let C := max (Real.log (‖a‖-Z*r)^2) (Real.log (‖a‖+Z*r)^2)
    calc
      _ ≤ ∫ _w, C ∂(samples m) :=
        integral_mono hs.2.1 (integrable_const _) fun w =>
          intermediate (by linarith) (by linarith [(hd w).1]) (by linarith [(hd w).2])
      _ = C := by simp
  exact hs

lemma chart_sum (f : Fin m → Y → ℂ) (h : ∀ i, Chart n (f i)) :
    Chart n (fun y => ∑ i, f i y) := by
  suffices ∀ s : Finset (Fin m), Chart n (fun y => ∑ i ∈ s, f i y) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Chart.zero (n := n))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma moment.exists_le {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {ρ : Measure X} {σ : Measure W} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {g : X × W → ℂ} {D : ℝ} (h : moment (ρ.prod σ) g D) :
    ∃ x, moment σ (fun y => g (x,y)) D := by
  obtain ⟨hp,hj,hL⟩ := h
  have hn := (Measure.ae_ae_of_ae_prod hp).and hj.prod_right_ae
  obtain ⟨w,hw,hw'⟩ := exists_notMem_null_le_integral hj.integral_prod_left (ae_iff.mp hn)
  have hw₀ := not_not.mp hw
  rw [← integral_prod _ hj] at hw'
  exact ⟨w,hw₀.1,hw₀.2,hw'.trans hL⟩

lemma select {f : Y → ℂ} {b : Fin m → Y → ℂ} (hr : 0 < r)
    (hf : Chart n f) (hm : Measurable f) (hb : ∀ y, ‖f y‖ ≤ A)
    (hc : ∀ i, Chart n (b i)) (hbm : ∀ i, Measurable (b i))
    (h : ∀ y, ∃ i, r ≤ ‖b i y‖) (hu : ∀ y, (∑ i, ‖b i y‖) ≤ Z*r) :
    ∃ S : Y → ℂ, Chart n S ∧ Measurable S ∧ (∀ y, ‖S y‖ ≤ A+Z*r) ∧
      moment μ S (∫ y, envelope A r ‖f y‖ ∂μ) := by
  let g (p : Samples m × Y) := perturbSum (f p.2) (fun i => b i p.2) p.1
  have gm : Measurable g :=
    (hm.comp measurable_snd).add (Finset.measurable_fun_sum _ fun i _ =>
      (coef_meas.comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((hbm i).comp measurable_snd))
  have hmom := product_moment (ρ := samples m) (σ := μ) (h := g)
    (L := fun y => envelope A r ‖f y‖) gm (envelope_int hr hm hb)
    (fun y => row (a := f y) (b := fun i => b i y) hr (hb y) (h y) (hu y))
  obtain ⟨w,hw⟩ := hmom.exists_le
  refine ⟨fun y => g (w,y),?_,?_,?_,hw⟩
  · exact hf.add (chart_sum (fun i y => coef (w i)*b i y) (fun i => (hc i).smul _))
  · exact gm.comp ((measurable_const (a := w)).prodMk measurable_id)
  intro y
  have hh := (abs_le.mp ((perturbSum_dist (f y) (fun i => b i y) w).trans (hu y))).2
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add (hb y) le_rfl)

def localPeak (n : ℕ) (r : ℝ) (z y : Y) := ((2*r:ℝ):ℂ) * peak n z y

lemma localPeak_norm (hr : 0 < r) (n : ℕ) (z y : Y) :
    ‖localPeak n r z y‖ = 2*r*‖peak n z y‖ := by
  rw [localPeak,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma localPeak_sum (hn : 1 ≤ n) {s : Finset Y} (hs : Sep n s) (hr : 0 < r) (y : Y) :
    (∑ z ∈ s, ‖localPeak n r z y‖) ≤ Z*r := by
  have hi := (ci (weight_cont 1 n y)).const_mul (Real.exp 22*r)
  have ht := pack_cap hn hs hi (fun t => mul_nonneg (by positivity)
    (weight_pos _ _ _ _).le) (fun z => ‖localPeak n r z y‖) (by
      intro z t hzt
      rw [localPeak_norm hr]
      refine (mul_le_mul_of_nonneg_left (peak_le n z y) (by positivity)).trans ?_
      rw [weight]
      calc
        _ ≤ Real.exp 1*r*Real.exp (-scaled n z y ^ 2/8) := by
          gcongr
          linarith [Real.add_one_le_exp 1]
        _ ≤ Real.exp 22*r*Real.exp (-scaled n y t / 1) := by
          rw [mul_right_comm (Real.exp 22),mul_right_comm (Real.exp 1),
            ← Real.exp_add,← Real.exp_add]
          apply mul_le_mul_of_nonneg_right _ hr.le
          rw [Real.exp_le_exp]
          nlinarith [st n y z t,sc n y z,sq_nonneg (scaled n z y-4)])
  rw [integral_const_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (weight_mass (by norm_num : (0:ℝ) < 1) hn y) (by positivity)) (by positivity)).trans_eq ?_)
  have := np hn
  unfold Z
  field_simp

theorem perturb (hn : 1 ≤ n) (hr : 0 < r) {f : Y → ℂ}
    (hf : Chart n f) (hm : Measurable f) (hb : ∀ y, ‖f y‖ ≤ A) :
    ∃ S : Y → ℂ, Chart n S ∧ Measurable S ∧ (∀ y, ‖S y‖ ≤ A+Z*r) ∧
      (∀ᵐ y ∂μ, 0 < ‖S y‖) ∧ Integrable (fun y => Real.log ‖S y‖ ^ 2) μ ∧
      (∫ y, Real.log ‖S y‖ ^ 2 ∂μ) ≤ ∫ y, envelope A r ‖f y‖ ∂μ := by
  obtain ⟨s,hs,hc⟩ := net hn
  let b (i : Fin s.card) := localPeak n r (s.equivFin.symm i).val
  apply select (b := b) hr hf hm hb
  · exact fun i => (peak_chart n _).smul _
  · exact fun i => measurable_const.mul (peak_meas n _)
  · intro y
    obtain ⟨z,hz,hzy⟩ := hc y
    refine ⟨s.equivFin ⟨z,hz⟩,?_⟩
    simp only [b, Equiv.symm_apply_apply, localPeak_norm hr]
    nlinarith [peak_near hn (show scaled n z y ≤ 1 by rw [sc]; exact hzy)]
  intro y
  have ht := s.equivFin.symm.sum_comp (fun i : ↥s => ‖localPeak n r i.val y‖)
  refine ht.trans_le ?_
  rw [Finset.univ_eq_attach, Finset.sum_attach s (fun z => ‖localPeak n r z y‖)]
  exact localPeak_sum hn hs hr y

end GLim.Perturbation
end
