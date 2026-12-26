import Conjectures.TriangleLogSaving.Bh03.SerCore
import Conjectures.TriangleLogSaving.Bh03.Count

noncomputable section
open scoped Classical Topology
open Set MeasureTheory Filter Asymptotics

namespace BH26
variable {P : ℕ → Bool} {θ C : ℝ}

private theorem sz_err (x : ℝ) (hx : 1 ≤ x) : |total primes x - x| ≤ 1 := by
  have hx' := zero_le_one.trans hx
  rw [total_primes, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx'))]
  linarith only [Nat.lt_floor_add_one x]

private def szCut : ℝ → ℂ :=
  (Ici (1:ℝ)).indicator (fun x => ((total primes x - x : ℝ) : ℂ))

private theorem sz_mellin {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent szCut (-s) ∧ DifferentiableAt ℂ (mellin szCut) (-s) := by
  have hm : Measurable szCut := by
    have ha : Measurable (total primes) := by
      simp_rw [funext total_primes]
      exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp Nat.measurable_floor
    exact (Complex.continuous_ofReal.measurable.comp (ha.sub measurable_id)).indicator
      measurableSet_Ici
  have hb : ∀ x, ‖szCut x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ici (1:ℝ)
    · rw [szCut, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      exact sz_err x hx
    · rw [szCut, indicator_of_notMem hx, norm_zero]
      exact zero_le_one
  have hl : LocallyIntegrableOn szCut (Ioi 0) := by
    have hc : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
    exact (hc.locallyIntegrable.mono hm.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa only [norm_one] using hb x))).locallyIntegrableOn _
  have ht : szCut =O[atTop] (fun x : ℝ => x^(-(0:ℝ))) := by
    apply IsBigO.of_bound 1
    filter_upwards with x
    simpa only [neg_zero, Real.rpow_zero, norm_one, one_mul] using hb x
  have h0 : szCut =O[𝓝[>] 0] (fun x : ℝ => x^(-((-s).re-1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with x hx
    rw [szCut, indicator_of_notMem (show x ∉ Ici (1:ℝ) from not_le.mpr hx), norm_zero, zero_mul]
  have h₁ : (-s).re < 0 := by rw [Complex.neg_re]; exact neg_neg_of_pos hs
  have h₂ : (-s).re-1 < (-s).re := sub_lt_self _ zero_lt_one
  exact ⟨mellinConvergent_of_isBigO_rpow hl ht h₁ h0 h₂,
    mellin_differentiableAt_of_isBigO_rpow hl ht h₁ h0 h₂⟩

private theorem sz_cut_ker (s : ℂ) :
    (fun x : ℝ => (x : ℂ)^(-s-1) • szCut x) = (Ici (1:ℝ)).indicator (J primes s) := by
  funext x
  by_cases hx : x ∈ Ici (1:ℝ)
  · rw [szCut, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, J, mul_comm]
  · rw [szCut, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

theorem sz_regular (hr : Regular P θ C) : Regular primes θ 1 := by
  have hsub : Ici (1:ℝ) ⊆ Ioi 0 := fun x hx => mem_Ioi.mpr (zero_lt_one.trans_le hx)
  have hF : AnalyticOnNhd ℂ (F primes) {s | θ < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    have hder := (sz_mellin (s:=s) (hr.1.trans hs)).2
    have hI : DifferentiableAt ℂ (fun z => ∫ x in Ici (1:ℝ), J primes z x) s := by
      have h : (fun z => ∫ x in Ici (1:ℝ), J primes z x) =
          (fun w => mellin szCut (-w)) := by
        funext z
        rw [mellin, sz_cut_ker, setIntegral_indicator measurableSet_Ici,
          inter_eq_self_of_subset_right hsub]
      rw [h]
      exact hder.comp s differentiableAt_id.neg
    exact (differentiableAt_id.add
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hI)).differentiableWithinAt
  refine ⟨hr.1, zero_lt_one, ?_, ?_⟩
  · intro x hx
    rw [one_mul]
    exact (sz_err x hx).trans (Real.one_le_rpow hx hr.1.le)
  · intro s hs
    refine ⟨?_, hF s hs, (hr.2.2.2 s hs).2.2⟩
    have hi := (sz_mellin (s:=s) (hr.1.trans hs)).1
    rw [MellinConvergent, sz_cut_ker, integrableOn_indicator_iff
      measurableSet_Ici.nullMeasurableSet, inter_eq_self_of_subset_left hsub] at hi
    exact hi

theorem sz_eq (hθ : θ < 1/4) (hr : Regular P θ C) :
    EqOn (F primes) Z {s | θ < s.re} := by
  have hreg := sz_regular hr
  have hf : AnalyticOnNhd ℂ (F primes) {s | θ < s.re} :=
    fun s hs => (hreg.2.2.2 s hs).2.1
  have hz : AnalyticOnNhd ℂ Z {s | θ < s.re} := fun s hs => (hr.2.2.2 s hs).2.2
  have h2 : (2:ℂ) ∈ {s : ℂ | θ < s.re} := by
    change θ < (2:ℂ).re
    norm_num
    linarith only [hθ]
  apply hf.eqOn_of_preconnected_of_eventuallyEq hz (convex_halfSpace_re_gt _).isPreconnected h2
  have h : ∀ᶠ s in 𝓝 (2:ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)
  filter_upwards [h] with s hs
  have hne : s ≠ 1 := fun he => by rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs
  rw [sc_F hθ hreg hs, Z, ite_eq_right hne, ← LSeries_one_eq_riemannZeta hs]
  congr 1
  apply LSeries_congr
  intro n hn
  rw [count_primes (Nat.pos_of_ne_zero hn), Nat.cast_one]
  rfl

theorem Z_real_nonzero (hθ : θ < 1/4) (hr : Regular P θ C)
    {r : ℝ} (hr' : θ < r) (hrr : r ≤ 1) : Z r ≠ 0 := by
  let I : ℝ := ∫ x in Ici (1:ℝ), ((⌊x⌋₊ : ℝ) - x) * x^(-r-1)
  have hI : I ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ici
    intro x hx
    have hx' := zero_le_one.trans (mem_Ici.mp hx)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le hx'))
      (Real.rpow_nonneg hx' _)
  have h : (∫ x in Ici (1:ℝ), J primes r x) = (I:ℂ) := by
    rw [show (I:ℂ) = ∫ x in Ici (1:ℝ), ((((⌊x⌋₊ : ℝ) - x) * x^(-r-1) : ℝ) : ℂ)
      from integral_complex_ofReal.symm]
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    simp only [J, total_primes, Complex.ofReal_mul, Complex.ofReal_cpow (zero_le_one.trans hx),
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
  have hrp := hr.1.trans hr'
  have hpos : 0 < r + r*(r-1)*I :=
    hrp.trans_le (le_add_of_nonneg_right
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hrp.le (sub_nonpos.mpr hrr)) hI))
  rw [← sz_eq hθ hr (show (r:ℂ) ∈ {s : ℂ | θ < s.re} from hr'), F, h]
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    using (Complex.ofReal_ne_zero.mpr hpos.ne')

theorem FZ_growth (hθ : θ < 1/4) (hr : Regular P θ C) {r : ℝ} (hr' : θ < r) :
    ∃ K : ℝ, 0<K ∧ ∀ s : ℂ, r ≤ s.re →
      ‖F P s‖ ≤ K*(1+‖s‖)^2 ∧ ‖Z s‖ ≤ K*(1+‖s‖)^2 := by
  obtain ⟨K, hK, hf⟩ := sc_growth hr hr'
  obtain ⟨L, _, hz⟩ := sc_growth (sz_regular hr) hr'
  refine ⟨max K L, lt_max_of_lt_left hK, ?_⟩
  intro s hs
  rw [← sz_eq hθ hr (show s ∈ {s : ℂ | θ < s.re} from hr'.trans_le hs)]
  exact ⟨(hf s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    (hz s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem FZ_lower (hθ : θ < 1/4) (hr : Regular P θ C) :
    ∃ L : ℝ, ∀ s : ℂ, L ≤ s.re → 1 ≤ ‖F P s‖ ∧ 1 ≤ ‖Z s‖ := by
  have hf := sc_lower hθ hr (count_one P)
  have hz := sc_lower hθ (sz_regular hr) (count_one primes)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_comap.mp (hf.and hz))
  refine ⟨max L (θ+1), ?_⟩
  intro s hs
  have h : θ < s.re := lt_of_lt_of_le (lt_add_one θ) ((le_max_right _ _).trans hs)
  rw [← sz_eq hθ hr (show s ∈ {s : ℂ | θ < s.re} from h)]
  exact hL s.re ((le_max_left _ _).trans hs) s rfl

end BH26
