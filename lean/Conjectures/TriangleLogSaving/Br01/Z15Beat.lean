import Conjectures.TriangleLogSaving.Br01.Z14Remove
import Conjectures.TriangleLogSaving.Br01.Z13Odds

section PartBeat
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K : ℝ}

lemma damp_half (q : ℂ → ℝ) (F : ℂ → ℂ) (t : ℝ) (z : ℂ) (hp : 0 ≤ q z) :
    damp q F t z ≤ damp q F (t/2) z ∧
    t^2 * (q z * ‖F z‖ ^ 2) * damp q F t z ≤ 2 * damp q F (t/2) z := by
  simp only [damp, show (t/2)^2 * (q z*‖F z‖^2) = t^2 * (q z*‖F z‖^2) / 4 by ring]
  exact damp_ineq _ (by positivity)

lemma Gain.beat (h : Gain D q K) (hT : Test D f K) (ha : AnalyticOnNhd ℂ F D)
    (t : ℝ) (z : ℂ) (hz : z ∈ D) :
    ‖(t:ℂ) * (barD f z * mark q F t z) + barD f z * dirD (lift (damp q F t)) z‖ ≤
      2 * K^2 * damp q F (t/2) z := by
  have he : (t:ℂ) * (barD f z * mark q F t z) + barD f z * dirD (lift (damp q F t)) z =
      -(barD f z * ((t:ℂ)^2 * dirD (lift q) z * (‖F z‖:ℂ)^2 * (damp q F t z:ℂ))) := by
    rw [dirD_damp (ha z hz).differentiableAt ((h.sm z hz).differentiableAt one_ne_zero)]
    ring
  rw [he, norm_neg]
  have hq := (h.qpos hT.nn z hz).le
  have hK := hT.nn
  have hd := (damp_pos q F t z).le
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, abs_of_nonneg hd,
    abs_norm]
  calc
    _ ≤ K * (t^2 * (K * q z) * ‖F z‖^2 * damp q F t z) := by
        gcongr
        · exact hT.bound z hz
        · exact h.budget z hz
    _ = K^2 * (t^2 * (q z * ‖F z‖^2) * damp q F t z) := by ring
    _ ≤ K^2 * (2 * damp q F (t/2) z) :=
      mul_le_mul_of_nonneg_left (damp_half q F t z hq).2 (sq_nonneg _)
    _ = _ := by ring
end Osc
end
end PartBeat

section PartTailPoint
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K : ℝ}

lemma Gain.damp_lift (h : Gain D q K) (ha : AnalyticOnNhd ℂ F D) (t : ℝ) (z : ℂ) (hz : z ∈ D) :
    ContDiffAt ℝ 1 (lift (damp q F t)) z :=
  ofRealCLM.contDiff.contDiffAt.comp z (h.damp_cd ha t z hz)

lemma dirD_cont {g : ℂ → ℂ} (hg : ∀ z ∈ D, ContDiffAt ℝ 1 g z) :
    ContinuousOn (dirD g) D := by
  intro z hz
  have h := (hg z hz).continuousAt_fderiv one_ne_zero
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).continuousWithinAt

def pulse (D : Set ℂ) (q : ℂ → ℝ) (f F : ℂ → ℂ) (t : ℝ) :=
  ∫ z in D, barD f z * mark q F t z

lemma Gain.pulse_bound (h : Gain D q K) (hT : Test D f K)
    (ha : AnalyticOnNhd ℂ F D) (t : ℝ) (ht : 0 < t) :
    ‖pulse D q f F t‖ ≤ 4*K^2/t * ∫ z in D, damp q F (t/2) z := by
  let d := lift (damp q F t)
  let J := ∫ z in D, barD f z * dirD d z
  let T := ∫ z in D, damp q F (t/2) z
  have hd := h.damp_lift ha t
  have hc := barD_cont hT.sm
  have hK := hT.nn
  have h0 : 0 ≤ T := integral_nonneg (fun z => (damp_pos ..).le)
  have hB : ‖J‖ ≤ 2 * K * T := by
    apply (local_ibp hT.comp hc hT.bar_sub hK hT.lip hd).trans
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_on ((h.damp_cont ha t).norm.integrableOn_compact hT.comp |>.congr_fun
      (fun z hz => by simp [lift]) hT.comp.measurableSet)
      ((h.damp_cont ha _).integrableOn_compact hT.comp) hT.comp.measurableSet
        (fun z hz => by
          rw [lift, norm_real, Real.norm_eq_abs, abs_of_pos (damp_pos ..)]
          exact (damp_half q F t z (h.qpos hK z hz).le).1)
  have hb : ‖(t:ℂ) * pulse D q f F t + J‖ ≤ 2 * K^2 * T := by
    have i₁ : IntegrableOn (fun z => barD f z * mark q F t z) D := (hc.continuousOn.mul (h.mark_cont ha t)).integrableOn_compact hT.comp (μ := volume)
    have i₂ : IntegrableOn (fun z => barD f z * dirD d z) D := (hc.continuousOn.mul (dirD_cont hd)).integrableOn_compact hT.comp (μ := volume)
    unfold J T pulse
    rw [← integral_const_mul, ← integral_add (i₁.const_mul _) i₂, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (((h.damp_cont ha _).integrableOn_compact hT.comp).const_mul _)
    filter_upwards [ae_restrict_mem hT.comp.measurableSet] with z hz
    exact h.beat hT ha t z hz
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  have hp := norm_le_norm_add_norm_sub ((t:ℂ) * pulse D q f F t + J) ((t:ℂ) * pulse D q f F t)
  rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht] at hp
  change _ ≤ 4*K^2*T
  exact hp.trans ((add_le_add hb hB).trans <| by
    nlinarith [mul_le_mul_of_nonneg_right
      (show K ≤ K^2 by nlinarith [hT.one]) h0])
end Osc
end
end PartTailPoint

section PartTraceFTC
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate

def approx (D : Set ℂ) (q : ℂ → ℝ) (f F : ℂ → ℂ) (R : ℝ) :=
  ∫ z in D, barD f z * logDeriv F z * (1 - (damp q F R z : ℂ))

lemma damp_mark {q : ℂ → ℝ} {F : ℂ → ℂ} (z : ℂ) (t : ℝ) :
    HasDerivAt (fun r => logDeriv F z * (1 - (damp q F r z : ℂ))) (mark q F t z) t := by
  have h := ((((hasDerivAt_id' t).pow 2).mul_const (q z * ‖F z‖^2)).neg.exp.ofReal_comp
    |>.const_sub (1:ℂ)).const_mul (logDeriv F z)
  convert h using 1
  · rfl
  by_cases hz : F z = 0
  · simp [mark, logDeriv_apply, hz]
  simp only [mark,damp,logDeriv_apply, Pi.neg_apply, Pi.pow_apply, show 2-1=1 by rfl,
    pow_one, mul_one, ← normSq_eq_norm_sq, ofReal_mul, ofReal_neg, ← mul_conj]
  push_cast
  simp only [← mul_conj]
  field_simp

lemma mark_integral {q : ℂ → ℝ} {F f : ℂ → ℂ} (z : ℂ) {R S : ℝ} (h : R ≤ S) :
    (∫ t in Set.Icc R S, barD f z * mark q F t z) =
      barD f z * logDeriv F z * (1 - (damp q F S z:ℂ))
       - barD f z * logDeriv F z * (1 - (damp q F R z:ℂ)) := by
  have hc : Continuous (fun t => mark q F t z) := by unfold mark damp; fun_prop
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => damp_mark z t)
      (hc.intervalIntegrable _ _)]
  ring
end Osc
end
end PartTraceFTC

section PartMark
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K : ℝ}

lemma Gain.pulse_fubini (h : Gain D q K) (hT : Test D f K) (ha : AnalyticOnNhd ℂ F D)
    (R S : ℝ) :
    Integrable (Function.uncurry fun t z => barD f z * mark q F t z)
      ((volume.restrict (Set.Icc R S)).prod (volume.restrict D)) := by
  rw [Measure.prod_restrict]
  let E := Set.Icc R S ×ˢ D
  have hq : ContinuousOn (fun z : ℝ × ℂ => q z.2) E :=
    (show ContinuousOn q D from fun z hz =>
      (h.sm z hz).continuousAt.continuousWithinAt).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hf : ContinuousOn (fun z : ℝ × ℂ => F z.2) E :=
    ha.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hd : ContinuousOn (fun z : ℝ × ℂ => deriv F z.2) E :=
    (show ContinuousOn (deriv F) D from fun z hz =>
      (ha z hz).deriv.continuousAt.continuousWithinAt).comp continuous_snd.continuousOn
        (fun _ hz => hz.2)
  have hh := barD_cont hT.sm
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hT.comp) ?_
  change ContinuousOn (fun z : ℝ × ℂ => barD f z.2 * mark q F z.1 z.2) E
  have ct := continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn
    (s := E))
  have cq := continuous_ofReal.comp_continuousOn hq
  have conf := Complex.continuous_conj.comp_continuousOn hf
  have he : ContinuousOn (fun z : ℝ × ℂ => damp q F z.1 z.2) E := by
    unfold damp
    exact Real.continuous_exp.comp_continuousOn
      ((continuous_fst.continuousOn.pow 2).mul (hq.mul (hf.norm.pow 2))).neg
  exact (hh.comp continuous_snd).continuousOn.mul
    (((((continuousOn_const.mul ct).mul cq).mul conf).mul hd).mul
      (continuous_ofReal.comp_continuousOn he))

lemma Gain.approx_as_pulse (h : Gain D q K) (hT : Test D f K) (ha : AnalyticOnNhd ℂ F D)
    {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (pulse D q f F) (Set.Icc 0 R) ∧
      (∫ t in Set.Icc 0 R, pulse D q f F t) = approx D q f F R := by
  have hi := h.pulse_fubini hT ha 0 R
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold pulse approx
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only
    rw [mark_integral z hR]
    simp [damp])

lemma Gain.pulse_diff (h : Gain D q K) (hT : Test D f K) (ha : AnalyticOnNhd ℂ F D)
    {R S : ℝ} (hR : 0 ≤ R) (hS : R ≤ S) :
    (∫ t in Set.Icc R S, pulse D q f F t) = approx D q f F S - approx D q f F R := by
  obtain ⟨hi,h₁⟩ := h.approx_as_pulse hT ha hR
  obtain ⟨hj,h₂⟩ := h.approx_as_pulse hT ha (hR.trans hS)
  rw [← h₂, ← h₁]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
    ← intervalIntegral.integral_of_le hS, ← intervalIntegral.integral_of_le (hR.trans hS)]
  symm
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR |>.mpr hi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      (hj.mono_set (Set.Icc_subset_Icc hR le_rfl)))).symm
end Osc
end
end PartMark

section PartLimit
noncomputable section
namespace Osc
open Filter MeasureTheory Complex Topology

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K : ℝ}

lemma damp_limit (F : ℂ → ℂ) (z : ℂ) (hq : 0 < q z) (hz : F z ≠ 0) :
    Tendsto (fun t => damp q F t z) atTop (𝓝 0) := by
  have hr : 0 < q z * ‖F z‖^2 := by positivity
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const hr))

lemma Gain.approx_limit (h : Gain D q K) (hT : Test D f K)
    (ha : AnalyticOnNhd ℂ F D) {S : Finset ℂ} (hS : ∀ z ∈ tsupport f, z ∈ S ↔ F z = 0)
    (hn : ∀ z ∈ S, 0 < analyticOrderNatAt F z) :
    Tendsto (approx D q f F) atTop (𝓝 (-mass * trace F f S)) := by
  have hs : tsupport f ⊆ D := hT.sub.trans interior_subset
  have hf : ∀ z ∈ tsupport f, AnalyticAt ℂ F z := fun z hz => ha z (hs hz)
  obtain ⟨hi,he⟩ := weighted hT.sm hT.compact hf hS hn
  let v := fun z => barD f z * logDeriv F z
  have hi' : IntegrableOn v D := hi.integrableOn
  rw [← he, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
    (fun z hz => by rw [barD_vanish (mt (@hs z) hz), zero_mul])]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖v z‖) ?_ ?_ hi'.norm ?_
  · filter_upwards with t
    have hc : ContinuousOn (fun z => (1:ℂ) - damp q F t z) D :=
      continuousOn_const.sub (continuous_ofReal.comp_continuousOn (h.damp_cont ha t))
    exact hi'.aestronglyMeasurable.mul (hc.aestronglyMeasurable hT.comp.measurableSet)
  · filter_upwards with t
    filter_upwards [ae_restrict_mem hT.comp.measurableSet] with z hz
    change ‖v z * (1-(damp q F t z:ℂ))‖ ≤ _
    rw [norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (damp_le (h.qpos hT.nn z hz).le F t))]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (damp_pos ..).le)
  · filter_upwards [ae_restrict_mem hT.comp.measurableSet] with z hz
    by_cases h₀ : F z = 0
    · simp [logDeriv_apply, h₀]
    have ht := (damp_limit F z (h.qpos hT.nn z hz) h₀)
    simpa using (((continuous_ofReal.tendsto 0).comp ht).const_sub (1:ℂ)).const_mul
      (barD f z * logDeriv F z)
end Osc
end
end PartLimit

section PartDecay
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K a : ℝ}

lemma decay_aux {x b : ℝ} (h₀ : 0 < x) (ha : 0 < a) (ha' : a ≤ 1)
    (hh : 1 ≤ K) (hb : 1 ≤ K * b) :
    Real.exp (-((x/2)^2*b)) ≤ 4*K*x^(-a) := by
  have hk := zero_lt_one.trans_le hh
  have hq : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hk.le
  rw [Real.exp_neg, Real.rpow_neg h₀.le, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀
    (Real.exp_pos _) (Real.rpow_pos_of_pos h₀ _), one_mul]
  have hw : x ^ a ≤ 1 + x ^ 2 := by
    rcases le_total x 1 with hx | hx
    · exact (Real.rpow_le_one h₀.le hx ha.le).trans (le_add_of_nonneg_right (sq_nonneg _))
    exact (Real.rpow_le_self_of_one_le hx ha').trans (by nlinarith [sq_nonneg (x-1)])
  apply hw.trans
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x/2)^2*b)) hk.le,
    mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

lemma Gain.pulse_decay (h : Gain D q K) (hT : Test D f K) (ha : AnalyticOnNhd ℂ F D)
    (hp : 0 < a) (hp' : a ≤ 1) (hn : ∀ᵐ z ∂volume.restrict D, F z ≠ 0)
    (hi : IntegrableOn (fun z => ‖F z‖^(-a)) D)
    (t : ℝ) (ht : 0 < t) :
    ‖pulse D q f F t‖ ≤ (16*K^3*(∫ z in D, ‖F z‖^(-a))) * t^(-a-1) := by
  have hk := hT.nn
  have hb : (∫ z in D, damp q F (t/2) z) ≤
      4*K*t^(-a)*(∫ z in D, ‖F z‖^(-a)) := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((h.damp_cont ha _).integrableOn_compact hT.comp) (hi.const_mul _)
    filter_upwards [hn,ae_restrict_mem hT.comp.measurableSet] with z hz hd
    have he := decay_aux (mul_pos ht (norm_pos_iff.mpr hz)) hp hp' hT.one (h.pos z hd)
    rw [Real.mul_rpow ht.le (norm_nonneg _), ← mul_assoc,
      show (t*‖F z‖/2)^2*q z = (t/2)^2*(q z*‖F z‖^2) by ring] at he
    exact he
  apply (h.pulse_bound hT ha t ht).trans
  apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*K^2/t by positivity)).trans
  rw [Real.rpow_sub_one ht.ne']
  exact le_of_eq (by ring)
end Osc
end
end PartDecay

section PartTail
noncomputable section
namespace Osc
open MeasureTheory Filter Topology Complex

variable {D : Set ℂ} {f F : ℂ → ℂ} {q : ℂ → ℝ} {K a R : ℝ}

lemma powerTail {g : ℝ → ℂ} {C S : ℝ} (h₀ : 0 ≤ C) (ha : 0 < a)
    (hR : 0 < R) (_hS : R ≤ S) (hg : ∀ t ≥ R, ‖g t‖ ≤ C * t^(-a-1)) :
    ‖∫ t in Set.Icc R S, g t‖ ≤ C * R^(-a) / a := by
  have h₁ := show -a-1 < -1 by linarith
  have hi : IntegrableOn (fun t => C * t^(-a-1)) (Set.Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt h₁ hR).const_mul _
  have hs : Set.Ioc R S ⊆ Set.Ioi R := Set.Ioc_subset_Ioi_self
  rw [integral_Icc_eq_integral_Ioc]
  apply (norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans
  · apply (setIntegral_mono_set hi ?_ (Eventually.of_forall hs)).trans
    · rw [integral_const_mul,integral_Ioi_rpow_of_lt h₁ hR,sub_add_cancel]
      exact le_of_eq (by ring)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := hR.trans (Set.mem_Ioi.mp ht)
    change 0 ≤ C * t^(-a-1)
    positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hg t ht.1.le

lemma Gain.tail (h : Gain D q K) (hT : Test D f K)
    (ha : AnalyticOnNhd ℂ F D) {S : Finset ℂ} (hS : ∀ z ∈ tsupport f, z ∈ S ↔ F z = 0)
    (hn : ∀ z ∈ S, 0 < analyticOrderNatAt F z)
    (hp : 0 < a) (hp' : a ≤ 1) (hF : ∀ᵐ z ∂volume.restrict D, F z ≠ 0)
    (hi : IntegrableOn (fun z => ‖F z‖^(-a)) D) (hR : 0 < R) :
    ‖approx D q f F R + mass * trace F f S‖ ≤
      16*K^3*R^(-a)/a * (∫ z in D, ‖F z‖^(-a)) := by
  have ht := ((h.approx_limit hT ha hS hn).sub_const (approx D q f F R)).norm
  have hx : 0 ≤ 16*K^3 * (∫ z in D, ‖F z‖^(-a)) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hT.nn _)) (integral_nonneg
      (fun z => Real.rpow_nonneg (norm_nonneg _) _))
  rw [neg_mul, neg_sub_left, norm_neg] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop R] with T hT'
  change ‖approx D q f F T - approx D q f F R‖ ≤ _
  rw [← h.pulse_diff hT ha hR.le hT']
  exact (powerTail hx hp hR hT' (fun t ht => h.pulse_decay hT ha hp hp' hF hi t
    (hR.trans_le ht))).trans (le_of_eq (by ring))
end Osc
end
end PartTail

section PartPack
noncomputable section
namespace Osc
open MeasureTheory Filter Topology
variable {ι : Type} [Fintype ι]

structure Pack (D : Set ℂ) (F : (ι → ℝ) → ℂ → ℂ) : Prop where
  comp : IsCompact D
  hol : ∀ x, AnalyticOnNhd ℂ (F x) D
  joint : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ D)
  derivs : ContinuousOn (fun u : (ι → ℝ) × ℂ => deriv (F u.1) u.2) (Set.univ ×ˢ D)
  nz : ∀ z ∈ D, ∀ᵐ x ∂cube ι, F x z ≠ 0
  inverse : ∀ z ∈ D, Integrable (fun x => ‖F x z‖^(-(1/12):ℝ)) (cube ι) ∧
    (∫ x, ‖F x z‖^(-(1/12):ℝ) ∂cube ι) ≤ 130

variable {D : Set ℂ} {F : (ι → ℝ) → ℂ → ℂ}
lemma joint_aesm {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {g : (ι → ℝ) × ℂ → E} (hc : IsCompact D) (hg : ContinuousOn g (Set.univ ×ˢ D)) :
    AEStronglyMeasurable g ((cube ι).prod (volume.restrict D)) := by
  have he := Measure.prod_restrict (μ := cube ι) (ν := volume) Set.univ D
  rw [Measure.restrict_univ] at he
  rw [he]
  exact hg.aestronglyMeasurable (MeasurableSet.univ.prod hc.measurableSet)

namespace Pack
variable (h : Pack D F)
include h

lemma ae_ne : ∀ᵐ x ∂cube ι, ∀ᵐ z ∂volume.restrict D, F x z ≠ 0 := by
  have hc := (h.joint.preimage_isClosed_of_isClosed (isClosed_univ.prod h.comp.isClosed)
    (isClosed_singleton (x := 0))).measurableSet.compl
  have hh : ∀ᵐ x ∂cube ι, ∀ᵐ z ∂volume.restrict D, ¬ (z ∈ D ∧ F x z = 0) := by
    apply (Measure.ae_ae_comm ?_).mpr
    · filter_upwards [ae_restrict_mem h.comp.measurableSet] with z hz
      filter_upwards [h.nz z hz] with x hx using fun he => hx he.2
    simpa only [Set.prod_eq,Set.inter_def,Set.preimage,Set.mem_singleton_iff,Set.mem_univ,
      true_and,Function.uncurry,Set.compl_ofPred,Set.mem_setOf_eq] using hc
  filter_upwards [hh] with x hx
  filter_upwards [hx,ae_restrict_mem h.comp.measurableSet] with z hz hD using fun he => hz ⟨hD,he⟩

def weight (F : (ι → ℝ) → ℂ → ℂ) (x : ι → ℝ) (z : ℂ) := ‖F x z‖^(-(1/48):ℝ)

lemma neg_mom (z : ℂ) (hz : z ∈ D) : Mom (cube ι) 4 (fun x => weight F x z) 4 := by
  have hm : Continuous (fun x => F x z) := continuous_iff_continuousAt.mpr fun x =>
    (h.joint.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x => ⟨Set.mem_univ _,hz⟩)).continuousAt
  apply Mom.from_mono (by decide) (by norm_num)
    (hm.norm.measurable.pow_const _).aestronglyMeasurable (h.inverse z hz).1
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul_natCast (norm_nonneg _)]
      norm_num
  exact (h.inverse z hz).2.trans (by norm_num)

lemma weight_meas : AEStronglyMeasurable (Function.uncurry (weight F))
    ((cube ι).prod (volume.restrict D)) :=
  ((joint_aesm h.comp h.joint).norm.aemeasurable.pow_const _).aestronglyMeasurable

lemma weight_ae : ∀ᵐ x ∂cube ι, IntegrableOn (weight F x) D := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simp [h.comp.measure_lt_top]⟩
  exact (Mom.prod (by decide : 1 ≤ 4) h.weight_meas
    ((ae_restrict_mem h.comp.measurableSet).mono h.neg_mom)).prod_right_ae

lemma weight_moment : Mom (cube ι) 4 (fun x => ∫ z in D, weight F x z) (4 * volume.real D) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simp [h.comp.measure_lt_top]⟩
  simpa [Measure.real] using (Mom.integral (by decide : 1 ≤ 4) (by norm_num : (0:ℝ) ≤ 4)
    h.weight_meas ((ae_restrict_mem h.comp.measurableSet).mono h.neg_mom))
end Pack
end Osc
end
end PartPack
