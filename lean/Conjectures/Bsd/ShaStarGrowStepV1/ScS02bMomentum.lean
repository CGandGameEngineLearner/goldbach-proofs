import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScS02aMomentum

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Mom

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Momentum
open Filter Topology MeasureTheory
open scoped Classical

-- === RankCircuits/Momentum/Absolute.lean ===
section




open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

private lemma ac_pi {μ ρ : Measure ℝ} [SigmaFinite μ] [SigmaFinite ρ] (h : μ ≪ ρ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ρ) := by
  induction n with
  | zero =>
    rw [show (fun _ : Fin 0 => μ) = fun _ => ρ from funext fun i => Fin.elim0 i]
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ => μ) (0 : Fin (n+1))).symm _).map_eq,
      ← ((measurePreserving_piFinSuccAbove (fun _ => ρ) (0 : Fin (n+1))).symm _).map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ac_stdGaussian : stdGaussian E ≪ volume := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  rw [← e.measurePreserving.map_eq, ← stdGaussian_map e]
  apply Measure.AbsolutelyContinuous.map _ e.measurePreserving.measurable
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp _).map_eq]
  exact (ac_pi (gaussianReal_absolutelyContinuous 0 one_ne_zero) _).map
    (PiLp.volume_preserving_toLp _).measurable

lemma ac_Λ : Λ E ≪ volume := by
  rw [Λ_eq_blend, blend]
  refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (Measure.AbsolutelyContinuous.mk fun s hs h => ?_)
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_pos_homogeneousLaw] with r hr
  change stdGaussian E ((r • ·) ⁻¹' s) = 0
  apply ac_stdGaussian
  rw [Measure.addHaar_preimage_smul _ hr.ne', h, mul_zero]

lemma ac_ν (t) : ν E t ≪ volume :=
  (Measure.absolutelyContinuous_of_le (ν_le_Λ E t)).trans (ac_Λ E)


end


-- === RankCircuits/Momentum/Laplace.lean ===
section




open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

def logLaw (b : ℝ) : Measure ℝ :=
  intervalLaw.map (fun u => b * log u)

instance (b) : IsProbabilityMeasure (logLaw b) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

def laplace (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • (logLaw b + logLaw (-b))

instance (b) : IsFiniteMeasure (laplace b) := by
  constructor
  simp only [laplace, smul_apply, add_apply, measure_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

open Complex (I)

private lemma integral_exp_log {z : ℂ} (h : -1 < z.re) :
    (∫ u, Complex.exp (z * (log u : ℂ)) ∂intervalLaw) = 1 / (z+1) := by
  have hz : z + 1 ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at h
    simp at h
  calc _ = ∫ u : ℝ, (u : ℂ)^z ∂intervalLaw := by
              apply integral_congr_ae
              filter_upwards [intervalLaw_ae] with u hu
              rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.1.ne'),
                Complex.ofReal_log hu.1.le, mul_comm]
    _ = _ := by
      rw [intervalLaw, ← intervalIntegral.integral_of_le (by norm_num), integral_cpow (.inl h)]
      simp [hz]

lemma charFun_logLaw (b t : ℝ) : charFun (logLaw b) t = 1 / (b * t * I + 1) := by
  rw [logLaw, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    ← integral_exp_log (by simp)]
  congr 1
  ext u : 1
  congr 1
  push_cast; ring

lemma charFun_laplace (b t : ℝ) : charFun (laplace b) t = 1 / (↑(b*t)^2 + (1:ℂ)) := by
  have hi (a) : Integrable (fun x : ℝ => Complex.exp ((t:ℂ) * x * I)) (logLaw a) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun x => ?_))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [laplace, charFun_apply_real, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_add_measure (hi b) (hi (-b)), ← charFun_apply_real, ← charFun_apply_real,
    charFun_logLaw, charFun_logLaw, Complex.real_smul]
  have hp : (↑(b*t):ℂ)^2 + 1 ≠ 0 := by
    exact_mod_cast (show (b*t)^2 + 1 ≠ 0 by positivity)
  push_cast at *
  have hf : ((b:ℂ)*t*I+1) * (-b*t*I+1) = ((b:ℂ)*t)^2+1 := by
    linear_combination -(b*t)^2 * Complex.I_sq
  rw [← hf] at hp ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
  rw [div_add_div _ _ h₁ h₂]
  ring

lemma laplace_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    laplace b (Ioi a) = ENNReal.ofReal (1/2 * exp (-(a/b))) := by
  have tail (c) : logLaw c (Ioi a) =
      volume ({u | a < c * log u} ∩ Ioo 0 1) := by
    rw [logLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi, intervalLaw_eq,
      Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
    rfl
  have p : {u | a < b * log u} ∩ Ioo 0 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro u ⟨hu,hu0,hu1⟩
    exact not_lt.mpr ((mul_neg_of_pos_of_neg hb (log_neg hu0 hu1)).trans ha).le hu
  have n : {u | a < -b * log u} ∩ Ioo 0 1 = Ioo 0 (exp (-(a/b))) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    rw [neg_mul, ← mul_neg, ← div_lt_iff₀' hb,
      show a/b < -log u ↔ log u < -(a/b) by constructor <;> intro <;> linarith]
    constructor
    · exact fun ⟨h,hu,_⟩ => ⟨hu,(log_lt_iff_lt_exp hu).mp h⟩
    · exact fun ⟨hu,h⟩ => ⟨(log_lt_iff_lt_exp hu).mpr h,hu,
        h.trans (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha hb)))⟩
  rw [laplace, smul_apply, add_apply, tail, tail, p, n, measure_empty,
    zero_add, volume_Ioo, sub_zero, smul_eq_mul, ENNReal.ofReal_mul (by norm_num)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma measurable_inner_rayleigh (x : E) (c : ℝ) :
    Measurable (fun p : E × ℝ => ⟪x, (c * rayleigh p.2) • p.1⟫) :=
  measurable_const.inner ((measurable_const.mul (measurable_rayleigh.comp measurable_snd)).smul measurable_fst)

lemma rayleigh_laplace (x : E) (c : ℝ) :
    ((stdGaussian E).prod intervalLaw).map
      (fun p => ⟪x, (c * rayleigh p.2) • p.1⟫) = laplace (c * ‖x‖) := by
  apply Measure.ext_of_charFun
  ext t : 1
  rw [charFun_laplace, charFun_apply_real, integral_map (measurable_inner_rayleigh x c).aemeasurable (by fun_prop),
    integral_prod_symm]
  · rw [← integral_exp_log]
    · apply integral_congr_ae
      filter_upwards [intervalLaw_ae] with u hu
      calc _ = charFun (stdGaussian E) ((t * (c * rayleigh u)) • x) := by
                rw [charFun_apply]
                congr 1
                ext g : 1
                rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm x g]
                push_cast; ring_nf
        _ = _ := by
          rw [charFun_stdGaussian, norm_smul]
          congr 1
          norm_cast
          rw [mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, rayleigh,
            sq_sqrt (by linarith [log_neg hu.1 hu.2])]
          ring
    · rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact (by norm_num : (-1:ℝ) < 0).trans_le (sq_nonneg _)
  · have hmeas_exp : Measurable (fun p : E × ℝ => Complex.exp ((t : ℂ) * ↑⟪x, (c * rayleigh p.2) • p.1⟫ * I)) :=
      Complex.continuous_exp.measurable.comp (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_inner_rayleigh x c))).mul measurable_const))
    refine Integrable.of_bound hmeas_exp.aestronglyMeasurable 1 (ae_of_all _ (fun p => ?_))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]


end


-- === RankCircuits/Momentum/Tails.lean ===
section




open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {x : E} {a t : ℝ}

omit [FiniteDimensional ℝ E] in
lemma measurableSet_halfspace (x : E) (a : ℝ) :
    MeasurableSet {z | a < ⟪x,z⟫} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma radius_halfspace (hx : x ≠ 0) (ha : 0 < a) (ht : 0 < t) (n) :
    blend E (intervalLaw.map (radius t n)) {z | a < ⟪x,z⟫} =
      ENNReal.ofReal (1/2 * exp (-(a/(t*‖x‖))) ^ (n+1)) := by
  have hsub : {z | a < ⟪x,z⟫} ⊆ {0}ᶜ := by
    rintro z (hz : a < ⟪x,z⟫) (h : z = 0)
    rw [h, inner_zero_right] at hz
    exact ha.not_gt hz
  have hmr : Measurable (fun p : E × ℝ => radius t n p.2 • p.1) :=
    ((measurable_radius t n).comp measurable_snd).smul measurable_fst
  rw [blend_map E _ (measurable_radius t n), Measure.restrict_apply (measurableSet_halfspace ..),
    inter_eq_self_of_subset_left hsub,
    Measure.map_apply hmr (measurableSet_halfspace ..)]
  have he : radius t n = fun u => t / (n+1:ℝ) * rayleigh u := by
    ext u; rw [radius]; ring
  rw [he]
  convert! congrArg (fun μ : Measure ℝ => μ (Ioi a)) (rayleigh_laplace x (t / (n+1:ℝ))) using 1
  · rw [Measure.map_apply (measurable_inner_rayleigh x (t / (n+1:ℝ))) measurableSet_Ioi]; rfl
  · rw [laplace_tail ha (by positivity), ← exp_nat_mul]
    congr 3
    push_cast; field_simp

lemma blend_sum (μ : ℕ → Measure ℝ) [∀ n, SFinite (μ n)] :
    blend E (Measure.sum μ) = Measure.sum fun n => blend E (μ n) := by
  unfold blend
  rw [Measure.prod_sum_right, Measure.map_sum (by fun_prop),
    Measure.restrict_sum _ (measurableSet_singleton _).compl]

lemma ν_halfspace (x : E) (ha : 0 < a) (ht : 0 < t) :
    ν E t {z | a < ⟪x,z⟫} =
      ENNReal.ofReal (exp (-(a/(t*‖x‖))) / (t * (1 - exp (-(a/(t*‖x‖)))))) := by
  by_cases hx : x = 0
  · simp [hx,ha.not_gt]
  rw [ν, radialLaw_eq, blend_smul, blend_sum, smul_apply,
    Measure.sum_apply _ (measurableSet_halfspace ..), smul_eq_mul]
  simp_rw [radius_halfspace hx ha ht, pow_succ]
  set q := exp (-(a/(t*‖x‖)))
  have qp : 0 < q := exp_pos _
  have q1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h := ((hasSum_geometric_of_lt_one qp.le q1).mul_right q).mul_left (1/2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) h.summable, h.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma exp_bounds {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    let q := exp (-(a/(t*b)))
    0 ≤ q / (t * (1-q)) ∧ q / (t * (1-q)) ≤ b / a ∧ b / a ≤ q / (t * (1-q)) + t⁻¹ := by
  intro q
  have qp : 0 < q := exp_pos _
  have h1 : 0 < 1 - q :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  refine ⟨by positivity, ?_, ?_⟩
  · have h : a/(t*b) + 1 ≤ q⁻¹ := by
      unfold q
      rw [exp_neg, inv_inv]
      exact add_one_le_exp _
    field_simp at h ⊢
    linarith
  · have h : -(a/(t*b)) + 1 ≤ q := add_one_le_exp _
    field_simp at h ⊢
    linarith

lemma Λ_halfspace (x : E) (ha : 0 < a) :
    Λ E {z | a < ⟪x,z⟫} = ENNReal.ofReal (‖x‖ / a) := by
  by_cases hx : x = 0
  · simp [hx,ha.not_gt]
  apply le_antisymm <;>
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_ <;>
    let t := (ε:ℝ)⁻¹ <;>
    have ht : 0 < t := by unfold t; positivity
  all_goals
    obtain ⟨hp,hl,hr⟩ := exp_bounds ha (norm_pos_iff.mpr hx) ht
    have eq : (ε:ℝ≥0∞) = ENNReal.ofReal t⁻¹ := by simp [t]
    rw [eq]
  · rw [Λ_eq E ht, add_apply, ν_halfspace x ha ht]
    exact add_le_add (ENNReal.ofReal_le_ofReal hl)
      ((measure_mono (subset_univ _)).trans (defect_univ_le ..))
  · apply le_trans (ENNReal.ofReal_le_ofReal hr)
    rw [ENNReal.ofReal_add hp (by positivity), ← ν_halfspace x ha ht]
    exact add_le_add (ν_le_Λ E t _) le_rfl

private lemma log_formula {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    let q := fun u => exp (-((u+a)/(t*b)))
    (∫⁻ u in Ioi 0, ENNReal.ofReal (q u / (t * (1-q u)))) =
      ENNReal.ofReal (0 - b * log (1 - q 0)) := by
  intro q
  let g := fun u => b * log (1 - q u)
  let g' := fun u => q u / (t * (1 - q u))
  have hd (u) (hu : u ∈ Ici 0) : HasDerivAt g (g' u) u := by
    have h : 0 < 1 - q u := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
      (div_pos (add_pos_of_nonneg_of_pos hu ha) (mul_pos ht hb))))
    convert! ((((((hasDerivAt_id' u).add_const a).div_const (t*b)).neg.exp.const_sub 1).log
      h.ne').const_mul b) using 1
    change g' u = b * (- (q u * -(1/(t*b))) / (1 - q u))
    unfold g'
    field_simp
  have hp (u) (hu : u ∈ Ioi 0) : 0 ≤ g' u := (exp_bounds (add_pos hu ha) hb ht).1
  have hg : Tendsto g atTop (𝓝 0) := by
    have hq : Tendsto q atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right _ a tendsto_id).atTop_div_const (mul_pos ht hb))
    simpa [g] using (((tendsto_const_nhds (x := 1)).sub hq).log (by norm_num)).const_mul b
  change (∫⁻ u in Ioi 0, ENNReal.ofReal (g' u)) = ENNReal.ofReal (0 - g 0)
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hg, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hg)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hp u hu

lemma lintegral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (max 0 (⟪x,z⟫ - a)) ∂ν E t) =
      ENNReal.ofReal (‖x‖ * -log (1 - exp (-(a / (t*‖x‖))))) := by
  by_cases hx : x = 0
  · simp [hx,ha.le]
  rw [lintegral_eq_lintegral_meas_lt _ (f := fun z => max 0 (⟪x,z⟫ - a))
    (Eventually.of_forall fun _ => le_max_left _ _) (by fun_prop)]
  have h := log_formula ha (norm_pos_iff.mpr hx) ht
  dsimp only at h
  rw [zero_add, zero_sub] at h
  rw [mul_neg, ← h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← ν_halfspace x (add_pos hu ha) ht]
  congr 1
  ext z
  simp [(mem_Ioi.mp hu).not_gt, lt_sub_iff_add_lt]

lemma integrable_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    Integrable (fun z => max 0 (⟪x,z⟫ - a)) (ν E t) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Eventually.of_forall fun _ => le_max_left _ _
  · rw [lintegral_hinge_ν x ha ht]; exact ENNReal.ofReal_lt_top

lemma integral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    (∫ z, max 0 (⟪x,z⟫ - a) ∂ν E t) =
      ‖x‖ * -log (1 - exp (-(a / (t*‖x‖)))) := by
  rw [integral_eq_lintegral_of_nonneg_ae _ (by fun_prop), lintegral_hinge_ν x ha ht,
    ENNReal.toReal_ofReal]
  · refine mul_nonneg (norm_nonneg _) (neg_nonneg.mpr (log_nonpos ?_ ?_))
    · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · exact sub_le_self _ (exp_pos _).le
  · exact Eventually.of_forall fun _ => le_max_left _ _


end


-- === RankCircuits/Momentum.lean ===
section



end


end Conjectures.Bsd.SgCapacityScreenV1.Mom
