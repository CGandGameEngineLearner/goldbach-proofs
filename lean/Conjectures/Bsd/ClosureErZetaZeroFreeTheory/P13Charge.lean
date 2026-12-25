import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureErZetaZeroFreeTheory.P10Point

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Zeta/Charge
Adapted to the definitions exported by ClosureExportErUpperMegaB.
-/

noncomputable section

/-! Degree measures: push the theta identity to ℝ and identify the measure
of partitions of unity as Haar. This gives a theta proof of the functional equation. -/

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

open Real MeasureTheory Point Set
open scoped ENNReal


lemma ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  rw [ep, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl

lemma ep_lt_top (x : ℝ) : ep x < ⊤ := ENNReal.ofReal_lt_top

lemma ep_pos (x : ℝ) : 0 < ep x := ENNReal.ofReal_pos.mpr (exp_pos _)

lemma ep_mono : Monotone ep :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

lemma continuous_ep : Continuous ep := ENNReal.continuous_ofReal.comp continuous_exp

lemma meas_ep_mul (s : ℝ) : Measurable (fun t : ℝ ↦ ep (s*t)) :=
  (continuous_ep.comp (continuous_const.mul continuous_id)).measurable

variable (K : Type*) [Field K] [NumberField K]

lemma charge_ac : charge K ≪ haar K := by
  have e : Point.W (K := K) = partition * sweep Point.W :=
    funext fun p ↦ (partition_mul p).symm
  rw [charge, e, withDensity_mul _ meas_partition (meas_sweep meas_W)]
  exact (withDensity_absolutelyContinuous ..).map meas_b

variable {f : ℝ → ℝ≥0∞}

lemma lintegral_charge (hf : Measurable f) :
    (∫⁻ t, f t ∂(charge K)) = ∫⁻ p : Point K, f (b p) * Point.W p ∂(vol K) := by
  rw [charge, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_W (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (Point.W _)]

lemma lintegral_haar (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K)) = ∫⁻ p : Point K, f (b p) * partition p ∂(vol K) := by
  rw [haar, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_partition (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (partition _)]

lemma lintegral_combined (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ p : Point K, (f (b p) * (1 + sweep Point.W p)) * partition p ∂(vol K) := by
  rw [lintegral_add_measure, lintegral_charge K hf, lintegral_haar K hf,
    ← lintegral_add_left ((hf.fun_comp meas_b).fun_mul meas_partition)]
  congr 1; funext p
  rw [← partition_mul p]
  ring

lemma reflect (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ t, f (-t) * ep t ∂(haar K + charge K) := by
  rw [lintegral_combined K hf, lintegral_combined K
    ((hf.fun_comp measurable_neg).fun_mul continuous_ep.measurable)]
  rw [← invariant_D ((hf.fun_comp meas_b).fun_mul
    (measurable_const.fun_add (meas_sweep meas_W)))
    (fun x p ↦ by rw [b_move, sweep_move])]
  congr 1; funext p
  rw [poisson (D p), D_D, b_D, neg_neg, ← mul_assoc (f _)]
  rfl

lemma lintegral_haar_shift (hf : Measurable f) (a : ℝ) :
    (∫⁻ t, f (a+t) ∂(haar K)) = ∫⁻ t, f t ∂(haar K) := by
  let z : Y K := fun _ ↦ a / Module.finrank ℚ K
  have he : sumArch K z = a := by
    rw [sumArch_eq]
    unfold z
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
    have h0 := (deg_cast_pos K).ne'
    field_simp
  rw [lintegral_haar K (hf.fun_comp (measurable_const_add _)), lintegral_haar K hf,
    ← invariant_shift z (hf.fun_comp meas_b) (fun x p ↦ by rw [b_move])]
  simp_rw [b_shift, he, add_comm a]

instance haar_invariant : (haar K).IsAddLeftInvariant :=
  ⟨fun a ↦ Measure.ext_of_lintegral _ (fun _ hf ↦
    (lintegral_map hf (measurable_const_add _)).trans (lintegral_haar_shift K hf a))⟩


lemma sweep_ge_one (p : Point K) (h : b p ≤ -1) :
    1 ≤ sweep Point.W p := by
  have he : 2 ≤ ENNReal.ofReal (exp (-b p)) := by
    have : 2 ≤ exp (-b p) := by linarith [add_one_le_exp (-b p)]
    simpa using ENNReal.ofReal_le_ofReal this
  have : 1 + 1 ≤ 1 + sweep Point.W p := by
    rw [poisson p]
    simpa [one_add_one_eq_two] using mul_le_mul' he
      (show 1 ≤ 1 + sweep Point.W (D p) by exact le_self_add)
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this

lemma haar_patch :
    haar K (Ioo (-2) (-1)) ≤ ep 4 * moment K 2 := by
  rw [← lintegral_indicator_one measurableSet_Ioo,
    lintegral_haar K ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_const).indicator
      measurableSet_Ioo),
    moment, lintegral_charge K (meas_ep_mul 2),
    ← lintegral_const_mul' _ _ (ep_lt_top 4).ne]
  apply lintegral_mono
  intro p
  beta_reduce
  by_cases hp : b p ∈ Ioo (-2) (-1)
  · rw [indicator_of_mem hp, Pi.one_apply, one_mul, ← partition_mul p, ← mul_assoc, ← ep_add]
    have h : 1 ≤ ep (4 + 2*b p) := by
      simpa [ep] using ep_mono (show 0 ≤ 4 + 2*b p by linarith [hp.1])
    trans partition p * sweep Point.W p
    · exact le_mul_of_one_le_right' (sweep_ge_one K p hp.2.le)
    · exact le_mul_of_one_le_left' h
  · simp [hp]


lemma haar_eq (h : moment K 2 < ⊤) :
    haar K = ENNReal.ofReal (pole K) • volume := by
  have : IsLocallyFiniteMeasure (haar K) := by
    refine ⟨fun x ↦ ?_⟩
    let a := -1.5-x
    refine ⟨(a+·) ⁻¹' Ioo (-2) (-1),
      (isOpen_Ioo.preimage (by fun_prop : Continuous (a + ·))).mem_nhds ⟨by change (-2:ℝ) < -1.5 - x + x; norm_num, by change -1.5 - x + x < (-1:ℝ); norm_num⟩, ?_⟩
    rw [measure_preimage_add]
    exact (haar_patch K).trans_lt (ENNReal.mul_lt_top (ep_lt_top _) h)
  let c : ℝ≥0∞ := (haar K).addHaarScalarFactor volume
  have e : haar K = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [pole, e, Measure.smul_apply, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    smul_eq_mul, mul_one, ENNReal.ofReal_toReal (by simp [c])]

lemma pole_pos (h : moment K 2 < ⊤) (h' : 0 < moment K 2) : 0 < pole K := by
  by_contra! hn
  have e : haar K = 0 := by rw [haar_eq K h, ENNReal.ofReal_of_nonpos hn, zero_smul]
  have : charge K = 0 := by ext s; exact charge_ac K (by rw [e]; simp)
  simp [moment, this] at h'

lemma charge_atomless (h : moment K 2 < ⊤) (x : ℝ) :
    charge K {x} = 0 := charge_ac K (by rw [haar_eq K h]; simp)

end Conjectures.Bsd.ErUpperMegaB.Zeta
