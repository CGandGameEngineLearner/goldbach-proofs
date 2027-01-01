import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PotMajorant

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory Metric Set Filter
variable {n : ℕ}

lemma complex_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = r^2 * Real.pi := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  rfl

lemma spike_sum_bound (x : Fin n → ℂ) (s : Finset (Fin n)) (c : ℂ) (t : ℝ) :
    IntegrableOn (fun p => ∑ i ∈ s, spike (p - x i)) (ball c t) ∧
    (∫ p in ball c t, ∑ i ∈ s, spike (p - x i)) ≤ (s.card:ℝ) * ∫ p, spike p := by
  have hi (i : Fin n) (_ : i ∈ s) :
      Integrable (fun p => spike (p - x i)) (volume.restrict (ball c t)) :=
    (spike_trans (x i)).integrableOn
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ _i ∈ s, ∫ p, spike p := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← spike_trans_int (x i)]
      exact setIntegral_le_integral (spike_trans (x i)) (Eventually.of_forall fun _ => spike_nn _)
    _ = _ := by simp

def LocalSq (F : ℂ → ℝ) (c : ℂ) (t C : ℝ) : Prop :=
  IntegrableOn (fun p => F p ^ 2) (ball c t) ∧ (∫ p in ball c t, F p ^ 2) ≤ C*t^2

theorem pot_local_sq (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (a : S 2) (x : Fin n → ℂ),
    CapScale.Opt 0 (chart a (Real.sqrt n) ∘ x) →
    ∀ (c : ℂ) (t : ℝ), 1 ≤ t → ‖c‖ + t ≤ (K-1)*Real.sqrt n →
    LocalSq (pot x (Real.sqrt n) (offset x (Real.sqrt n))) c t C := by
  obtain ⟨B, _, hB⟩ := pot_majorant
  obtain ⟨D, hD, pack⟩ := near_bound
  let A := 2*(B + Real.log (K*(K+1)))^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hI : 0 ≤ ∫ p, spike p := integral_nonneg spike_nn
  refine ⟨1 + A*Real.pi + 8*D*(∫ p, spike p), by positivity, ?_⟩
  intro n hn a x ho c t ht hct
  let s := near x c t
  let F := pot x (Real.sqrt n) (offset x (Real.sqrt n))
  let M (p : ℂ) := A + 8 * ∑ i ∈ s, spike (p - x i)
  obtain ⟨hi,hv⟩ := spike_sum_bound x s c t
  have hiA : IntegrableOn (fun _ => A) (ball c t) := integrableOn_const measure_ball_lt_top.ne
  have hiM : IntegrableOn M (ball c t) := hiA.add (hi.const_mul 8)
  have hne : ∀ᵐ p ∂(volume : Measure ℂ), ∀ i, p ≠ x i := by
    rw [ae_all_iff]
    intro i
    simp [ae_iff]
  have hm : ∀ᵐ p ∂volume.restrict (ball c t), F p^2 ≤ M p := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with p hp h
    apply hB hn a x ho K hK c t ht p hp _ h
    have hpt := mem_ball.mp hp
    linarith [dist_triangle p c 0, dist_zero_right p, dist_zero_right c]
  have hiF : IntegrableOn (fun p => F p ^ 2) (ball c t) := by
    refine hiM.mono' ((pot_measurable _ _ _).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hm] with p h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F p))] using h
  refine ⟨hiF, (integral_mono_ae hiF hiM hm).trans ?_⟩
  unfold M
  rw [integral_add hiA (hi.const_mul 8), setIntegral_const, integral_const_mul,
    complex_ball c (by linarith : 0 ≤ t), smul_eq_mul]
  have hcard : (s.card:ℝ) ≤ D*t^2 := pack hn a x ho c t ht
  nlinarith only [hv,mul_le_mul_of_nonneg_right hcard hI,sq_nonneg t]

end GSQ
