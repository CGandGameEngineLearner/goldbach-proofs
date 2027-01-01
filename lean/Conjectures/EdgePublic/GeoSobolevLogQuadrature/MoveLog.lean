import Conjectures.EdgePublic.GeoSobolevLogQuadrature.MoveLocal

noncomputable section
namespace GSQ
namespace Move
open MeasureTheory Metric Filter

variable {R W : ℝ}

def g (p q : ℂ) : ℝ := Real.log ‖p-q‖

lemma g_symm (p q : ℂ) : g p q = g q p := by rw [g,g,norm_sub_rev]

lemma g_bound (p q : ℂ) :
    |g p q| ≤ |Real.log ‖p‖| + |Real.log ‖q‖| + Real.log 2 + spike (p-q) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs := spike_nn (p-q)
  rw [g]
  rcases lt_or_ge ‖p-q‖ 1 with h|h
  · by_cases hz : ‖p-q‖ = 0
    · rw [hz, Real.log_zero, abs_zero]
      positivity
    have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [abs_of_nonpos (Real.log_nonpos hp.le h.le),spike_small h]
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    linarith only [hh,hl,abs_nonneg (Real.log ‖p‖),abs_nonneg (Real.log ‖q‖)]
  rw [abs_of_nonneg (Real.log_nonneg h)]
  rcases le_total ‖p‖ ‖q‖ with hp|hq
  · have hd : ‖p-q‖ ≤ 2 * ‖q‖ := by linarith [norm_sub_le p q]
    have hn : 0 < ‖q‖ := by linarith
    have hx := Real.log_le_log (zero_lt_one.trans_le h) hd
    rw [Real.log_mul (by norm_num) hn.ne'] at hx
    linarith only [hx,hs,le_abs_self (Real.log ‖q‖),abs_nonneg (Real.log ‖p‖)]
  · have hd : ‖p-q‖ ≤ 2 * ‖p‖ := by linarith [norm_sub_le p q]
    have hn : 0 < ‖p‖ := by linarith
    have hx := Real.log_le_log (zero_lt_one.trans_le h) hd
    rw [Real.log_mul (by norm_num) hn.ne'] at hx
    linarith only [hx,hs,le_abs_self (Real.log ‖p‖),abs_nonneg (Real.log ‖q‖)]

lemma log_int (hR : 0 < R) :
    Integrable (fun p => |Real.log ‖p‖| * rho R p) := by
  refine (background_log hR 0).1.abs.congr (ae_of_all _ fun p => ?_)
  simp only [zero_sub,norm_neg,abs_mul,abs_of_pos (rho_pos R p)]

lemma g_ok (hR : 0 < R) : PairOK R g := by
  have hi := Green.rho_int hR
  have hj := log_int hR
  have hr := (Green.contRho R).measurable
  have hm : Measurable (fun z : ℂ × ℂ => g z.1 z.2) := by unfold g; fun_prop
  constructor
  · exact fun p => (background_log hR p).1
  · intro q
    simp only [g_symm _ q]
    exact (background_log hR q).1
  · refine ((((hj.mul_prod hi).add (hi.mul_prod hj)).add
      ((hi.mul_prod hi).const_mul (Real.log 2))).add (spike_prod hR)).mono' ?_ ?_
    · exact ((hm.mul (hr.comp measurable_snd)).mul (hr.comp measurable_fst)).aestronglyMeasurable
    filter_upwards with z
    let p := z.1
    let q := z.2
    change ‖g p q * rho R q * rho R p‖ ≤
      |Real.log ‖p‖| * rho R p * rho R q + rho R p * (|Real.log ‖q‖| * rho R q) +
      Real.log 2 * (rho R p * rho R q) + spike (p-q) * rho R p
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (rho_pos R q).le,
      Real.norm_of_nonneg (rho_pos R p).le]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (g_bound p q) (rho_pos R q).le) (rho_pos R p).le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (spike_nn (p-q)) (rho_le_one R q)) (rho_pos R p).le
    linarith only [h1,h2]

lemma g_mean (hR : 0 < R) (p : ℂ) : rowInt R g p = ambient R p :=
  (background_log hR p).2

lemma ambient_int (hR : 0 < R) : Integrable (fun p => ambient R p * rho R p) := by
  simpa only [g_mean hR] using (g_ok hR).rowInt

variable (m : Move R W)

lemma ratio_int {f : ℂ → ℝ} (hf : Integrable (fun p => f p * rho R p)) :
    Integrable (fun p => f p * rho R (m.rev p)) := by
  have hr : ∀ᵐ p ∂volume, ‖m.ratio p‖ ≤ 4 := ae_of_all _ fun p =>
    (Real.norm_of_nonneg (m.ratio_pos p).le).le.trans (m.ratio_le p)
  exact (hf.mul_bdd m.ratio_meas.aestronglyMeasurable hr).congr
    (ae_of_all _ fun p => by
      change f p * rho R p * m.ratio p = f p * rho R (m.rev p)
      rw [mul_assoc,mul_comm (rho R p),m.ratio_mul])

lemma e_int {f : ℂ → ℝ} (hf : Integrable (fun p => f p * rho R p)) :
    Integrable (fun p => f p * m.e p) := by
  simpa only [e, mul_sub, Pi.sub_def] using (m.ratio_int hf).sub hf

lemma moved_int {f : ℂ → ℝ} (hf : Integrable (fun p => f p * rho R p)) :
    Integrable (fun p => f (m.tx p) * rho R p) := by
  simpa only [Function.comp_def,m.rev_tx] using
    m.tx_pres.integrable_comp_of_integrable (m.ratio_int hf)

lemma integral_move {f : ℂ → ℝ} (hf : Integrable (fun p => f p * rho R p)) :
    (∫ p, f (m.tx p) * rho R p) = (∫ p, f p * rho R p) + ∫ p, f p * m.e p := by
  have h := (ellEquiv_preserving m.he' W m.y m.l).integral_comp'
    (fun p => f p * rho R (m.rev p))
  change (∫ p, f (m.tx p) * rho R (m.rev (m.tx p))) = _ at h
  simp only [m.rev_tx] at h
  rw [h,← integral_add hf (m.e_int hf)]
  exact integral_congr_ae (ae_of_all _ fun p => by unfold e; ring)

lemma e_integrable : Integrable m.e :=
  (m.rev_pres.integrable_comp_of_integrable (Green.rho_int m.hR)).sub (Green.rho_int m.hR)

lemma e_zero : (∫ p, m.e p) = 0 := by
  have hi : Integrable (fun p => 1 * rho R p) := by simpa using Green.rho_int m.hR
  have hh := m.integral_move (f:=fun _ => 1) hi
  simp only [one_mul] at hh
  linarith

end Move
end GSQ
