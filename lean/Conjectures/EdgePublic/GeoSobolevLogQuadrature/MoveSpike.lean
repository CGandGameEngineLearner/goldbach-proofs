import Conjectures.EdgePublic.GeoSobolevLogQuadrature.MoveTransport

noncomputable section
namespace GSQ
namespace Move
open MeasureTheory Filter Metric Finset

variable {R W : ℝ} (m : Move R W)

def spMass : ℝ := ∫ z, spike z

lemma spMass_nn : 0 ≤ spMass := integral_nonneg spike_nn

def sp (W : ℝ) (p q : ℂ) : ℝ := spike ((4*W)⁻¹ • (p-q))

lemma sp_int (hW : 0 < W) (p : ℂ) : Integrable (sp W p) :=
  (spike_int.comp_smul (by positivity : (4*W)⁻¹ ≠ 0)).comp_sub_left p

lemma sp_integral (hW : 0 < W) (p : ℂ) :
    (∫ q, sp W p q) = (4*W)^2 * spMass := by
  refine (integral_sub_left_eq_self (fun z : ℂ => spike ((4*W)⁻¹ • z)) volume p).trans ?_
  rw [Measure.integral_comp_inv_smul_of_nonneg volume spike (show 0 ≤ 4*W by positivity),
    Complex.finrank_real_complex,smul_eq_mul]
  rfl

lemma sp_bound {p q : ℂ} (hd : ‖p-q‖ < 4*W) (hne : p ≠ q) :
    |g p q - Real.log (4*W)| ≤ sp W p q := by
  have hl := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu := hl.trans hd
  have hx : ‖(4*W)⁻¹ • (p-q)‖ = ‖p-q‖ / (4*W) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),div_eq_inv_mul]
  have hh : ‖p-q‖ / (4*W) < 1 := (div_lt_one hu).mpr hd
  have ha := div_pos hl hu
  rw [g,← Real.log_div hl.ne' hu.ne',abs_of_nonpos (Real.log_nonpos ha.le hh.le),
    sp,spike_small (hx.trans_lt hh),hx]
  have hj := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at hj
  linarith only [hj]

lemma E_normalized (p : ℂ) :
    m.E p = ∫ q, (g p q - Real.log (4*W)) * m.e q := by
  have hi := m.e_int (f:=g p) ((g_ok m.hR).row p)
  simp only [E,sub_mul,integral_sub hi (m.e_integrable.const_mul _),integral_const_mul,
    m.e_zero,mul_zero,sub_zero]

lemma E_bound {p : ℂ} (hp : p ∈ ball m.y (2*W)) :
    |m.E p| ≤ (4*W)^2 * spMass * (16*W/R) := by
  have hR := m.hR
  have hW := m.posW
  have hne : ∀ᵐ q ∂(volume : Measure ℂ), p ≠ q := by simp [ae_iff]
  rw [m.E_normalized,← Real.norm_eq_abs,← sp_integral hW p,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((sp_int hW p).mul_const _)
  filter_upwards [hne] with q hq
  rw [Real.norm_eq_abs,abs_mul]
  by_cases he : q ∈ ball m.y (2*W)
  · exact mul_le_mul (sp_bound (m.close hp he) hq) (m.e_bound q) (abs_nonneg _) (spike_nn _)
  rw [m.e_out he,abs_zero,mul_zero]
  exact mul_nonneg (spike_nn _) (by positivity)

lemma psi_out {p : ℂ} (hp : p ∉ ball m.y (2*W)) : m.ψ p = 0 := by
  rw [ψ,m.tx_eq hp,sub_self]

lemma psi_bound (p : ℂ) :
    |m.ψ p| ≤ 2 * ((4*W)^2 * spMass * (16*W/R)) := by
  have hR := m.hR
  have hW := m.posW
  by_cases he : m.tx p = p
  · rw [ψ,he,sub_self,abs_zero]
    have hs := spMass_nn
    positivity
  obtain ⟨hp,hq⟩ := m.tx_local he
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (m.E_bound hq) (m.E_bound hp))

lemma pot_error {F : ℂ → ℝ} {C : ℝ} (h : LocalSq F m.y (2*W) C) :
    |∫ p, F p * m.e p| ≤ (C + Real.pi) * (2*W)^2 * (16*W/R) := by
  have hW := m.posW
  have hR := m.hR
  have hi := h.1
  have hj : IntegrableOn (fun _ => (1:ℝ)) (ball m.y (2*W)) :=
    integrableOn_const measure_ball_lt_top.ne
  have hb (p : ℂ) (hp : p ∉ ball m.y (2*W)) : F p * m.e p = 0 := by
    rw [m.e_out hp,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hb,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p in ball m.y (2*W), ((F p)^2 + 1) * (16*W/R) := by
      apply norm_integral_le_of_norm_le ((hi.fun_add hj).mul_const _)
      filter_upwards with p
      rw [Real.norm_eq_abs,abs_mul]
      have hh : |F p| ≤ (F p)^2 + 1 := by
        nlinarith only [sq_nonneg (|F p|-1),sq_abs (F p),abs_nonneg (F p)]
      exact mul_le_mul hh (m.e_bound p) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [integral_mul_const,integral_add hi hj,setIntegral_const,
        complex_ball m.y (by positivity : 0 ≤ 2*W),smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((add_le_add_left h.2 _).trans_eq (by ring))
        (by positivity)

variable {n : ℕ} {x : Fin n → ℂ} {D C : ℝ}

lemma sum_abs {M : ℝ} (hx : PlanarData x R 64 D C) (hM : 0 ≤ M)
    (f : ℂ → ℝ) (h : ∀ p, |f p| ≤ M) (hz : ∀ p, p ∉ ball m.y (2*W) → f p = 0) :
    |∑ i, f (x i)| ≤ D * W^2 * M := by
  have he : (∑ i, f (x i)) = ∑ i ∈ near x m.y W, f (x i) := by
    symm
    refine sum_subset (subset_univ _) fun i hi hi' => hz _ fun hp => hi' ?_
    exact mem_filter.mpr ⟨hi,(mem_ball.mp hp).le⟩
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ near x m.y W, M := sum_le_sum fun _ _ => h _
    _ = _ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hx.hnear m.y W m.hW) hM

lemma pot_bound (hx : PlanarData x R 64 D C) :
    |∫ p, pot x R (offset x R) p * m.e p| ≤ (C + Real.pi) * (2*W)^2 * (16*W/R) := by
  exact m.pot_error (hx.hsq m.y (2*W) (by linarith [m.hW]) (by linarith [m.hy,m.hle,m.hR]))

end Move
end GSQ
