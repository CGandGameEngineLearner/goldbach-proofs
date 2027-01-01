import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PotSquare
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.BackgroundLog

noncomputable section
namespace GSQ
open MeasureTheory Metric GeoLogCrit Finset

variable {n : ℕ} {R : ℝ} {x : Fin n → ℂ}

def MicroMass (x : Fin n → ℂ) (R D : ℝ) : Prop :=
  ∀ (c : ℂ) (s : ℝ), 1 ≤ s → ∀ (M : ℝ), 0 ≤ M → ∀ f : ℂ → ℝ,
    (∀ p, p ∉ ball c s → f p = 0) → (∀ p, |f p| ≤ M) →
    |nu x R f| ≤ D * M * s^2

theorem micro_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (a : S 2) (x : Fin n → ℂ),
    CapScale.Opt 0 (chart a (Real.sqrt n) ∘ x) → MicroMass x (Real.sqrt n) D := by
  obtain ⟨C,hC,hh⟩ := near_bound
  refine ⟨C+Real.pi,by positivity,?_⟩
  intro n hn a x ho c s hs M hM f hz hf
  let R := Real.sqrt n
  have hs' : 0 ≤ s := by linarith
  have h1 : |∑ i, f (x i)| ≤ C * s^2 * M := by
    have he : (∑ i, f (x i)) = ∑ i ∈ near x c s, f (x i) := by
      symm
      refine sum_subset (subset_univ _) fun i hi h => hz _ (fun hi' => h ?_)
      exact mem_filter.mpr ⟨hi, by linarith [mem_ball.mp hi']⟩
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ near x c s, M := sum_le_sum fun _ _ => hf _
      _ = _ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hh hn a x ho c s hs) hM
  have h2 : |∫ p, f p * rho R p| ≤ s^2 * Real.pi * M := by
    have h0 (p : ℂ) (h : p ∉ ball c s) : f p * rho R p = 0 := by rw [hz p h,zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,← Real.norm_eq_abs]
    have hc : IntegrableOn (fun _ => M) (ball c s) := integrableOn_const measure_ball_lt_top.ne
    have he : (∫ _ in ball c s, M) = s^2 * Real.pi * M := by
      rw [setIntegral_const,complex_ball c hs',smul_eq_mul]
    apply le_trans _ he.le
    apply norm_integral_le_of_norm_le hc
    filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (rho_pos _ _).le]
    exact (mul_le_of_le_one_right (abs_nonneg _) (rho_le_one _ _)).trans (hf p)
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem pair_micro_bound {D B T A : ℝ} {K : ℂ → ℂ → ℝ} (c : ℂ)
    (hx : MicroMass x R D) (hD : 0 ≤ D) (hBT : 1 ≤ B*T) (hA : 0 ≤ A)
    (hfar : ∀ p q, 2 ≤ ‖p-q‖ → K p q = 0)
    (hz : ∀ p q, p ∉ ball c (B*T) → q ∉ ball c (B*T) → K p q = 0)
    (hk : ∀ p q, |K p q| ≤ A) :
    |nu x R (fun p => nu x R (K p))| ≤ 36 * D^2 * B^2 * A * T^2 := by
  have hi (p : ℂ) : |nu x R (K p)| ≤ D * A * 2^2 := by
    refine hx p 2 (by norm_num) A hA (K p) ?_ (hk p)
    intro q h
    apply hfar
    rw [norm_sub_rev,← dist_eq_norm]
    exact le_of_not_gt fun e => h (mem_ball.mpr e)
  have ho (p : ℂ) (h : p ∉ ball c (3*(B*T))) : nu x R (K p) = 0 := by
    have hl := le_of_not_gt fun e => h (mem_ball.mpr e)
    have he : K p = fun _ => 0 := by
      funext q
      rcases le_or_gt 2 ‖p-q‖ with hq|hq
      · exact hfar p q hq
      rw [← dist_eq_norm] at hq
      refine hz p q (fun e => ?_) (fun e => ?_)
      · linarith [mem_ball.mp e]
      · linarith [mem_ball.mp e, dist_triangle p q c]
    rw [he]
    simp [nu]
  exact (hx c (3*(B*T)) (by linarith) _ (by positivity) _ ho hi).trans_eq (by ring)

theorem pair_nu_offdiag {K H : ℂ → ℂ → ℝ} (R : ℝ) (hx : Function.Injective x)
    (hd : ∀ p, K p p = 0) (h : ∀ p q, p ≠ q → K p q = H p q) :
    nu x R (fun p => nu x R (K p)) =
      nu x R (fun p => nu x R (H p)) - ∑ i, H (x i) (x i) := by
  have hbg (p : ℂ) :
      (∫ q, K p q * rho R q) = ∫ q, H p q * rho R q := by
    have hne : ∀ᵐ q ∂(volume : Measure ℂ), p ≠ q := by simp [ae_iff]
    apply integral_congr_ae
    filter_upwards [hne] with q hq
    rw [h _ _ hq]
  have hrow (i : Fin n) :
      nu x R (K (x i)) = nu x R (H (x i)) - H (x i) (x i) := by
    have he (j : Fin n) :
        K (x i) (x j) = H (x i) (x j) - if j = i then H (x i) (x i) else 0 := by
      by_cases hji : j = i
      · subst j
        simp [hd]
      rw [h _ _ (hx.ne (Ne.symm hji)),ite_eq_right hji,sub_zero]
    simp only [nu,he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,hbg]
    ring
  have houter :
      (∫ p, nu x R (K p) * rho R p) = ∫ p, nu x R (H p) * rho R p := by
    have hne : ∀ᵐ p ∂(volume : Measure ℂ), ∀ i, p ≠ x i := by
      rw [ae_all_iff]
      intro i
      simp [ae_iff]
    apply integral_congr_ae
    filter_upwards [hne] with p hp
    simp only [nu,hbg,fun i => h p _ (hp i)]
  conv_lhs => rw [nu,houter]
  conv_rhs => lhs; rw [nu]
  simp only [hrow,sum_sub_distrib]
  ring

end GSQ
