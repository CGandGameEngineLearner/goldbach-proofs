import Mathlib
/- The scale bound follows SurplusAffineMarkedMean.Scale. -/
open Filter
noncomputable section
namespace SAXTMR
def Y (N : ℕ) := Real.sqrt N * Real.exp (-3 * (Real.log (Real.log N)) ^ 4)

lemma scale {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/2 - δ/2) ≤ Y N := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp ht
  filter_upwards [eventually_ge_atTop 2, ht'.eventually (gt_mem_nhds (by positivity : 0 < δ/6))]
    with N hN hs
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := Real.log_pos hN1
  simp only [Function.comp_apply, one_mul, add_zero] at hs
  have h := (div_lt_iff₀ hL).mp hs
  rw [Y, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0,
    ← Real.exp_add, Real.exp_le_exp]
  linarith

def sigma (N : ℕ) : ℝ := by
  classical
  exact 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

lemma sn (N : ℕ) : 0 ≤ sigma N := by
  unfold sigma
  refine mul_nonneg (mul_nonneg (by norm_num) (tprod_nonneg fun p => ?_))
    (Finset.prod_nonneg fun p hp => ?_)
  · split
    · next h =>
      have hu : (2:ℝ) < p := by exact_mod_cast h.2
      have hv : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
      exact sub_nonneg.mpr (div_le_one_of_le₀ hv (sq_nonneg _))
    · norm_num
  · have hu : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)

set_option maxHeartbeats 1500000 in
lemma assemble (N : ℕ) (X : Finset ℕ) (P B y z : ℕ → ℝ)
    (a M b t E η : ℝ) (hm : 0 ≤ M) (_ht : 0 < t)
    (ht' : (4 + |1-b|)*t = η) (hp : ∀ x, 0 ≤ P x) (hb : ∀ x, 0 ≤ B x) :
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    |a - br (P-B) z| ≤ t →
    br (P+B) (fun n => |y n-z n|) ≤ t →
    |br P y - E| ≤ t →
    |br B y - b*E| ≤ t →
    |E-1| ≤ t → |a - (1-b)| ≤ η := by
  intro br ha hd h1 h2 h3
  have hv : |br (P-B) y - br (P-B) z| ≤ t := by
    refine le_trans ?_ hd
    unfold br
    rw [← sub_div, abs_div, abs_of_nonneg hm, ← Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ hm
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← mul_sub, abs_mul, Pi.sub_apply, Pi.add_apply]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [abs_of_nonneg (hp x), abs_of_nonneg (hb x)] using abs_sub (P x) (B x)
  have heq : br (P-B) y = br P y - br B y := by
    simp only [br, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_div]
  have h4 : |(1-b)*(E-1)| ≤ |1-b| * t := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  rw [heq] at hv
  rw [abs_le] at ha hv h1 h2 h4 ⊢
  constructor <;> linarith
end SAXTMR
