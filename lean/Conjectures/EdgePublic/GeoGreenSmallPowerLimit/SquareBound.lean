import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenBilinear
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Differentiate
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Scale

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Real

variable {f : Y → ℝ} {a t C : ℝ}

private lemma P_deriv (a : ℝ) (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun a => P a z) (dP a z/a) a := by
  have h := ((hasDerivAt_id' a).const_mul 2).mul
    (((hasDerivAt_id' a).neg.mul_const (1-z)).exp)
  unfold P dP g
  convert h using 1
  norm_num
  field_simp
  ring

private lemma L_deriv (a : ℝ) (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun a => lap a z) (dlap a z/a) a := by
  have h := ((((hasDerivAt_id' a).const_mul (-2)).mul_const z).add
    (((hasDerivAt_id' a).pow 2).mul_const (1-z^2))).mul
      (((hasDerivAt_id' a).neg.mul_const (1-z)).exp)
  unfold lap dlap g
  convert h using 1
  norm_num
  field_simp
  ring

private lemma cp : Continuous (Function.uncurry P) := by unfold Function.uncurry P g; fun_prop
private lemma cdp : Continuous (Function.uncurry dP) := by unfold Function.uncurry dP g; fun_prop
private lemma cl : Continuous (Function.uncurry lap) := by unfold Function.uncurry lap g; fun_prop
private lemma cdl : Continuous (Function.uncurry dlap) := by unfold Function.uncurry dlap g; fun_prop

private lemma mixed_pairing (a : ℝ) (hf : Integrable f μ) :
    pairing (P a) (dlap a) f = pairing (dP a) (lap a) f - pairing (P a) (lap a) f := by
  have h₁ : Integrable (fun w => operator (dP a) f w * operator (lap a) f w) μ := ci ((operator_cont (dP_cont a) hf).mul (operator_cont (lap_cont a) hf))
  have h₂ : Integrable (fun w => operator (P a) f w * operator (lap a) f w) μ := ci ((operator_cont (P_cont a) hf).mul (operator_cont (lap_cont a) hf))
  unfold pairing
  rw [operator_mixed a hf,← integral_sub h₁ h₂]
  simp only [sub_mul,conv,operator]

def N (f : Y → ℝ) (a : ℝ) := pairing (P a) (P a) f
def J (f : Y → ℝ) (a : ℝ) := N f a - 2*pairing (P a) (lap a) f
def cost (f : Y → ℝ) (a : ℝ) := ∫ w, conv a f w ^ 2 ∂μ

lemma cost_pair (f : Y → ℝ) (a : ℝ) : cost f a = pairing (lap a) (lap a) f := by
  simp only [cost,sq]
  rfl

lemma cost_cont (hf : Integrable f μ) : Continuous (cost f) := by
  rw [show cost f = fun a => pairing (lap a) (lap a) f from funext (cost_pair f)]
  exact pairing_joint hf cl cl

private lemma dN (ha : 0 < a) (hf : Integrable f μ) :
    HasDerivAt (N f) (2*pairing (dP a) (P a) f/a) a := by
  convert paired_deriv hf cp cdp cp cdp P_deriv P_deriv ha using 1 <;> try rfl
  rw [pairing_comm (P a) (dP a)]
  ring

private lemma dJ (ha : 0 < a) (hf : Integrable f μ) :
    HasDerivAt (J f)
      ((2*(pairing (dP a) (P a) f + pairing (lap a) (P a) f) -
        4*pairing (dP a) (lap a) f)/a) a := by
  have h := paired_deriv hf cp cdp cl cdl P_deriv L_deriv ha
  convert (dN ha hf).sub (h.const_mul 2) using 1 <;> try rfl
  rw [mixed_pairing a hf,pairing_comm (P a) (lap a)]
  ring

private lemma subcost (ha : 0 < a) (hf : Integrable f μ)
    (hf₂ : Integrable (fun y => f y ^ 2) μ) (hb : (∫ y, f y ^ 2 ∂μ) ≤ C) :
    4*cost f a/a ≤ deriv (J f) a + 20*C/a^2 := by
  have h₁ := (abs_le.mp (pairing_res_P ha hf hf₂)).1
  have h₂ := (abs_le.mp (pairing_res_lap ha hf hf₂)).2
  rw [cost_pair,(dJ ha hf).deriv]
  field_simp at h₁ h₂ ⊢
  linarith only [h₁,h₂,hb]

theorem square_flow (ht : 0 < t) (hf : Integrable f μ)
    (hf₂ : Integrable (fun y => f y ^ 2) μ) (hb : (∫ y, f y ^ 2 ∂μ) ≤ C) :
    Nonempty (Flow (fun v => cost f (t*v)) C (24*C/t)) := by
  let T := fun v => J f (t*v) - 20*C/(t*v)
  let B := fun v => v*N f (t*v)
  have hT (v : ℝ) (hv : 0 < v) :
      HasDerivAt T ((deriv (J f) (t*v) + 20*C/(t*v)^2)*t) v := by
    have hj := (dJ (mul_pos ht hv) hf).differentiableAt.hasDerivAt
    have hd := (hasDerivAt_id' v).const_mul t
    convert (hj.comp v hd).sub ((hasDerivAt_const v (20*C)).div hd (by positivity)) using 1 <;> try rfl
    simp only [mul_one]
    ring
  have hB (v : ℝ) (hv : 0 < v) :
      HasDerivAt B (N f (t*v) + 2*pairing (dP (t*v)) (P (t*v)) f) v := by
    have hd := (hasDerivAt_id' v).const_mul t
    convert (hasDerivAt_id' v).mul ((dN (mul_pos ht hv) hf).comp v hd) using 1 <;> try rfl
    simp only [Function.comp_apply,mul_one,one_mul]
    field_simp
  refine ⟨⟨T,B,((cost_cont hf).comp (continuous_const.mul continuous_id)).continuousOn,?_,
    fun v hv => (hB v hv).differentiableAt,fun v hv => (hT v hv).differentiableAt,?_,
    fun _ _ => integral_nonneg fun _ => sq_nonneg _,?_⟩⟩
  · intro v hv
    obtain ⟨hl,hu⟩ := pairing_P (mul_pos ht hv) hf hf₂
    exact ⟨mul_nonneg hv.le hl,mul_le_mul_of_nonneg_left (hu.trans hb) hv.le⟩
  · intro v hv
    rw [(hT v hv).deriv]
    exact le_trans (le_of_eq (by field_simp : 4*cost f (t*v)/v = 4*cost f (t*v)/(t*v)*t))
      (mul_le_mul_of_nonneg_right (subcost (mul_pos ht hv) hf hf₂ hb) ht.le)
  intro v hv
  have hr := abs_le.mp (pairing_res_P (mul_pos ht hv) hf hf₂)
  rw [(hB v hv).deriv]
  unfold T J
  rw [pairing_comm (P (t*v)) (lap (t*v))]
  have h₀ : 0 ≤ C := le_trans (integral_nonneg fun _ => sq_nonneg _) hb
  obtain ⟨h₁,h₂⟩ := hr
  rw [abs_le]
  field_simp at h₁ h₂ ⊢
  constructor <;> linarith only [h₀,h₁,h₂,hb]

end GLim.Heat
end
