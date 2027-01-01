import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecPlanar
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllBridge
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairRay

noncomputable section
namespace GSQ
open MeasureTheory Metric

structure Move (R W : ℝ) where
  η : ℂ
  y : ℂ
  l : ℝ
  hR : 0 < R
  hW : 1 ≤ W
  hle : W ≤ R/8
  he : ‖η‖ ≤ 1/4
  hy : ‖y‖ ≤ R
  hl : 0 ≤ l

namespace Move
variable {R W : ℝ} (m : Move R W)

def tx := ellMap m.η W m.y m.l

def rev := ellRev m.η W m.y m.l

def e (p : ℂ) := rho R (m.rev p) - rho R p

def v (p : ℂ) := Real.log (b R p) - Real.log (b R (m.tx p))

def ratio (p : ℂ) := rho R (m.rev p) / rho R p

lemma he' : ‖m.η‖ < 1 := by linarith [m.he]

lemma posW (m : Move R W) : 0 < W := zero_lt_one.trans_le m.hW

lemma rev_tx (p : ℂ) : m.rev (m.tx p) = p := ellRev_map m.he' _ _ _ _

lemma tx_rev (p : ℂ) : m.tx (m.rev p) = p := ellMap_rev m.he' _ _ _ _

lemma tx_pres : MeasurePreserving m.tx volume volume := ellMap_preserving m.he' _ _ _

lemma rev_pres : MeasurePreserving m.rev volume volume := ellRev_preserving m.he' _ _ _

lemma tx_inj : Function.Injective m.tx := Function.LeftInverse.injective m.rev_tx

lemma tx_local {p : ℂ} (h : m.tx p ≠ p) :
    p ∈ ball m.y (2*W) ∧ m.tx p ∈ ball m.y (2*W) := by
  simp only [mem_ball,dist_eq_norm]
  exact ellMap_local m.he m.posW m.hl h

lemma rev_local {p : ℂ} (h : m.rev p ≠ p) :
    p ∈ ball m.y (2*W) ∧ m.rev p ∈ ball m.y (2*W) := by
  simp only [mem_ball,dist_eq_norm]
  exact ellRev_local m.he m.posW m.hl h

lemma tx_eq {p : ℂ} (h : p ∉ ball m.y (2*W)) : m.tx p = p :=
  by_contra fun hn => h (m.tx_local hn).1

lemma rev_eq {p : ℂ} (h : p ∉ ball m.y (2*W)) : m.rev p = p :=
  by_contra fun hn => h (m.rev_local hn).1

lemma e_out {p : ℂ} (h : p ∉ ball m.y (2*W)) : m.e p = 0 := by
  rw [e,m.rev_eq h,sub_self]

lemma v_out {p : ℂ} (h : p ∉ ball m.y (2*W)) : m.v p = 0 := by
  rw [v,m.tx_eq h,sub_self]

lemma norm_le {p : ℂ} (h : p ∈ ball m.y (2*W)) : ‖p‖ ≤ 2*R := by
  have ha := dist_triangle p m.y 0
  rw [dist_zero_right,dist_zero_right] at ha
  linarith [mem_ball.mp h,m.hy,m.hle,m.hR]

lemma close {p q : ℂ} (hp : p ∈ ball m.y (2*W)) (hq : q ∈ ball m.y (2*W)) :
    ‖p-q‖ < 4*W := by
  rw [← dist_eq_norm]
  linarith [mem_ball.mp hp,mem_ball.mp hq,dist_triangle_right p q m.y]

lemma bs_le {p : ℂ} (h : p ∈ ball m.y (2*W)) : b R p ^ 2 ≤ 2 := by
  have hR := m.hR
  rw [b_sq]
  have hh := pow_le_pow_left₀ (norm_nonneg p) (m.norm_le h) 2
  have hd : ‖p‖^2 / (4*R^2) ≤ 1 :=
    (div_le_one (by positivity : 0 < 4*R^2)).mpr (by nlinarith)
  linarith

lemma bs_diff {p q : ℂ} (hp : p ∈ ball m.y (2*W)) (hq : q ∈ ball m.y (2*W)) :
    |b R p ^ 2 - b R q ^ 2| ≤ 4*W/R := by
  have hR := m.hR
  have hW := m.posW
  have h1 := (abs_norm_sub_norm_le p q).trans (m.close hp hq).le
  have h2 : ‖p‖ + ‖q‖ ≤ 4*R := by linarith [m.norm_le hp,m.norm_le hq]
  rw [b_sq,b_sq,add_sub_add_left_eq_sub,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < 4*R^2),sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖p‖+‖q‖)]
  calc
    _ ≤ 4*R * (4*W) / (4*R^2) := by
      exact div_le_div_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp

lemma log_b_one {p q : ℂ} (hp : p ∈ ball m.y (2*W)) (hq : q ∈ ball m.y (2*W)) :
    Real.log (b R p) - Real.log (b R q) ≤ 2*W/R := by
  have hh := (le_abs_self _).trans (m.bs_diff hp hq)
  have hR := m.hR
  have hW := m.posW
  have h1 : b R p ^ 2 / b R q ^ 2 - 1 ≤ 4*W/R := by
    apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ (sq_pos_of_pos (b_pos _ _))]
    have hb := one_le_pow₀ (b_ge_one R q) (n:=2)
    linarith only [hh,mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*W/R by positivity)]
  have h2 := (Real.log_le_sub_one_of_pos
    (div_pos (sq_pos_of_pos (b_pos R p)) (sq_pos_of_pos (b_pos R q)))).trans h1
  rw [Real.log_div (sq_pos_of_pos (b_pos _ _)).ne' (sq_pos_of_pos (b_pos _ _)).ne',
    Real.log_pow,Real.log_pow,Nat.cast_ofNat] at h2
  rw [show 4*W/R = 2*(2*W/R) by ring] at h2
  linarith only [h2]

lemma v_bound (p : ℂ) : |m.v p| ≤ 2*W/R := by
  have hR := m.hR
  have hW := m.posW
  by_cases h : m.tx p = p
  · rw [v,h,sub_self,abs_zero]
    positivity
  obtain ⟨hp,hq⟩ := m.tx_local h
  exact abs_sub_le_iff.mpr ⟨m.log_b_one hp hq,m.log_b_one hq hp⟩

lemma rho_diff {p q : ℂ} (hp : p ∈ ball m.y (2*W)) (hq : q ∈ ball m.y (2*W)) :
    |rho R p - rho R q| ≤ 16*W/R := by
  have hR := m.hR
  have hW := m.posW
  have h1 : |b R q ^ 4 - b R p ^ 4| ≤ 16*W/R := by
    have hh : b R q ^ 2 + b R p ^ 2 ≤ 4 := by linarith [m.bs_le hp,m.bs_le hq]
    rw [show b R q ^ 4 - b R p ^ 4 = (b R q ^ 2 - b R p ^ 2)*(b R q ^ 2 + b R p ^ 2) by ring,
      abs_mul,abs_of_nonneg (show 0 ≤ b R q ^ 2 + b R p ^ 2 by positivity)]
    exact (mul_le_mul (m.bs_diff hq hp) hh (by positivity) (by positivity)).trans_eq (by ring)
  have hb := b_pos R p
  have hc := b_pos R q
  have hpi := Real.pi_pos
  have heq : rho R p - rho R q = (b R q ^ 4 - b R p ^ 4) /
      (4*Real.pi*b R p^4*b R q^4) := by unfold rho; field_simp
  have h2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 4*Real.pi by linarith [Real.pi_gt_three])
      (one_le_pow₀ (b_ge_one R p) (n:=4))) (one_le_pow₀ (b_ge_one R q) (n:=4))
  rw [heq,abs_div,abs_of_pos (zero_lt_one.trans_le h2)]
  exact (div_le_self (abs_nonneg _) h2).trans h1

lemma e_bound (p : ℂ) : |m.e p| ≤ 16*W/R := by
  by_cases h : m.rev p = p
  · have hR := m.hR
    have hW := m.posW
    rw [e,h,sub_self,abs_zero]
    positivity
  obtain ⟨hp,hq⟩ := m.rev_local h
  exact m.rho_diff hq hp

lemma ratio_mul (p : ℂ) : m.ratio p * rho R p = rho R (m.rev p) :=
  div_mul_cancel₀ _ (rho_pos R p).ne'

lemma ratio_pos (p : ℂ) : 0 < m.ratio p := div_pos (rho_pos _ _) (rho_pos _ _)

lemma ratio_le (p : ℂ) : m.ratio p ≤ 4 := by
  by_cases h : m.rev p = p
  · rw [ratio,h,div_self (rho_pos R p).ne']
    norm_num
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (m.bs_le (m.rev_local h).1) 2
  have hp := b_pos R p
  have hq := b_pos R (m.rev p)
  have hpi := Real.pi_pos
  have h2 : m.ratio p = b R p^4 / b R (m.rev p)^4 := by unfold ratio rho; field_simp
  rw [h2,div_le_iff₀ (by positivity)]
  nlinarith [one_le_pow₀ (b_ge_one R (m.rev p)) (n:=4)]

lemma ratio_meas : Measurable m.ratio :=
  ((Green.contRho R).measurable.comp m.rev_pres.measurable).div (Green.contRho R).measurable

end Move
end GSQ
