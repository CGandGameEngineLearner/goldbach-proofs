import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarCoeff
import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarBounds

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {Ω J I : Type} [Fintype Ω] [Fintype I] {s : ℂ} {κ : ℝ}
  {w : Ω → ℝ} {y : Ω → J → I → Bool} {χ : Ω → J → ℝ}

def lowerQ (w : Ω → ℝ) (y : Ω → J → I → Bool) (s : ℂ) (u : Ω) (j : J) :=
  ∑ A : Finset I, ((avQ w y s j)⁻¹ * s^A.card) * (under w y u j A:ℂ)

def tile (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ)
    (c : J → ℝ) (s : ℂ) (u : Ω) (j : J) : Cell :=
  ⟨(avQ w y s j)⁻¹ * Q s (y u j), lowerQ w y s u j, c j * χ u j⟩

theorem Angle.ne (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (j : J) : avQ w y s j ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (g.norm hw hs y j).1)

theorem Angle.inv_near (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (j : J) : ‖(avQ w y s j)⁻¹ - 1‖ ≤ κ := by
  have h := g.ne hw hs y j
  rw [show (avQ w y s j)⁻¹ - 1 = (avQ w y s j)⁻¹ * (1-avQ w y s j) by
    rw [mul_sub,inv_mul_cancel₀ h,mul_one]]
  rw [norm_mul,norm_sub_rev 1]
  have hκ := g.tiny.trans' (pow_nonneg (norm_nonneg _) _)
  exact (mul_le_mul (g.inv hw hs y j) ((near_avQ hw hs y g.small j).trans g.size)
    (norm_nonneg _) (by norm_num)).trans (by linarith)

lemma Angle.tile_ok (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (hχ : ∀ u j, |χ u j| ≤ 1) {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1)
    (u : Ω) (j : J) : (tile w y χ c s u j).Ok (‖s‖^Fintype.card I) κ := by
  have h := g.ne hw hs y j
  have hi := g.inv hw hs y j
  have hr := shift_le hw hs y u j
  have ht : (avQ w y s j)⁻¹ * Q s (y u j) - 1 =
      (avQ w y s j)⁻¹ * (Q s (y u j) - avQ w y s j) := by rw [mul_sub,inv_mul_cancel₀ h]
  have hl : (avQ w y s j)⁻¹ * (Q s (y u j) - avQ w y s j) - lowerQ w y s u j =
      (avQ w y s j)⁻¹ * (s^Fintype.card I * (shiftUp w y u j : ℂ)) := by
    rw [expanded,mul_add,mul_sum,lowerQ,add_sub_right_comm]
    simp only [mul_assoc,sub_self,zero_add]
  simp only [Cell.Ok,tile,ht,hl]
  refine ⟨?_,?_,?_,?_⟩
  · have hx := (norm_sub_le (Q s (y u j) - 1) (avQ w y s j - 1)).trans
      (add_le_add ((near_Q _ g.small).trans g.size) ((near_avQ hw hs y g.small j).trans g.size))
    rw [sub_sub_sub_cancel_right] at hx
    rw [norm_mul]
    exact (mul_le_mul hi hx (norm_nonneg _) (by norm_num)).trans (by linarith)
  · rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hi (mul_le_of_le_one_right (by positivity) hr) (by positivity) (by norm_num)
  · let b := s^Fintype.card I * (shiftUp w y u j : ℂ)
    have hb : b.re = 0 := by simp [b,g.zero]
    have hu : ‖b‖ ≤ ‖s‖^Fintype.card I := by
      rw [show b = _ from rfl,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) hr
    have he := (Complex.abs_re_le_norm _).trans
      ((norm_mul_le _ _).trans (mul_le_mul (g.inv_near hw hs y j) hu (norm_nonneg _)
        (g.tiny.trans' (pow_nonneg (norm_nonneg _) _))))
    rw [sub_mul,one_mul,Complex.sub_re,hb,sub_zero,mul_comm κ] at he
    exact he
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ _ _)).trans (hc j)

def radius (I : Type) [Fintype I] : ℝ := ((1:ℝ)/16)^Fintype.card I / 2

theorem radius_pos (I : Type) [Fintype I] : 0 < radius I := by unfold radius; positivity

theorem radius_small (I : Type) [Fintype I] : radius I ≤ 1 := by
  unfold radius
  have ht := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num : (1:ℝ)/16 ≤ 1) (n:=Fintype.card I)
  linarith only [ht]

theorem Angle.room (g : Angle I s κ) {v z : ℂ} {c : ℝ} (hv : ‖v‖ ≤ 2)
    (hz : ‖z‖ ≤ radius I) (hc : |c| ≤ 1) :
    ‖v * (↑(‖s‖^Fintype.card I) * z * c)‖ ≤ (s.re/8)^Fintype.card I := by
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖s‖ ^ Fintype.card I)]
  refine (mul_le_mul hv ((mul_le_of_le_one_right (by positivity) hc).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))) (by positivity) (by norm_num)).trans ?_
  unfold radius
  rw [show 2 * (‖s‖ ^ Fintype.card I * ((1/16:ℝ)^Fintype.card I / 2)) =
    (‖s‖ * (1/16))^Fintype.card I by rw [mul_pow];ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [g.radial]) _

end FTOD.HalfPulse.Scalar
