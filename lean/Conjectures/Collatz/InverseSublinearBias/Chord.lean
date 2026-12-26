import Conjectures.Collatz.InverseSublinearBias.Rebate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

noncomputable section
open Finset
namespace SubBias

open Complex

def Far (e x : ℝ) := ∀ n : ℤ, e ≤ |x-n|
def residual (x : ℝ) := (round (2*x):ℝ) - 2*x

variable {x y e a b : ℝ} {d v : ℕ} {m : ℤ}

lemma residual_bound (x : ℝ) : |residual x| ≤ 1/2 := by
  rw [residual,abs_sub_comm]; exact abs_sub_round _

lemma integer_abs_one (hm : m ≠ 0) : (1:ℝ) ≤ |(m:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr hm))

lemma far_small (h : |x| ≤ 1/2) (he : e ≤ |x|) : Far e x := by
  intro n
  by_cases hn : n = 0
  · simpa [hn] using he
  have tt := abs_sub_le (n:ℝ) x 0
  simp only [sub_zero] at tt
  rw [abs_sub_comm (n:ℝ)] at tt
  linarith only [h,he,tt,integer_abs_one hn]

lemma Far.addZ (h : Far e x) (a : ℤ) : Far e (x+a) := by
  intro n
  rw [show x+a-n = x-↑(n-a) by push_cast; ring]
  exact h _

lemma Far.div (h : Far e x) (d : ℕ) : Far (e/3^d) (x/3^d) := by
  intro n
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^d)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert h (n*3^d) using 2
  push_cast
  ring

lemma Far.weaken (h : Far e x) (he : a ≤ e) : Far a x := fun _ => he.trans (h _)

lemma far_offset (hm : ¬(3:ℤ)^d ∣ m) (hv : |(2:ℝ)^v*x| ≤ 1/2) :
    Far ((1/2)/3^d) (2^v*((x+m)/3^d)) := by
  intro n
  rw [← mul_div_assoc,div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^d)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hne : (3:ℤ)^d*n-2^v*m ≠ 0 := by
    intro h
    exact hm ((cop32 d v).dvd_of_dvd_mul_left ⟨n,(sub_eq_zero.mp h).symm⟩)
  have hc := integer_abs_one hne
  have he := abs_sub_le (↑((3:ℤ)^d*n-2^v*m):ℝ) (2^v*x) 0
  simp only [sub_zero] at he
  rw [abs_sub_comm] at he
  push_cast at hc he
  rw [show 2^v*x-((3:ℝ)^d*n-2^v*m)=2^v*(x+m)-3^d*n by ring] at he
  linarith only [hc,he,hv]

lemma far_pair (h : 2*e ≤ |a-b|) (hh : |a-b| ≤ 1/2) : Far e a ∨ Far e b := by
  by_contra! ht
  obtain ⟨h1,h2⟩ := ht
  unfold Far at h1 h2
  push Not at h1 h2
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  have g := far_small hh h (u-v)
  rw [show a-b-↑(u-v)=(a-u)-(b-v) by push_cast; ring] at g
  linarith [abs_sub (a-u) (b-v)]

lemma chord (x : ℝ) : ‖ep x-1‖ = 2*|Real.sin (Real.pi*x)| := by
  rw [ep,show (x:ℂ)*(2*(Real.pi:ℂ)*I) = I*↑(2*Real.pi*x) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,show 2*Real.pi*x/2=Real.pi*x by ring]
  simp

lemma chord_low (h : Far e x) : 4*e ≤ ‖ep x-1‖ := by
  let z : ℝ := x-round x
  have he : e ≤ |z| := h _
  have hp := Real.pi_pos
  have ht : |Real.pi*z| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    have hv : |z| ≤ 1/2 := abs_sub_round _
    nlinarith
  have u := Real.mul_abs_le_abs_sin ht
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at u
  rw [ep_mod (y:=z) (round x) (by unfold z; ring),chord]
  linarith

lemma ep_dist (x y : ℝ) : ‖ep x-ep y‖ ≤ 2*Real.pi*|x-y| := by
  have e : ep x-ep y = (ep (x-y)-1) * ep y := by
    rw [sub_mul,one_mul,← ep_add,sub_add_cancel]
  rw [e,norm_mul,ep_norm,mul_one,chord]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [abs_mul,abs_of_pos Real.pi_pos,mul_assoc]

lemma parallelogram_ep (x : ℝ) : ‖ep x + 1‖^2 + ‖ep x - 1‖^2 = 4 := by
  have ht : ‖ep x‖^2 = 1 := by rw [ep_norm,one_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at ht ⊢
  linarith only [ht]

lemma pair_gap (he : 0 ≤ e) (h : Far e x) : ‖ep x + ep (x*2)‖ ≤ 2 - e^2 := by
  have h1 := chord_low h
  have h2 := parallelogram_ep x
  rw [show ep x+ep (x*2) = (ep x+1)*ep x by rw [add_mul,one_mul,←ep_add,mul_two,add_comm],
    norm_mul,ep_norm,mul_one]
  nlinarith only [sq_nonneg (‖ep x+1‖-2),h2,(sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h1]

end SubBias
