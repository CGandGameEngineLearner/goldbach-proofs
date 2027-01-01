import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarMean

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {Ω J I : Type} [Fintype Ω] [Fintype I] {s : ℂ} {κ : ℝ}
  {w : Ω → ℝ} {y : Ω → J → I → Bool}

def avQ (w : Ω → ℝ) (y : Ω → J → I → Bool) (s : ℂ) (j : J) :=
  ∑ u, (w u:ℂ)*Q s (y u j)

lemma split_Q (x : I → Bool) (s : ℂ) :
    Q s x = ∑ A : Finset I, s^A.card * (up A x:ℂ) := by
  have e : Q s x = ∏ i, (1 + s * (if x i then (1:ℂ) else 0)) := by
    apply prod_congr rfl
    intro i _
    cases hx : x i <;> simp
  rw [e,prod_one_add,powerset_univ]
  simp only [prod_mul_distrib,prod_const,prod_boole,up,apply_ite ((↑) : ℝ → ℂ),
    Complex.ofReal_one,Complex.ofReal_zero]
  refine sum_congr rfl fun A _ => ?_
  by_cases hi : ∀ i ∈ A, x i = true <;> simp [hi]

lemma near_Q (x : I → Bool) (h : ‖s‖ ≤ 1) :
    ‖Q s x - 1‖ ≤ tall I * ‖s‖ := by
  rw [split_Q,show (1:ℂ) = ∑ A : Finset I, if A = ∅ then 1 else 0 by simp,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun A _ => show
      ‖s^A.card * (up A x:ℂ) - (if A = ∅ then 1 else 0)‖ ≤ ‖s‖ from ?_).trans_eq ?_)
  · by_cases he : A = ∅
    · simp [he,up]
    have hk : 1 ≤ A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hb := pow_le_pow_of_le_one (norm_nonneg _) h hk
    rw [pow_one] at hb
    simp only [he,ite_false,sub_zero,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans hb
    unfold up
    split <;> norm_num
  · rw [sum_const,card_univ,nsmul_eq_mul]
    rfl

lemma near_avQ (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (h : ‖s‖ ≤ 1) (j : J) :
    ‖avQ w y s j - 1‖ ≤ tall I * ‖s‖ := by
  have he : ∑ u, (w u:ℂ) * (Q s (y u j) - 1) = avQ w y s j - 1 := by
    simp only [avQ,mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,hs,Complex.ofReal_one]
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u, w u * (tall I * ‖s‖) := by
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw u)]
      exact mul_le_mul_of_nonneg_left (near_Q _ h) (hw u)
    _ = _ := by rw [← sum_mul,hs,one_mul]

def shiftUp (w : Ω → ℝ) (y : Ω → J → I → Bool) (u : Ω) (j : J) :=
  up univ (y u j) - mu w (fun v i => up univ (y v i)) j

theorem shift_le (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (u : Ω) (j : J) : |shiftUp w y u j| ≤ 1 := by
  have h (v : Ω) : 0 ≤ up univ (y v j) ∧ up univ (y v j) ≤ 1 := by
    unfold up
    split <;> norm_num
  have h0 := sum_nonneg (s:=univ) fun v _ => mul_nonneg (hw v) (h v).1
  have h1 := (sum_le_sum (s:=univ) fun v _ => mul_le_of_le_one_right (hw v) (h v).2).trans_eq hs
  unfold shiftUp mu
  dsimp
  exact abs_le.mpr ⟨by linarith only [h1,(h u).1], by linarith only [h0,(h u).2]⟩

lemma expanded (w : Ω → ℝ) (y : Ω → J → I → Bool) (s : ℂ) (u : Ω) (j : J) :
    Q s (y u j) - avQ w y s j =
    (∑ A, s^A.card * (under w y u j A:ℂ)) +
      s^Fintype.card I * (shiftUp w y u j:ℂ) := by
  have hv : avQ w y s j =
      ∑ A : Finset I, s^A.card * (mu w (fun v i => up A (y v i)) j:ℂ) := by
    simp only [mu,avQ,split_Q,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => sum_congr rfl fun v _ => ?_
    ring
  rw [hv,split_Q,← sum_sub_distrib]
  symm
  rw [show s^Fintype.card I * (shiftUp w y u j:ℂ) =
      ∑ A : Finset I, if A = univ then s^Fintype.card I * (shiftUp w y u j:ℂ)
      else 0 by simp,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : A = univ
  · simp [h,under,shiftUp,mul_sub]
  simp [h,under,mul_sub]

structure Angle (I : Type) [Fintype I] (s : ℂ) (κ : ℝ) : Prop where
  pos : 0 < ‖s‖
  small : ‖s‖ ≤ 1
  size : tall I * ‖s‖ ≤ κ/4
  zero : (s^Fintype.card I).re = 0
  radial : ‖s‖ ≤ 2*s.re
  tiny : ‖s‖^Fintype.card I ≤ κ
  bound : κ ≤ 1

lemma Angle.norm (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (j : J) :
    1/2 ≤ ‖avQ w y s j‖ ∧ ‖avQ w y s j‖ ≤ 2 := by
  have h := (near_avQ hw hs y g.small j).trans g.size
  have hl := abs_norm_sub_norm_le (avQ w y s j) 1
  rw [norm_one] at hl
  have h' := abs_le.mp (hl.trans h)
  constructor <;> linarith only [h'.1,h'.2,g.bound]

lemma Angle.inv (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (j : J) : ‖(avQ w y s j)⁻¹‖ ≤ 2 := by
  have h := (g.norm hw hs y j).1
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith : 0 < ‖avQ w y s j‖)]
  linarith

end FTOD.HalfPulse.Scalar
