import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarArray

noncomputable section
namespace FTOD.Press.Sample
open Finset
open scoped Classical

variable {Ω J : Type} [Fintype Ω] [Fintype J] {t α x : ℝ}

omit [Fintype Ω] in
private lemma plus_row (X Y χ : Ω → J → ℝ)
    (h : ∀ u j, (put X Y χ u j).Ok) (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000)
    (hx : |x| ≤ 1) (u v : Ω) :
    Real.exp (-100*t*α^3*(Fintype.card J:ℝ)) *
      (Real.exp (t*α^2*x*∑ j,χ u j) * Real.exp (-(t*α^2*x)*∑ j,χ v j)) ≤
      ∏ j, localPlus t α x (put X Y χ u j) (put X Y χ v j) := by
  let f := fun j => t*α^2*x*((put X Y χ u j).c-(put X Y χ v j).c) - 100*t*α^3
  have he : ∏ j, Real.exp (f j) ≤
      ∏ j, localPlus t α x (put X Y χ u j) (put X Y χ v j) :=
    by
      refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos (f j)).le) ?_
      intro j _
      unfold f localPlus
      exact Slot.lower (h u j) (h v j) ht hta ha hx
  refine le_trans (le_of_eq ?_) he
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_sum]
  simp only [f,put]
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  ring

theorem plus_bound (w : Ω → ℝ) (X Y χ : Ω → J → ℝ)
    (hw : ∀ u, 0 ≤ w u) (h : ∀ u j, (put X Y χ u j).Ok)
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000) (hx : |x| ≤ 1) :
    Real.exp (-100*t*α^3*(Fintype.card J:ℝ)) *
      (signPart w χ (t*α^2*x) * signPart w χ (-(t*α^2*x))) ≤
      ‖∑ ι, (prob t ι:ℂ) * (row w X Y χ t α ι x * row w X Y χ t α ι (-(x:ℂ)))‖ := by
  rw [pair_plus, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [signPart,signPart,sum_mul,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (plus_row X Y χ h ht hta ha hx u v)
    (mul_nonneg (hw u) (hw v)))
  ring

private lemma collapse (w : Ω → ℝ) (hw : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1)
    (X Y χ : Ω → J → ℝ) (t α : ℝ) (z : ℂ) {b : ℝ}
    (ha : ∀ u, (∑ v, w v * ∏ j, ‖localMix t α z (put X Y χ u j) (put X Y χ v j)‖) ≤ b) :
    (∑ ι, prob t ι * ‖row w X Y χ t α ι z‖^2) ≤ b := by
  refine (pair_mix_bound w X Y χ hw t α z).trans ?_
  calc
    _ ≤ ∑ u, w u*b := by
      refine sum_le_sum fun u _ => ?_
      simp only [mul_assoc (w u), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (ha u) (hw u)
    _ = b := by rw [← sum_mul,hw1, one_mul]

theorem mixed_bound (w : Ω → ℝ) (X Y χ : Ω → J → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1) (h : ∀ u j, (put X Y χ u j).Ok)
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∑ ι, prob t ι * ‖row w X Y χ t α ι z‖^2) ≤
      Real.exp (24*t*α^2*(Fintype.card J:ℝ)) := by
  apply collapse w hw hw1
  intro u
  calc
    _ ≤ ∑ v, w v * ∏ _j : J, Real.exp (24*t*α^2) := by
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hw v)
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [localMix_norm]
      exact Slot.upper_all (h u j) (h v j) ht hta ha hz
    _ = _ := by rw [← sum_mul,hw1,one_mul,← Real.exp_sum,sum_const,card_univ,nsmul_eq_mul,mul_comm]

omit [Fintype Ω] in
private lemma zero_row (X Y χ : Ω → J → ℝ) (h : ∀ u j, (put X Y χ u j).Ok)
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000) (u v : Ω) :
    (∏ j, ‖localMix t α 0 (put X Y χ u j) (put X Y χ v j)‖) ≤
    Real.exp (12*t*α^3*(Fintype.card J:ℝ)) *
      Real.exp (4*t*α^2*∑ j, ((X u j+Y u j)/2)*(X v j+Y v j)) := by
  let f := fun j => 2*t*α^2*(X u j + Y u j)*(X v j + Y v j) + 12*t*α^3
  have he : (∏ j, ‖localMix t α 0 (put X Y χ u j) (put X Y χ v j)‖) ≤
      ∏ j, Real.exp (f j) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [localMix_norm]
    exact Slot.upper_zero (h u j) (h v j) ht hta ha
  refine he.trans_eq ?_
  rw [← Real.exp_sum,← Real.exp_add]
  unfold f
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Finset.mul_sum,add_comm]
  congr 2
  · ring
  · exact sum_congr rfl fun _ _ => by ring

theorem zero_bound (w : Ω → ℝ) (X Y χ : Ω → J → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1) (h : ∀ u j, (put X Y χ u j).Ok)
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000)
    (hmgf : ∀ c : J → ℝ, (∀ j, |c j| ≤ 1) → ∀ d : ℝ, 0 ≤ d → d ≤ t/2 →
      ∑ u, w u * Real.exp (d * ∑ j, c j * (X u j + Y u j)) ≤
        Real.exp (16*d^2*(Fintype.card J:ℝ)/t)) :
    (∑ ι, prob t ι * ‖row w X Y χ t α ι 0‖^2) ≤
      Real.exp (268*t*α^3*(Fintype.card J:ℝ)) := by
  apply collapse w hw hw1
  intro u
  have hα := ht.trans_le hta
  have hd : 4*t*α^2 ≤ t/2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le ha 2) ht.le,ht]
  have hm := hmgf (fun j => (X u j + Y u j)/2) (fun j => by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_one (by norm_num)]
    exact (h u j).sum_le) (4*t*α^2) (by positivity) hd
  refine (sum_le_sum (s:=univ) fun v _ =>
    mul_le_mul_of_nonneg_left (zero_row X Y χ h ht hta ha u v) (hw v)).trans ?_
  simp only [mul_left_comm (w _) (Real.exp (12*_*_*_)), ← mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left (ha.trans (by norm_num : (1:ℝ)/1000 ≤ 1))
    (by positivity : 0 ≤ t*α^3*(Fintype.card J:ℝ))
  rw [show 16*(4*t*α^2)^2*(Fintype.card J:ℝ)/t = 256*t*α^4*(Fintype.card J:ℝ) by
    field_simp; ring]
  linarith only [hh]

end FTOD.Press.Sample
