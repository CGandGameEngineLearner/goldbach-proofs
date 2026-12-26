import Conjectures.ArxivProblems.HoweRigidTwo.SmallOrder

/-! A lower bound for a conditional inclusion probability. The exponential
moment prevents a heavy class from consisting mainly of very small sets. -/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.OddMoment
open JointBernoulli OldBernoulliClass Real
noncomputable section

variable {ι G : Type*} [CommGroup G] [Fintype G] {p : ℝ}

theorem weight_nonneg (B : Finset ι) (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι) :
    0 ≤ bernoulliWeight B (fun _ => p) J :=
  mul_nonneg (prod_nonneg fun _ _ => hp) (prod_nonneg fun _ _ => sub_nonneg.mpr hp1)

theorem small_exp : exp (-1) ≤ 2/5 := by
  have h : (5:ℝ)/2 ≤ exp 1 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/6+1) (add_one_le_exp (1/6)) 6
    rw [← exp_nat_mul] at h₁
    norm_num at h₁
    linarith only [h₁]
  rw [exp_neg,← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)

theorem small_sets (B : Finset ι) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ J ∈ B.powerset, bernoulliWeight B (fun _ => p) J * exp (-(J.card : ℝ))) ≤
      exp (-(3/5)*p*(B.card : ℝ)) := by
  have h : p*exp (-1)+(1-p) ≤ exp (-(3/5)*p) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left small_exp hp]
  calc
    _ = ∏ _i ∈ B, (p*exp (-1)+(1-p)) := by
      rw [prod_add (fun _ : ι => p*exp (-1)) (fun _ => 1-p) B]
      apply sum_congr rfl
      intro J _
      rw [bernoulliWeight,prod_const,prod_const,prod_const,mul_pow,← exp_nat_mul,
        mul_neg_one]
      ring
    _ ≤ (exp (-(3/5)*p))^B.card := by
      rw [prod_const]
      exact pow_le_pow_left₀ (add_nonneg (by positivity) (sub_nonneg.mpr hp1)) h _
    _ = _ := by rw [← exp_nat_mul,mul_comm (B.card : ℝ)]

theorem tilt (B : Finset ι) (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset (Finset ι))
    (hF : F ⊆ B.powerset) (h : ∑ J ∈ F, bernoulliWeight B (fun _ => p) J * (J.card : ℝ) ≤
      p * B.card / 2 * ∑ J ∈ F, bernoulliWeight B (fun _ => p) J) :
    (∑ J ∈ F, bernoulliWeight B (fun _ => p) J) ≤ exp (- (p * B.card / 10)) := by
  let w := bernoulliWeight B (fun _ => p)
  let c := p * (B.card : ℝ) / 2
  have hi (J : Finset ι) : w J * (c + 1 - (J.card : ℝ)) ≤
      exp c * (w J * exp (-(J.card : ℝ))) := by
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg B hp hp1 J)
    exact le_trans (by linarith : c+1-(J.card : ℝ) ≤ c + -(J.card : ℝ) + 1)
      (add_one_le_exp _)
  have hw (J : Finset ι) : 0 ≤ w J * exp (-(J.card : ℝ)) :=
    mul_nonneg (weight_nonneg B hp hp1 J) (exp_pos _).le
  calc
    _ ≤ ∑ J ∈ F, w J * (c+1-(J.card : ℝ)) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul]
      change (∑ J ∈ F, w J*(J.card : ℝ)) ≤ c * ∑ J ∈ F, w J at h
      change (∑ J ∈ F, w J) ≤ _
      linarith only [h]
    _ ≤ ∑ J ∈ F, exp c * (w J * exp (-(J.card : ℝ))) := sum_le_sum fun J _ => hi J
    _ ≤ exp c * exp (-(3/5)*p*(B.card : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hF (fun J _ _ => hw J)).trans (small_sets B hp hp1))
        (exp_pos _).le
    _ = _ := by rw [← exp_add]; unfold c; congr 1; ring

theorem frequent (B : Finset ι) (b : ι → G) (g : G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : 1/(Fintype.card G : ℝ) ≤ mass B p b g)
    (hlog : log (Fintype.card G : ℝ) < p * B.card / 10) :
    ∃ i ∈ B, p/2 * mass B p b g ≤
      ∑ J ∈ B.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight B (fun _ => p) J := by
  by_contra! h
  let F := B.powerset.filter (fun J => (∏ k ∈ J, b k) = g)
  let w := bernoulliWeight B (fun _ => p)
  have hf (J : Finset ι) (hJ : J ∈ F) : J ⊆ B := mem_powerset.mp (mem_filter.mp hJ).1
  have hh : mass B p b g ≤ exp (-(p*B.card/10)) := by
    apply tilt B hp hp1 F (filter_subset _ _)
    rw [MasterSupport.sum_weight_card_tags F B (fun J => J) (bernoulliWeight B (fun _ => p)) hf]
    calc
      _ ≤ ∑ _i ∈ B, p/2 * mass B p b g := by
        refine sum_le_sum fun i hi => ?_
        have he : F.filter (fun J => i ∈ J) =
            B.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) := by
          ext J; simp [F,and_comm,and_left_comm,and_assoc]
        rw [he]
        exact (h i hi).le
      _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold mass F; ring
  have hx : exp (-(p*B.card/10)) < 1/(Fintype.card G : ℝ) := by
    have hp' : 0 < (Fintype.card G : ℝ) := by positivity
    convert exp_lt_exp.mpr (neg_lt_neg hlog) using 1
    rw [exp_neg,exp_log hp',one_div]
  exact (not_le_of_gt hx) (hm.trans hh)

end
end RigidTwo.OddMoment
