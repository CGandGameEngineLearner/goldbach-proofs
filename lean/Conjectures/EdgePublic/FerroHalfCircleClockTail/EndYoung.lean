import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndCompare
import Conjectures.EdgePublic.FerroHalfCircleClockTail.ShiftBeta

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}

lemma weight_abs (h : ℝ) (σ : Perm (X l)) :
    weight |h| σ = weight h σ := by
  rcases le_total 0 h with hp|hp
  · rw [abs_of_nonneg hp]
  simp only [weight,abs_of_nonpos hp,neg_mul,neg_div,Real.cosh_neg]

lemma young_field (hh : |h| ≤ 2*d) (σ : Perm (X l)) :
    weight h σ ≤ Real.exp (d * V l) * weight 0 σ := by
  rw [← weight_abs h σ,← div_le_iff₀ (weight_pos 0 σ)]
  exact (bonus_max l (abs_nonneg _) σ).trans (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hh (volume_pos l).le]))

lemma young_rate (hb : 0 < β) (hB : 0 < b) (d : ℝ) (n : ℕ) :
    (b/4)^n ≤ Real.exp (3*d) * (β/4)^n +
      Real.exp (-(3*d)) * (b^2/β/4)^n := by
  let a := Real.exp (3*d) * (β/4)^n
  let c := Real.exp (-(3*d)) * (b^2/β/4)^n
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have he : a*c = ((b/4)^n)^2 := by
    unfold a c
    rw [mul_mul_mul_comm, ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,
      ← mul_pow,pow_right_comm]
    congr 1
    field_simp
  change (b/4)^n ≤ a+c
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith only [he, sq_nonneg (a-c), mul_nonneg ha hc]

lemma young_single (hb : 0 < β) (hB : 0 < b) (hh : |h| ≤ 2*d) (n : ℕ)
    (σ : Perm (X l)) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    (b/4)^n * (weight h σ * f) ≤
    Real.exp (4*d*V l) * ((β/4)^n * (weight 0 σ * f)) +
      Real.exp (-2*d*V l) * ((b^2/β/4)^n * (weight 0 σ * 1)) := by
  have hw := (weight_pos 0 σ).le
  refine (mul_le_mul (young_rate hb hB (d*V l) n)
    (mul_le_mul_of_nonneg_right (young_field hh σ) hf)
    (mul_nonneg (weight_pos _ _).le hf) (by positivity)).trans ?_
  rw [add_mul]
  apply add_le_add
  · refine le_of_eq ?_
    rw [show 4*d*(V l:ℝ) = 3*(d*V l)+d*V l by ring,Real.exp_add]
    ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf'
      (by positivity : 0 ≤ Real.exp (d*V l)*weight 0 σ)) (by positivity)).trans_eq ?_
    rw [show -2*d*(V l:ℝ) = -(3*(d*V l))+d*V l by ring,Real.exp_add]
    ring

lemma young_sum (hb : 0 < β) (hB : 0 < b) (hh : |h| ≤ 2*d)
    (f : Finset (E l) → ℝ) (hf : ∀ A, 0 ≤ f A) (hf' : ∀ A, f A ≤ 1) :
    slab l b h f ≤
    Real.exp (4*d*V l) * slab l β 0 f +
      Real.exp (-2*d*V l) * part l (b^2/β) 0 := by
  have h₁ := (slab_summable l β 0 f).hasSum.mul_left (Real.exp (4*d*V l))
  have h₂ := (slab_summable l (b^2/β) 0 (fun _ => 1)).hasSum.mul_left (Real.exp (-2*d*V l))
  rw [← slab_one]
  refine hasSum_le ?_ (slab_summable l b h f).hasSum (h₁.add h₂)
  intro k
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right
      (young_single hb hB hh (k.1+k.2) ((FSM.net (tau l) i).trans (FSM.net (tau l) j))
        (hf (univ.image i)) (hf' (univ.image i)))
      (show 0 ≤ (k.1.factorial:ℝ) * k.2.factorial by positivity)).trans_eq ?_)
  all_goals ring

end FTOD.HC.Final
