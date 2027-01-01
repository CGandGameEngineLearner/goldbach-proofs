import Conjectures.EdgePublic.FerroFixedLengthConcentration.Estimate
import Conjectures.EdgePublic.FerroFixedLengthConcentration.FinishClaim

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ} {β t ε r q : ℝ}

def ideal (f : Spins l D → X l → ℝ) (a c : X l → ℝ) (u : Spins l D) :=
  ∑ x, a x * (f u x - c x)

def actual (k : ℕ) (a c : X l → ℝ) (σ : Perm (X l)) :=
  ∑ x, a x * (long k σ x - c x)

lemma use_spin (f : Spins l D → X l → ℝ) (c : X l → ℝ) (k : ℕ)
    (hb : 0 < β) (hr : 0 < r) (hq : 0 < q)
    (hqr : 8*q ≤ r*ε) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hc : ∑ u, ((∑ p, joint β t p u) / part l β t) * Real.exp (r*ideal f a c u) ≤
      Real.exp (ε/4*r*V l)) :
    expect D β t (fun p u => tilt k a q p * (ideal f a c u - ε/2*V l)) ≤ 0 := by
  let B := q*V l
  let C := ε/4*V l
  have hc' : expect D β t (fun (_ : FixedClock.Path l D) u => Real.exp (r*ideal f a c u)) ≤
      part l β t * Real.exp (r*C) := by
    unfold expect
    rw [sum_comm]
    simp only [div_mul_eq_mul_div,← Finset.sum_div] at hc
    rw [div_le_iff₀ (part_pos l hb t)] at hc
    simp only [← sum_mul]
    rwa [show r*C = ε*r*V l/4 by unfold C;ring,mul_comm (part l β t)]
  have tx (p : FixedClock.Path l D) (u : Spins l D) :
      r * (tilt k a q p * (ideal f a c u - ε/2*V l)) ≤
      Real.exp (-B-r*C) * Real.exp (r*ideal f a c u) - Real.exp (-B) := by
    have hm := tilt_size k a ha hq p
    rw [show ε/2*V l = 2*C by unfold C;ring]
    exact FixedClock.FinishCost.tangent hm.1 hm.2 (by
      unfold B C
      linarith only [mul_le_mul_of_nonneg_right hqr (volume_pos l).le])
  have h := exp_mono (t:=t) hb tx
  rw [exp_mul,← expect_sub,exp_mul,exp_const] at h
  have h1 := mul_le_mul_of_nonneg_left hc' (Real.exp_pos (-B-r*C)).le
  rw [mul_left_comm _ (part l β t),← Real.exp_add,sub_add_cancel,mul_comm (part l β t)] at h1
  exact nonpos_of_mul_nonpos_right (by linarith only [h,h1]) hr

lemma apply_tilt (k : ℕ) (hb : 0 < β) (hq : 0 < q)
    (a c : X l → ℝ)
    (hh : expect D β t (fun p _ => tilt k a q p * (actual k a c (net p) - ε*V l)) ≤ 0) :
    total l β (fun σ => weight t σ * Real.exp (q * actual k a c σ)) ≤
      part l β t * Real.exp (ε*q*V l) := by
  let C := ∑ x, a x * c x
  have h (p : FixedClock.Path l D) (_ : Spins l D) :
      Real.exp (q * actual k a c (net p)) - Real.exp (ε*q*V l) ≤
        (q * Real.exp (-(q*C))) * (tilt k a q p * (actual k a c (net p) - ε*V l)) := by
    rw [show ε*q*V l = q*(ε*V l) by ring,tilt]
    have he : score k a (net p) = actual k a c (net p) + C := by
      simp only [score,actual,C,mul_sub,sum_sub_distrib,sub_add_cancel]
    rw [he]
    exact FixedClock.FinishCost.back q
  have hi := exp_mono (t:=t) hb h
  rw [← expect_sub,exp_const,exp_mul] at hi
  have h₁ := hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)
  rw [expect_plain,mul_comm (Real.exp _),sub_nonpos] at h₁
  rw [← sum_law (D:=D)]
  simpa only [mul_assoc] using h₁

end FTOD.FLC
