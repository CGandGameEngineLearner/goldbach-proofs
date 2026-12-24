import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Clearing

namespace X13.Cover

open Polynomial NumberField

noncomputable section

private theorem const_quotient {p : ℚ[X]} (hp : p.natDegree ≤ 6) (hd : F ∣ p) :
    ∃ c : ℚ, p = C c*F := by
  obtain ⟨r,hr⟩ := hd
  have hd0 : r.natDegree = 0 := by
    by_cases h : r = 0
    · simp [h]
    rw [hr, natDegree_mul monic_F.ne_zero h, deg_F] at hp
    omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd0
  exact ⟨c, hr.trans (mul_comm _ _)⟩

private theorem lift_pencil {u : ℤ[X]} {v w q : ℚ[X]} {a : V} {σ : ℚ}
    (hu : Form u) (hns : ¬ SquareForm u) (hv : v.natDegree ≤ 3)
    (he : F - v^2 = rat u*w) (hq : q.natDegree ≤ 2)
    (hd : F ∣ (pencil (rat u) v a)^2 - C σ*rat u*q^2) :
    (pencil (rat u) v a)^2 - C σ*rat u*q^2 = C (a 0)^2*F := by
  have hdu : (rat u).natDegree ≤ 2 := by rw [rat_deg]; exact hu.2
  have hdp := pencil_deg a hdu hv
  have hdeg : ((pencil (rat u) v a)^2 - C σ*rat u*q^2).natDegree ≤ 6 := by
    compute_degree!; omega
  obtain ⟨c,hc⟩ := const_quotient hdeg hd
  suffices h : (a 0)^2 - c = 0 by
    rw [hc, ← map_pow, sub_eq_zero.mp h]
  by_contra h
  apply rat_not_dvd hu hns
  apply (C_unit h).dvd_mul_left.mp
  refine ⟨C (a 0)^2*w - 2*C (a 0)*v*lin a - rat u*(lin a)^2 + C σ*q^2, ?_⟩
  rw [map_sub, map_pow]
  unfold pencil at hc
  linear_combination C (a 0)^2 * he + hc

private theorem residual_ne {p u q : ℚ[X]} {σ t : ℚ}
    (hd : p.natDegree ≤ 3) (ht : t ≠ 0) (he : p^2 - C σ*u*q^2 = C t^2*F) :
    q ≠ 0 := by
  intro hh
  rw [hh, zero_pow (by decide), mul_zero, sub_zero] at he
  have hp := irred_F.prime.dvd_of_dvd_pow
    (show F ∣ p^2 from by rw [he]; exact dvd_mul_left _ _)
  have h0 : p ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at he
    exact mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr ht)) monic_F.ne_zero he.symm
  have hn := natDegree_le_of_dvd hp h0
  rw [deg_F] at hn
  omega

private theorem rescale {p u q : ℚ[X]} {t σ b : ℚ}
    (ht : t ≠ 0) (he : p^2 - C σ*u*(C b*q)^2 = C t^2*F) :
    F - (C t⁻¹*p)^2 = C (-σ*(t⁻¹*b)^2)*u*q^2 := by
  have h0 : C t⁻¹ * C t = 1 := by rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  rw [map_mul, map_neg, map_pow, map_mul]
  linear_combination -(C t⁻¹)^2 * he - (C t⁻¹ * C t + 1) * F * h0

theorem halve {u : ℤ[X]} {v : ℚ[X]} (hp : Pair u v) (hns : ¬SquareForm u)
    (hs : IsSquare (aeval z (rat u))) :
    ∃ (q : ℤ[X]) (h l : ℚ[X]) (a : ℚ), Form q ∧ h.natDegree ≤ 3 ∧ l.natDegree ≤ 1 ∧
      h - v = rat u*l ∧ a ≠ 0 ∧ F - h^2 = C a*rat u*(rat q)^2 := by
  obtain ⟨hu,hv,w,hw,he⟩ := hp
  obtain ⟨r,hr⟩ := hs
  rw [← sq] at hr
  have hdu : (rat u).natDegree ≤ 2 := by rw [rat_deg]; exact hu.2
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hr
    exact rat_nonzero hns (z_short (by omega) hr)
  obtain ⟨a,q,σ,ha,hq,hσ,hd⟩ := conic hdu hv hw he hr hr0
  have ht := transversal hu hns ha hq hσ hd
  have hp := pencil_deg a hdu hv
  have hc := lift_pencil hu hns hv he hq hd
  obtain ⟨p,b,hp',hb,hbq⟩ := integral_form hq (residual_ne hp ht hc)
  refine ⟨p, C (a 0)⁻¹*pencil (rat u) v a, C (a 0)⁻¹*lin a,
      -σ*((a 0)⁻¹*b)^2, hp', ?_, ?_, ?_, ?_, ?_⟩
  · rwa [natDegree_C_mul (inv_ne_zero ht)]
  · rw [natDegree_C_mul (inv_ne_zero ht)]
    exact lin_deg a
  · rw [pencil, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one]
    ring
  · exact mul_ne_zero (neg_ne_zero.mpr hσ) (pow_ne_zero _ (mul_ne_zero (inv_ne_zero ht) hb))
  · rw [hbq] at hc
    exact rescale ht hc

end
end X13.Cover
