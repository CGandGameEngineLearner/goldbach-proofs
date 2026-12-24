import Conjectures.CenterManuscripts.PlaneHighDecision.DegreeField
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine SimplePole
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

noncomputable def rhs (a b : K) : K[X] := X ^ 3 + C a * X + C b

theorem rhs_deg (a b : K) : (rhs a b).natDegree = 3 := by
  simpa only [map_one, map_zero, one_mul, zero_mul, add_zero, rhs] using
    (natDegree_cubic (a := (1 : K)) (b := 0) (c := a) (d := b) one_ne_zero)

abbrev curve (a b : K) : Affine K := (shortCurve a b).toAffine

theorem short_rel (a b : K) : V (curve a b) ^ 2 = aeval (U (curve a b)) (rhs a b) := by
  have h := pair_rel (curve a b)
  change V (curve a b) ^ 2 = aeval (U (curve a b))
    (X ^ 3 + C (0 : K) * X ^ 2 + C a * X + C b) -
    aeval (U (curve a b)) (C (0 : K) * X + C 0) * V (curve a b) at h
  rw [map_zero, zero_mul, add_zero, zero_mul, add_zero, map_zero, zero_mul, sub_zero] at h
  exact h

theorem eval_lin_zero (E : Affine K) (p q : K[X])
    (he : aeval (U E) p + aeval (U E) q * V E = 0) : p = 0 ∧ q = 0 := by
  apply CoordinateRing.smul_basis_eq_zero (W' := E)
  apply IsFractionRing.injective E.CoordinateRing E.FunctionField
  rw [eval_pair, he, map_zero]

theorem extract_poly {d p D : K[X]} (hd : d ≠ 0) (he : p ^ 2 = d ^ 2 * D) :
    ∃ r, p = d * r ∧ r.natDegree ≤ D.natDegree := by
  obtain ⟨r, hr⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp
    (show d ^ 2 ∣ p ^ 2 from ⟨D, he⟩)
  refine ⟨r, hr, ?_⟩
  rw [hr, mul_pow] at he
  rw [← mul_left_cancel₀ (pow_ne_zero 2 hd) he, natDegree_pow]
  omega

variable [CharZero K]

theorem square_small (a b : K) (D : K[X]) (w : (curve a b).FunctionField)
    (hw : w ^ 2 = aeval (U (curve a b)) D) :
    ∃ p q : K[X], p.natDegree ≤ D.natDegree + 3 ∧ q.natDegree ≤ D.natDegree + 3 ∧
      w * aeval (U (curve a b)) (rhs a b) =
        aeval (U (curve a b)) p + aeval (U (curve a b)) q * V (curve a b) := by
  let E := curve a b
  let f := rhs a b
  have hf : f.natDegree = 3 := rhs_deg a b
  obtain ⟨p, q, d, hd, hz⟩ := represent E w
  have hd' : aeval (U E) d ≠ 0 := fun h => trU E ⟨_, hd, h⟩
  have he : (aeval (U E) p + aeval (U E) q * V E) ^ 2 =
      aeval (U E) d ^ 2 * aeval (U E) D := by
    rw [← (eq_div_iff hd').mp hz, mul_pow, hw, mul_comm]
  have hV : V E ^ 2 = aeval (U E) f := short_rel a b
  rw [add_sq, mul_pow, hV] at he
  have h := eval_lin_zero E (p ^ 2 + q ^ 2 * f - d ^ 2 * D) (2 * p * q) (by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [← he]
    ring)
  have hsq := sub_eq_zero.mp h.1
  rcases mul_eq_zero.mp h.2 with h | h
  · have hp := (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [hp, zero_pow (by decide : 2 ≠ 0), zero_add] at hsq
    obtain ⟨r, hr, hdeg⟩ := extract_poly hd (show (q * f) ^ 2 = d ^ 2 * (D * f) by
      rw [mul_pow, sq f, ← mul_assoc, hsq, mul_assoc])
    refine ⟨0, r, by simp, hdeg.trans (natDegree_mul_le.trans (by rw [hf])), ?_⟩
    change w * aeval (U E) f = _
    rw [hz, hp, map_zero, zero_add, zero_add, div_mul_eq_mul_div, div_eq_iff hd']
    have hr' := congrArg (aeval (U E)) hr
    rw [map_mul, map_mul] at hr'
    linear_combination V E * hr'
  · rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hsq
    obtain ⟨r, hr, hdeg⟩ := extract_poly hd hsq
    refine ⟨r * f, 0, natDegree_mul_le.trans (by rw [hf]; omega), by simp, ?_⟩
    change w * aeval (U E) f = _
    rw [hz, h, hr, map_mul, map_zero, zero_mul, add_zero, map_mul, add_zero,
      mul_div_cancel_left₀ _ hd']

end Conjectures.CenterManuscripts.PlaneHighAux
