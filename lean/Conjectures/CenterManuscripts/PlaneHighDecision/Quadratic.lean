import Conjectures.CenterManuscripts.PlaneHighDecision.Square

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {n : ℕ}

def small (n : ℕ) (a : FracData K) : Prop :=
  a.p.natDegree ≤ n ∧ a.q.natDegree ≤ n ∧ a.d.natDegree ≤ n

theorem quad_rel (a b : K) (z : (curve a b).FunctionField) :
    ∃ p : K[X][Y], p ≠ 0 ∧ aevalAeval (U (curve a b)) z p = 0 ∧ p.natDegree ≤ 2 := by
  let E := curve a b
  obtain ⟨p, q, d, hd, he⟩ := represent E z
  let g := C (d ^ 2) * Y ^ 2 + C (-(2 * d * p)) * Y + C (p ^ 2 - q ^ 2 * rhs a b)
  have hg : g.natDegree = 2 := natDegree_quadratic (pow_ne_zero _ hd)
  refine ⟨g, fun h => by simp [h] at hg, ?_, hg.le⟩
  have hz := (eq_div_iff (show aeval (U E) d ≠ 0 from fun h => trU E ⟨_, hd, h⟩)).mp he
  have hh := congrArg (fun r => (r - aeval (U E) p) ^ 2) hz
  rw [add_sub_cancel_left, mul_pow, short_rel a b] at hh
  simp only [g, map_add, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_sub, map_neg,
    map_ofNat]
  linear_combination hh

variable [CharZero K]

theorem quad_small (a b : K) (z : (curve a b).FunctionField)
    (A B G : K[X]) (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n) (hg : G.natDegree ≤ n)
    (hn : A = 0 → B = 0 → G = 0 → False)
    (he : aeval (U (curve a b)) A * z ^ 2 + aeval (U (curve a b)) B * z +
      aeval (U (curve a b)) G = 0) :
    ∃ c : FracData K, small (2 * n + 3) c ∧ c.d ≠ 0 ∧ c.value (curve a b) = z := by
  let E := curve a b
  have htr (p : K[X]) (hp : p ≠ 0) : aeval (U E) p ≠ 0 := fun h => trU E ⟨p, hp, h⟩
  by_cases h : A = 0
  · rw [h, map_zero, zero_mul, zero_add] at he
    have hh : B ≠ 0 := by
      intro ht
      rw [ht, map_zero, zero_mul, zero_add] at he
      exact htr G (hn h ht) he
    refine ⟨⟨-G, 0, B⟩, ⟨by simp; omega, by simp, by dsimp; omega⟩, hh, ?_⟩
    simp only [FracData.value, map_neg, map_zero, zero_mul, add_zero]
    rw [div_eq_iff (htr B hh)]
    linear_combination -he
  let D := B ^ 2 - 4 * A * G
  have hd : D.natDegree ≤ 2 * n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow]; omega
    · refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
      simp; omega
  let w := 2 * aeval (U E) A * z + aeval (U E) B
  have he' : w ^ 2 = aeval (U E) D := by
    simp only [w, D, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination 4 * aeval (U E) A * he
  obtain ⟨p, q, hp, hq, hv⟩ := square_small a b D w he'
  let f := rhs a b
  have hf : f.natDegree = 3 := rhs_deg a b
  have hfn : f ≠ 0 := fun e => by simp [e] at hf
  have hdn : 2 * A * f ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h) hfn
  refine ⟨⟨p - B * f, q, 2 * A * f⟩, ⟨?_, by dsimp; omega, ?_⟩, hdn, ?_⟩
  · refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    exact natDegree_mul_le.trans (by omega)
  · refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
    simp; omega
  · change (aeval (U E) (p - B * f) + aeval (U E) q * V E) / aeval (U E) (2 * A * f) = z
    rw [div_eq_iff (htr _ hdn), map_sub, map_mul, map_mul, map_mul, map_ofNat]
    unfold w at hv
    linear_combination -hv

theorem rel_small (a b : K) (z : (curve a b).FunctionField)
    (p : K[X][Y]) (hp : p ≠ 0) (he : aevalAeval z (U (curve a b)) p = 0)
    (hd : p.natDegree ≤ n) :
    ∃ c : FracData K, small (2 * n + 3) c ∧ c.d ≠ 0 ∧ c.value (curve a b) = z := by
  obtain ⟨q, hq, hv, hdeg⟩ := quad_rel a b z
  obtain ⟨r, hr, hrq, hz⟩ := irreducible_relation _ _ q hq hv
  have h₂ := (natDegree_le_of_dvd hrq hq).trans hdeg
  have hdiv := minimal_dvd (trU (curve a b)) hr hz
    ((Bivariate.aevalAeval_swap _ _ p).trans he)
  have hswap : Bivariate.swap r ∣ p := by
    simpa only [Bivariate.swap_swap_apply] using map_dvd Bivariate.swap hdiv
  have hc (i : ℕ) := (coeff_bound r i).trans ((natDegree_le_of_dvd hswap hp).trans hd)
  have hr' : r = C (r.coeff 2) * Y ^ 2 + C (r.coeff 1) * Y + C (r.coeff 0) := by
    have h := r.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at h
    exact h.trans (by ring)
  apply quad_small a b z _ _ _ (hc 2) (hc 1) (hc 0)
  · intro h g k
    exact hr.ne_zero (hr'.trans (by rw [h, g, k]; simp))
  · rw [hr'] at hz
    simpa only [map_add, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] using hz

end Conjectures.CenterManuscripts.PlaneHighAux
