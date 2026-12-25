import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Expand

/-! Second order jets of the coordinates x, y at the two branches. Generic in the branch P
and in the ring map rho : B -> Q[X]/(P^3). -/

open Polynomial

namespace QCF
noncomputable section

variable {k : ℕ} (P : ℚ[X]) (rho : BB k →+* EN P 3)

theorem cop_t (L M : ℚ[X]) : IsCoprime (1 + P * L + P ^ 2 * M) (P ^ 3) := by
  apply IsCoprime.pow_right
  exact ⟨1, -(L + P * M), by ring⟩

theorem cop_s (c : ℚ[X]) : IsCoprime (C 2 + P ^ 2 * c) (P ^ 3) := by
  apply IsCoprime.pow_right
  refine ⟨C (1 / 2), -(C (1 / 2) * P * c), ?_⟩
  have : (C (1 / 2) * C 2 : ℚ[X]) = 1 := by rw [← C_mul]; norm_num
  linear_combination this

theorem rho_nat (e : ℕ) : rho (e : BB k) = mkN P 3 (C (e : ℚ)) := by
  rw [map_natCast, map_natCast, map_natCast]

theorem jetx_one (u xb : BB k) (e : ℕ) (L M : ℚ[X])
    (hu : rho u = mkN P 3 (1 + P * L + P ^ 2 * M))
    (heq : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2) * (1 + 17 * (e : BB k) * (u - 1))) :
    rho (7 + 17 * xb) = mkN P 3 (-(P ^ 2 * L ^ 2)) := by
  obtain ⟨Q, hQ⟩ := mkN_surj P 3 (rho (7 + 17 * xb))
  have e1 := congrArg rho heq
  rw [map_mul rho u, hQ] at e1
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at e1
  rw [hu, rho_nat] at e1
  have e' : mkN P 3 ((1 + P * L + P ^ 2 * M) * Q) =
      mkN P 3 ((1 + P * L + P ^ 2 * M - 1) ^ 2 * (1 + P * L + P ^ 2 * M - 2) *
        (1 + 17 * C (e : ℚ) * (1 + P * L + P ^ 2 * M - 1))) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    exact e1
  rw [mkN_eq_iff] at e'
  rw [hQ, mkN_eq_iff]
  set E := C (e : ℚ)
  have hid : (1 + P * L + P ^ 2 * M) * Q - (1 + P * L + P ^ 2 * M - 1) ^ 2 *
      (1 + P * L + P ^ 2 * M - 2) * (1 + 17 * E * (1 + P * L + P ^ 2 * M - 1)) =
      (1 + P * L + P ^ 2 * M) * (Q - -(P ^ 2 * L ^ 2)) + P ^ 3 *
      (-17 * P ^ 5 * M ^ 4 * E - 68 * P ^ 4 * L * M ^ 3 * E +
        P ^ 3 * (-102 * L ^ 2 * M ^ 2 * E + 17 * M ^ 3 * E - M ^ 3) +
        P ^ 2 * (-68 * L ^ 3 * M * E + 51 * L * M ^ 2 * E - 3 * L * M ^ 2) +
        P * (-17 * L ^ 4 * E + 51 * L ^ 2 * M * E - 4 * L ^ 2 * M + M ^ 2) +
        17 * L ^ 3 * E - 2 * L ^ 3 + 2 * L * M) := by
    ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  exact (cop_t P L M).symm.dvd_of_dvd_mul_left e2

theorem jety_one (u yb : BB k) (L M : ℚ[X])
    (hu : rho u = mkN P 3 (1 + P * L + P ^ 2 * M))
    (heq : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2) :
    rho (14 + 17 * yb) = 0 := by
  obtain ⟨Q, hQ⟩ := mkN_surj P 3 (rho (14 + 17 * yb))
  have e := congrArg rho heq
  rw [map_mul rho u, hQ] at e
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at e
  rw [hu] at e
  have e' : mkN P 3 ((1 + P * L + P ^ 2 * M) * Q) =
      mkN P 3 ((1 + P * L + P ^ 2 * M - 1) ^ 3 * (1 + P * L + P ^ 2 * M - 2) ^ 2) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    exact e
  rw [mkN_eq_iff] at e'
  rw [hQ, mkN_eq_zero]
  have hid : (1 + P * L + P ^ 2 * M) * Q -
      (1 + P * L + P ^ 2 * M - 1) ^ 3 * (1 + P * L + P ^ 2 * M - 2) ^ 2 =
      (1 + P * L + P ^ 2 * M) * Q +
      P ^ 3 * (-((L + P * M) ^ 3 * (P * L + P ^ 2 * M - 1) ^ 2)) := by
    ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  exact (cop_t P L M).symm.dvd_of_dvd_mul_left e2

theorem jetx_two (u xb : BB k) (e : ℕ) (c : ℚ[X])
    (hu : rho u = mkN P 3 (C 2 + P ^ 2 * c))
    (heq : u * (7 + 17 * xb) = (u - 1) ^ 2 * (u - 2) * (1 + 17 * (e : BB k) * (u - 1))) :
    rho (7 + 17 * xb) = mkN P 3 (P ^ 2 * (c * C ((1 + 17 * (e : ℚ)) / 2))) := by
  obtain ⟨Q, hQ⟩ := mkN_surj P 3 (rho (7 + 17 * xb))
  have e1 := congrArg rho heq
  rw [map_mul rho u, hQ] at e1
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at e1
  rw [hu, rho_nat] at e1
  have e' : mkN P 3 ((C 2 + P ^ 2 * c) * Q) =
      mkN P 3 ((C 2 + P ^ 2 * c - 1) ^ 2 * (C 2 + P ^ 2 * c - 2) *
        (1 + 17 * C (e : ℚ) * (C 2 + P ^ 2 * c - 1))) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    exact e1
  rw [mkN_eq_iff] at e'
  rw [hQ, mkN_eq_iff]
  have hid : (C 2 + P ^ 2 * c) * Q - (C 2 + P ^ 2 * c - 1) ^ 2 * (C 2 + P ^ 2 * c - 2) *
      (1 + 17 * C (e : ℚ) * (C 2 + P ^ 2 * c - 1)) =
      (C 2 + P ^ 2 * c) * (Q - P ^ 2 * (c * C ((1 + 17 * (e : ℚ)) / 2))) + P ^ 3 *
      (-17 * P ^ 5 * c ^ 4 * C (e : ℚ) + P ^ 3 * (-51 * c ^ 3 * C (e : ℚ) - c ^ 3) +
        P * (C (-85 / 2) * c ^ 2 * C (e : ℚ) - C (3 / 2) * c ^ 2)) := by
    apply Polynomial.funext; intro t
    simp; ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  exact (cop_s P c).symm.dvd_of_dvd_mul_left e2

theorem jety_two (u yb : BB k) (c : ℚ[X])
    (hu : rho u = mkN P 3 (C 2 + P ^ 2 * c))
    (heq : u * (14 + 17 * yb) = (u - 1) ^ 3 * (u - 2) ^ 2) :
    rho (14 + 17 * yb) = 0 := by
  obtain ⟨Q, hQ⟩ := mkN_surj P 3 (rho (14 + 17 * yb))
  have e := congrArg rho heq
  rw [map_mul rho u, hQ] at e
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at e
  rw [hu] at e
  have e' : mkN P 3 ((C 2 + P ^ 2 * c) * Q) =
      mkN P 3 ((C 2 + P ^ 2 * c - 1) ^ 3 * (C 2 + P ^ 2 * c - 2) ^ 2) := by
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    exact e
  rw [mkN_eq_iff] at e'
  rw [hQ, mkN_eq_zero]
  have hid : (C 2 + P ^ 2 * c) * Q - (C 2 + P ^ 2 * c - 1) ^ 3 * (C 2 + P ^ 2 * c - 2) ^ 2 =
      (C 2 + P ^ 2 * c) * Q + P ^ 3 *
      (-(P ^ 7 * c ^ 5 + 3 * P ^ 5 * c ^ 4 + 3 * P ^ 3 * c ^ 3 + P * c ^ 2)) := by
    apply Polynomial.funext; intro t
    simp; ring
  rw [hid] at e'
  have e2 := (dvd_add_left (dvd_mul_right _ _)).mp e'
  exact (cop_s P c).symm.dvd_of_dvd_mul_left e2

theorem solve17 (z : EN P 3) (a : ℕ) (Q : ℚ[X]) (h : (a : EN P 3) + 17 * z = mkN P 3 Q) :
    z = mkN P 3 (C (1 / 17) * (Q - C (a : ℚ))) := by
  have h17 : mkN P 3 (C (1 / 17)) * 17 = 1 := by
    rw [← map_ofNat (mkN P 3) 17, ← map_ofNat C 17, ← map_mul, ← C_mul]; norm_num
  rw [map_mul, map_sub, ← h]
  have ha : mkN P 3 (C (a : ℚ)) = (a : EN P 3) := by
    rw [← map_natCast (mkN P 3) a, ← map_natCast C a]
  rw [ha]
  linear_combination (-z) * h17

/-- x from 7 + 17 x -/
theorem x_of (xb : BB k) (Q : ℚ[X]) (h : rho (7 + 17 * xb) = mkN P 3 Q) :
    rho xb = mkN P 3 (C (-7 / 17) + C (1 / 17) * Q) := by
  have h' := solve17 P (rho xb) 7 Q (by rw [← h]; simp only [map_add, map_mul, map_ofNat]; norm_num)
  rw [h']
  congr 1
  apply Polynomial.funext; intro t
  simp; ring

theorem y_of (yb : BB k) (h : rho (14 + 17 * yb) = 0) :
    rho yb = mkN P 3 (C (-14 / 17) + P ^ 2 * 0) := by
  have h' := solve17 P (rho yb) 14 0 (by rw [map_zero, ← h]; simp only [map_add, map_mul, map_ofNat]; norm_num)
  rw [h']
  congr 1
  apply Polynomial.funext; intro t
  simp; ring

end
end QCF
