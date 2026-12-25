import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Jets

/-! The jet analysis of the two cusp relations modulo J^3. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {m : ℕ}

theorem pi3_surj (R : Q3 K m) : ∃ r : K[X], pi3 K m r = R := Ideal.Quotient.mk_surjective R

theorem jet_core (γX γY c' D : K) (wX wY Pp : K[X]) (R : Q3 K m)
    (hP : Pp.natDegree < dd m) (hP2 : (Pp ^ 2).natDegree < dd m) (hwX : wX.natDegree < dd m)
    (hc : c' ≠ 0) (hD : D ≠ 0)
    (h1 : (cst K m γX + jj K m ^ 2 * pi3 K m wX) *
      (cst K m c' * (1 + jj K m * pi3 K m Pp + jj K m ^ 2 * R) - cst K m D) =
      cst K m γY + jj K m ^ 2 * pi3 K m wY)
    (h2 : (cst K m γX + jj K m ^ 2 * pi3 K m wX) *
      (cst K m c' * (1 + jj K m * pi3 K m Pp + jj K m ^ 2 * R)) =
      (cst K m c' * (1 + jj K m * pi3 K m Pp + jj K m ^ 2 * R) - cst K m D) ^ 2) :
    Pp = 0 ∨ (c' = D ∧ γX = 0 ∧ wX = C D * Pp ^ 2) := by
  obtain ⟨r, rfl⟩ := pi3_surj R
  have hj := jj_cube (K := K) (m := m)
  simp only [cst, jj] at h1 h2 hj
  -- first relation
  have e1 : pi3 K m (C (γX * (c' - D) - γY) + JK K m * (C (γX * c') * Pp) +
      JK K m ^ 2 * (C (γX * c') * r + C (c' - D) * wX - wY)) = 0 := by
    simp only [map_add, map_mul, map_sub, map_pow, C_mul, C_sub]
    linear_combination h1 - (pi3 K m wX * pi3 K m (C c') * pi3 K m Pp +
      pi3 K m (JK K m) * pi3 K m wX * pi3 K m (C c') * pi3 K m r) * hj
  obtain ⟨-, hb⟩ := jet_unique _ _ _ (lt_of_le_of_lt (natDegree_C_mul_le _ _) hP) e1
  rcases mul_eq_zero.mp hb with hb | hb
  · right
    rw [C_eq_zero] at hb
    have hγ : γX = 0 := (mul_eq_zero.mp hb).resolve_right hc
    subst hγ
    have e2 : pi3 K m (C ((c' - D) ^ 2) + JK K m * (C (2 * (c' - D) * c') * Pp) +
        JK K m ^ 2 * (C (c' ^ 2) * Pp ^ 2 + C (2 * (c' - D) * c') * r - C c' * wX)) = 0 := by
      simp only [map_add, map_mul, map_sub, map_pow, C_mul, C_sub, C_pow, map_ofNat, C_0,
        map_zero, zero_add] at h2 ⊢
      linear_combination -h2 - (2 * pi3 K m (C c') ^ 2 * pi3 K m Pp * pi3 K m r +
        pi3 K m (JK K m) * pi3 K m (C c') ^ 2 * pi3 K m r ^ 2 -
        pi3 K m wX * pi3 K m (C c') * pi3 K m Pp -
        pi3 K m (JK K m) * pi3 K m wX * pi3 K m (C c') * pi3 K m r) * hj
    obtain ⟨ha, -⟩ := jet_unique _ _ _ (lt_of_le_of_lt (natDegree_C_mul_le _ _) hP) e2
    have hcD : c' = D := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha
      exact sub_eq_zero.mp this
    subst hcD
    refine ⟨rfl, rfl, ?_⟩
    simp only [sub_self, mul_zero, zero_mul, C_0, zero_add, ne_eq] at e2
    have hdeg : (C (c' ^ 2) * Pp ^ 2 - C c' * wX).natDegree < dd m :=
      lt_of_le_of_lt (natDegree_sub_le _ _)
        (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) hP2)
          (lt_of_le_of_lt (natDegree_C_mul_le _ _) hwX))
    have hw := jet_unique2 _ hdeg (by
      rw [jj, ← map_pow, ← map_mul]
      simpa using e2)
    have : C c' * wX = C c' * (C c' * Pp ^ 2) := by
      rw [← mul_assoc, ← C_mul, ← pow_two]; exact (sub_eq_zero.mp hw).symm
    exact mul_left_cancel₀ (C_ne_zero.mpr hc) this
  · left; exact hb

/-- a jet with polynomial data determines the data -/
theorem jet_eq (z : Q3 K m) (c c' : K) (Pp Pp' : K[X]) (hP : Pp.natDegree < dd m)
    (hP' : Pp'.natDegree < dd m) (h : IsJet z c (pi3 K m Pp)) (h' : IsJet z c' (pi3 K m Pp')) :
    c = c' ∧ C c * Pp = C c' * Pp' := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  obtain ⟨r, rfl⟩ := pi3_surj R
  obtain ⟨r', rfl⟩ := pi3_surj R'
  have e : pi3 K m (C (c - c') + JK K m * (C c * Pp - C c' * Pp') +
      JK K m ^ 2 * (C c * r - C c' * r')) = 0 := by
    have := hR.symm.trans hR'
    simp only [cst, jj] at this
    simp only [map_add, map_mul, map_sub, map_pow, C_sub]
    linear_combination this
  have hdeg : (C c * Pp - C c' * Pp').natDegree < dd m :=
    lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) hP) (lt_of_le_of_lt (natDegree_C_mul_le _ _) hP'))
  obtain ⟨h1, h2⟩ := jet_unique _ _ _ hdeg e
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

end
end COF
