import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Defs
import Conjectures.CenterManuscripts.CuspDegreeBoundary.IrrCrit

open Polynomial

namespace CDB
noncomputable section

theorem TT_pow_natDeg_le (n : ℕ) : (TT ^ n).natDegree ≤ n := by
  rw [TT_pow]; exact natDegree_C_mul_X_pow_le _ _

theorem TT_pow_natDeg (n : ℕ) : (TT ^ n).natDegree = n := by
  rw [TT_pow]; exact natDegree_C_mul_X_pow _ _ (by positivity)

theorem TT_pow_lc (n : ℕ) : (TT ^ n).leadingCoeff = 219 ^ n := by
  rw [TT_pow]; exact leadingCoeff_C_mul_X_pow _ _

theorem JJ_natDeg (m : ℕ) : (JJ m).natDegree = dd m := by
  unfold JJ
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [TT_pow_natDeg]
  rw [natDegree_C]; exact dd_pos m

theorem JJ_lc (m : ℕ) : (JJ m).leadingCoeff = 219 ^ dd m := by
  unfold JJ
  rw [leadingCoeff_add_of_degree_lt, TT_pow_lc]
  rw [degree_C (by norm_num), TT_pow, degree_C_mul_X_pow _ (by positivity)]
  exact_mod_cast dd_pos m

theorem JJ_ne (m : ℕ) : JJ m ≠ 0 := by
  intro h; have := JJ_lc m; rw [h, leadingCoeff_zero] at this
  exact (pow_ne_zero _ (by norm_num : (219 : ℤ) ≠ 0)) this.symm

theorem gg_natDeg (m : ℕ) : (gg m).natDegree = dd m := by
  unfold gg
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [TT_pow_natDeg]
  rw [natDegree_C]; exact dd_pos m

theorem gg_lc (m : ℕ) : (gg m).leadingCoeff = 219 ^ dd m := by
  unfold gg
  rw [leadingCoeff_add_of_degree_lt, TT_pow_lc]
  rw [degree_C (by norm_num), TT_pow, degree_C_mul_X_pow _ (by positivity)]
  exact_mod_cast dd_pos m

theorem three_pow_le (m k : ℕ) (hk : k ≤ m) : 3 ^ k ≤ 2 * dd m := by
  unfold dd
  have h1 : 3 ^ k ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 3 ^ m ≤ 3 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- leading part of QQ -/
theorem QQ_split (m k : ℕ) : QQ m k = JJ m ^ 3 * TT ^ (2 * k + 2) +
    (C (eps k) * TT ^ (3 ^ k) * JJ m + JJ m ^ 3 * C (rr k)) := by
  unfold QQ; ring

theorem rest_natDeg (m k : ℕ) (hk : k ≤ m) :
    (C (eps k) * TT ^ (3 ^ k) * JJ m + JJ m ^ 3 * C (rr k)).natDegree ≤ 3 * dd m := by
  apply natDegree_add_le_of_degree_le
  · have h := three_pow_le m k hk
    refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C _).le
      (TT_pow_natDeg_le _)) (JJ_natDeg m).le).trans ?_
    omega
  · refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le 3 (JJ_natDeg m).le)
      (natDegree_C _).le).trans ?_
    omega

theorem main_natDeg (m k : ℕ) : (JJ m ^ 3 * TT ^ (2 * k + 2)).natDegree = 3 * dd m + (2 * k + 2) := by
  rw [natDegree_mul (pow_ne_zero _ (JJ_ne m)), natDegree_pow, JJ_natDeg, TT_pow_natDeg]
  rw [TT_pow]; exact mul_ne_zero (by simp) (pow_ne_zero _ X_ne_zero)

theorem main_lc (m k : ℕ) : (JJ m ^ 3 * TT ^ (2 * k + 2)).leadingCoeff =
    (219 ^ dd m) ^ 3 * 219 ^ (2 * k + 2) := by
  rw [leadingCoeff_mul, leadingCoeff_pow, JJ_lc, TT_pow_lc]

theorem QQ_natDeg (m k : ℕ) (hk : k ≤ m) : (QQ m k).natDegree = 3 * dd m + (2 * k + 2) := by
  rw [QQ_split, natDegree_add_eq_left_of_natDegree_lt] <;> rw [main_natDeg]
  have := rest_natDeg m k hk; omega

theorem QQ_lc (m k : ℕ) (hk : k ≤ m) : (QQ m k).leadingCoeff = 219 ^ (3 * dd m + (2 * k + 2)) := by
  rw [QQ_split, leadingCoeff_add_of_degree_lt', main_lc]
  · ring
  · have h1 := rest_natDeg m k hk
    have h2 := main_natDeg m k
    have hne : JJ m ^ 3 * TT ^ (2 * k + 2) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at h2; omega
    rw [degree_eq_natDegree hne]
    refine (degree_le_natDegree).trans_lt ?_
    exact_mod_cast (by omega : _ < _)

theorem ff_natDeg (m k : ℕ) (hk : k ≤ m) : (ff m k).natDegree = 3 * dd m + (2 * k + 2) := by
  rw [ff_eq, natDegree_add_eq_right_of_natDegree_lt]
  · rw [natDegree_C_mul (by norm_num), QQ_natDeg m k hk]
  · rw [natDegree_C, natDegree_C_mul (by norm_num), QQ_natDeg m k hk]; omega

theorem ff_lc (m k : ℕ) (hk : k ≤ m) :
    (ff m k).leadingCoeff = 2 * 219 ^ (3 * dd m + (2 * k + 2)) := by
  have h2 : (C 2 * QQ m k).natDegree = 3 * dd m + (2 * k + 2) := by
    rw [natDegree_C_mul (by norm_num), QQ_natDeg m k hk]
  have hne : C 2 * QQ m k ≠ 0 := by intro h; rw [h, natDegree_zero] at h2; omega
  rw [ff_eq, leadingCoeff_add_of_degree_lt, leadingCoeff_mul, leadingCoeff_C, QQ_lc m k hk]
  rw [degree_C (by unfold eps; split_ifs <;> norm_num), degree_eq_natDegree hne, h2]
  exact_mod_cast (show (0:ℕ) < 3 * dd m + (2 * k + 2) by omega)

theorem ff_coeff0 (m k : ℕ) : (ff m k).coeff 0 = eps k + 2 * 149 ^ 3 * rr k := by
  rw [coeff_zero_eq_eval_zero]
  have hd := dd_pos m
  simp [ff, JJ, TT, hd.ne']

theorem ff_map2 (m k : ℕ) : (ff m k).map (Int.castRingHom (ZMod 2)) = 1 := by
  obtain ⟨t, ht⟩ := eps_odd k
  rw [ff_eq, ht, Polynomial.map_add, Polynomial.map_mul, map_C, map_C]
  have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  have h1 : (Int.castRingHom (ZMod 2)) (2 * t + 1) = 1 := by
    rw [map_add, map_mul, h2, zero_mul, zero_add, map_one]
  rw [h1, h2, map_zero, zero_mul, add_zero, map_one]

theorem coprime_219 (c : ℤ) (n : ℕ) (h2 : IsCoprime c 2) (h3 : IsCoprime c 219) :
    IsCoprime c (2 * 219 ^ n) :=
  h2.mul_right (h3.pow_right)

theorem ff_coprime (m k : ℕ) (hk : k ≤ m) :
    IsCoprime ((ff m k).coeff 0) (ff m k).leadingCoeff := by
  rw [ff_coeff0, ff_lc m k hk]
  apply coprime_219 <;> rw [Int.isCoprime_iff_gcd_eq_one] <;>
    · unfold eps rr; split_ifs <;> norm_num

theorem not4 (n : ℕ) : ¬ (4 : ℤ) ∣ 2 * 219 ^ n := by
  have ho : Odd ((219 : ℤ) ^ n) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := ho
  rw [ht]; omega

theorem ff_irred (m k : ℕ) (hk : k ≤ m) : Irreducible (ff m k) := by
  apply irr_crit _ (by rw [ff_natDeg m k hk]; omega) (ff_coprime m k hk) (ff_map2 m k)
  rw [ff_lc m k hk]; exact not4 _

theorem ff_prim (m k : ℕ) (hk : k ≤ m) : (ff m k).IsPrimitive :=
  prim_of_coprime _ (ff_coprime m k hk)

theorem gg_coeff (m n : ℕ) : (gg m).coeff n =
    (if n = 0 then 151 else 0) + (if n = dd m then 219 ^ dd m else 0) := by
  simp only [gg, TT_pow, coeff_add, coeff_C, coeff_C_mul_X_pow]

theorem prime151 : Prime (151 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem gg_eis (m : ℕ) : (gg m).IsEisensteinAt (Ideal.span {(151 : ℤ)}) := by
  have hd := dd_pos m
  refine ⟨?_, ?_, ?_⟩
  · rw [gg_lc, Ideal.mem_span_singleton]
    intro h
    have := prime151.dvd_of_dvd_pow h
    norm_num at this
  · intro n hn
    rw [gg_natDeg] at hn
    rw [gg_coeff, Ideal.mem_span_singleton]
    rw [if_neg (by omega : n ≠ dd m), add_zero]
    split_ifs <;> simp
  · rw [gg_coeff, if_pos rfl, if_neg (by omega), add_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_num

theorem gg_coprime (m : ℕ) : IsCoprime ((gg m).coeff 0) (gg m).leadingCoeff := by
  have hd := dd_pos m
  rw [gg_coeff, gg_lc, if_pos rfl, if_neg (by omega), add_zero]
  apply IsCoprime.pow_right
  rw [Int.isCoprime_iff_gcd_eq_one]; norm_num

theorem gg_prim (m : ℕ) : (gg m).IsPrimitive := prim_of_coprime _ (gg_coprime m)

theorem gg_irred (m : ℕ) : Irreducible (gg m) :=
  (gg_eis m).irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr prime151)
    (gg_prim m) (by rw [gg_natDeg]; exact dd_pos m)

theorem FF_prim (m : ℕ) : (FF m).IsPrimitive := by
  unfold FF
  refine (gg_prim m).mul ?_
  rw [Finset.prod_eq_multiset_prod]
  apply Multiset.prod_induction _ _ (fun a b ha hb => ha.mul hb) isPrimitive_one
  intro p hp
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hp
  exact ff_prim m i (by omega)

end
end CDB
