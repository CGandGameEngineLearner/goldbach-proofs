import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Defs

open Polynomial

namespace QCF
noncomputable section

theorem prim_of_coprime (p : ℤ[X]) (h : IsCoprime (p.coeff 0) p.leadingCoeff) :
    p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  exact h.isUnit_of_dvd' (hr 0) (hr _)

theorem lead_three_of_map (a : ℤ[X]) (ha : 0 < a.natDegree)
    (hu : (a.map (Int.castRingHom (ZMod 3))).natDegree = 0) : (3 : ℤ) ∣ a.leadingCoeff := by
  have h : (a.map (Int.castRingHom (ZMod 3))).coeff a.natDegree = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_map, eq_intCast] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h

theorem irr_crit (p : ℤ[X]) (hd : 0 < p.natDegree)
    (hc : IsCoprime (p.coeff 0) p.leadingCoeff)
    (hm : p.map (Int.castRingHom (ZMod 3)) = 1)
    (h9 : ¬ (9 : ℤ) ∣ p.leadingCoeff) : Irreducible p := by
  have prim := prim_of_coprime p hc
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have hmab : a.map (Int.castRingHom (ZMod 3)) * b.map (Int.castRingHom (ZMod 3)) = 1 := by
    rw [← Polynomial.map_mul, ← hab, hm]
  have ua := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hmab)
  have ub := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ hmab)
  have unit_of_const : ∀ c : ℤ[X], c ∣ p → c.natDegree = 0 → IsUnit c := by
    intro c hc0 h0
    rw [eq_C_of_natDegree_eq_zero h0] at hc0 ⊢
    exact isUnit_C.mpr (prim _ hc0)
  by_cases ha : a.natDegree = 0
  · exact Or.inl (unit_of_const a ⟨b, hab⟩ ha)
  by_cases hb : b.natDegree = 0
  · exact Or.inr (unit_of_const b ⟨a, by rw [hab, mul_comm]⟩ hb)
  exfalso
  apply h9
  obtain ⟨x, hx⟩ := lead_three_of_map a (by omega) ua
  obtain ⟨y, hy⟩ := lead_three_of_map b (by omega) ub
  exact ⟨x * y, by rw [hab, leadingCoeff_mul, hx, hy]; ring⟩

theorem ZZ_natDeg (k : ℕ) : (ZZ k).natDegree = dd k := by
  rw [ZZ_eq]; exact natDegree_C_mul_X_pow _ _ (by positivity)

theorem ZZ_lc (k : ℕ) : (ZZ k).leadingCoeff = 17 ^ dd k := by
  rw [ZZ_eq]; exact leadingCoeff_C_mul_X_pow _ _

theorem TT_pow_natDeg (n : ℕ) : (TT ^ n).natDegree = n := by
  rw [TT_pow]; exact natDegree_C_mul_X_pow _ _ (by positivity)

theorem TT_pow_lc (n : ℕ) : (TT ^ n).leadingCoeff = 17 ^ n := by
  rw [TT_pow]; exact leadingCoeff_C_mul_X_pow _ _

theorem ne_of_natDeg_pos {p : ℤ[X]} (h : 0 < p.natDegree) : p ≠ 0 := by
  rintro rfl; simp at h

theorem JJ_expand (k : ℕ) : JJ k = C (17 ^ dd k) * X ^ dd k + C 1 := by
  rw [JJ, ZZ_eq, C_1]; ring

theorem JL_expand (k : ℕ) : JL k = C (2 * 17 ^ dd k) * X ^ dd k + C 1 := by
  rw [JL, ZZ_eq, C_1, C_mul]; ring

theorem JJ_natDeg (k : ℕ) : (JJ k).natDegree = dd k := by
  rw [JJ_expand, natDegree_add_C]; exact natDegree_C_mul_X_pow _ _ (by positivity)

theorem JJ_lc (k : ℕ) : (JJ k).leadingCoeff = 17 ^ dd k := by
  rw [JJ_expand, leadingCoeff_add_of_degree_lt', leadingCoeff_C_mul_X_pow]
  rw [degree_C (by norm_num), degree_C_mul_X_pow _ (by positivity)]
  exact_mod_cast dd_pos k

theorem JL_natDeg (k : ℕ) : (JL k).natDegree = dd k := by
  rw [JL_expand, natDegree_add_C]; exact natDegree_C_mul_X_pow _ _ (by positivity)

theorem JL_lc (k : ℕ) : (JL k).leadingCoeff = 2 * 17 ^ dd k := by
  rw [JL_expand, leadingCoeff_add_of_degree_lt', leadingCoeff_C_mul_X_pow]
  rw [degree_C (by norm_num), degree_C_mul_X_pow _ (by positivity)]
  exact_mod_cast dd_pos k

theorem JJ_ne (k : ℕ) : JJ k ≠ 0 := ne_of_natDeg_pos (by rw [JJ_natDeg]; exact dd_pos k)

theorem JL_ne (k : ℕ) : JL k ≠ 0 := ne_of_natDeg_pos (by rw [JL_natDeg]; exact dd_pos k)

theorem TT_pow_ne (n : ℕ) : TT ^ n ≠ 0 := by
  rw [TT_pow]; exact mul_ne_zero (by simp) (pow_ne_zero _ X_ne_zero)

/-! G -/

theorem GG_expand (k : ℕ) : GG k = C 3 + C (12 * 17 ^ dd k) * X ^ dd k +
    C (21 * 17 ^ (2 * dd k)) * X ^ (2 * dd k) + C (10 * 17 ^ (3 * dd k)) * X ^ (3 * dd k) := by
  simp only [GG, ZZ_eq, map_mul, map_pow]
  ring

theorem GG_coeff (k n : ℕ) : (GG k).coeff n =
    (if n = 0 then 3 else 0) + (if n = dd k then 12 * 17 ^ dd k else 0) +
    (if n = 2 * dd k then 21 * 17 ^ (2 * dd k) else 0) +
    (if n = 3 * dd k then 10 * 17 ^ (3 * dd k) else 0) := by
  rw [GG_expand]
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]

theorem GG_natDeg (k : ℕ) : (GG k).natDegree = 3 * dd k := by
  have hd := dd_pos k
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hn' : 3 * dd k < n := by exact_mod_cast hn
    rw [GG_coeff]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  · rw [GG_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    positivity

theorem GG_lc (k : ℕ) : (GG k).leadingCoeff = 10 * 17 ^ (3 * dd k) := by
  have hd := dd_pos k
  rw [leadingCoeff, GG_natDeg, GG_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]
  ring

theorem prime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem GG_eis (k : ℕ) : (GG k).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have hd := dd_pos k
  refine ⟨?_, ?_, ?_⟩
  · rw [GG_lc, Ideal.mem_span_singleton]
    intro h
    rcases prime3.dvd_or_dvd h with h | h
    · norm_num at h
    · have := prime3.dvd_of_dvd_pow h
      norm_num at this
  · intro n hn
    rw [GG_natDeg] at hn
    rw [GG_coeff, Ideal.mem_span_singleton]
    have h3 : n ≠ 3 * dd k := by omega
    simp only [h3, if_false, add_zero]
    refine dvd_add (dvd_add ?_ ?_) ?_ <;> split_ifs <;>
      first | exact dvd_zero _ | exact Dvd.dvd.mul_right (by norm_num) _ | norm_num
  · rw [GG_coeff, if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num

theorem GG_coprime (k : ℕ) : IsCoprime ((GG k).coeff 0) (GG k).leadingCoeff := by
  have hd := dd_pos k
  rw [GG_coeff, GG_lc, if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [add_zero]
  apply IsCoprime.mul_right
  · rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  · apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]; norm_num

theorem GG_prim (k : ℕ) : (GG k).IsPrimitive := prim_of_coprime _ (GG_coprime k)

theorem GG_irred (k : ℕ) : Irreducible (GG k) :=
  (GG_eis k).irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr prime3)
    (GG_prim k) (by rw [GG_natDeg]; have := dd_pos k; omega)

/-! F_i -/

def RR (k i : ℕ) : ℤ[X] := C 3 * TT ^ (3 ^ i) * JL k * JJ k ^ 3

theorem FF_main (k i : ℕ) : FF k i = 1 + RR k i := by rw [FF, RR]

theorem RR_ne (k i : ℕ) : RR k i ≠ 0 := by
  unfold RR
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (TT_pow_ne _)) (JL_ne k))
    (pow_ne_zero _ (JJ_ne k))

theorem RR_natDeg (k i : ℕ) : (RR k i).natDegree = 3 ^ i + dd k + 3 * dd k := by
  unfold RR
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero (by simp) (TT_pow_ne _)) (JL_ne k))
    (pow_ne_zero _ (JJ_ne k)), natDegree_mul (mul_ne_zero (by simp) (TT_pow_ne _)) (JL_ne k),
    natDegree_C_mul (by norm_num), TT_pow_natDeg, JL_natDeg, natDegree_pow, JJ_natDeg]

theorem RR_lc (k i : ℕ) : (RR k i).leadingCoeff =
    3 * 17 ^ (3 ^ i) * (2 * 17 ^ dd k) * (17 ^ dd k) ^ 3 := by
  unfold RR
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, TT_pow_lc, JL_lc,
    leadingCoeff_pow, JJ_lc]

theorem FF_natDeg (k i : ℕ) : (FF k i).natDegree = 3 ^ i + dd k + 3 * dd k := by
  rw [FF_main, natDegree_add_eq_right_of_natDegree_lt] <;> rw [RR_natDeg]
  rw [natDegree_one]; have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega

theorem FF_lc (k i : ℕ) : (FF k i).leadingCoeff =
    3 * 17 ^ (3 ^ i) * (2 * 17 ^ dd k) * (17 ^ dd k) ^ 3 := by
  rw [FF_main, leadingCoeff_add_of_degree_lt, RR_lc]
  rw [degree_one, degree_eq_natDegree (RR_ne k i), RR_natDeg]
  exact_mod_cast (show (0:ℕ) < 3 ^ i + dd k + 3 * dd k by have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega)

theorem FF_coeff0 (k i : ℕ) : (FF k i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  have hd : 3 ^ i ≠ 0 := by positivity
  simp [FF, TT, hd]

theorem FF_map3 (k i : ℕ) : (FF k i).map (Int.castRingHom (ZMod 3)) = 1 := by
  rw [FF_main, RR, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    map_C]
  have h3 : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
  rw [h3, map_zero, zero_mul, zero_mul, zero_mul, add_zero, Polynomial.map_one]

theorem FF_coprime (k i : ℕ) : IsCoprime ((FF k i).coeff 0) (FF k i).leadingCoeff := by
  rw [FF_coeff0]; exact isCoprime_one_left

theorem not9 (a b : ℕ) : ¬ (9 : ℤ) ∣ 3 * 17 ^ a * (2 * 17 ^ b) * (17 ^ b) ^ 3 := by
  intro h
  have e : (3 : ℤ) * 17 ^ a * (2 * 17 ^ b) * (17 ^ b) ^ 3 = 3 * (2 * 17 ^ (a + 4 * b)) := by ring
  rw [e, show (9 : ℤ) = 3 * 3 by norm_num] at h
  have h2 := (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h
  rcases prime3.dvd_or_dvd h2 with h3 | h3
  · norm_num at h3
  · have := prime3.dvd_of_dvd_pow h3; norm_num at this

theorem FF_irred (k i : ℕ) : Irreducible (FF k i) := by
  apply irr_crit _ (by rw [FF_natDeg]; have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega) (FF_coprime k i) (FF_map3 k i)
  rw [FF_lc]; exact not9 _ _

theorem FF_prim (k i : ℕ) : (FF k i).IsPrimitive :=
  prim_of_coprime _ (FF_coprime k i)

theorem FA_prim (k : ℕ) : (FA k).IsPrimitive := by
  unfold FA
  refine (GG_prim k).mul ?_
  rw [Finset.prod_eq_multiset_prod]
  apply Multiset.prod_induction _ _ (fun a b ha hb => ha.mul hb) isPrimitive_one
  intro p hp
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hp
  exact FF_prim k i

theorem FA_ne (k : ℕ) : FA k ≠ 0 := (FA_prim k).ne_zero

theorem GG_prime (k : ℕ) : Prime (GG k) := (GG_irred k).prime

theorem FF_prime (k i : ℕ) : Prime (FF k i) := (FF_irred k i).prime

theorem two_prime : Prime (C 2 : ℤ[X]) := prime_C_iff.mpr Int.prime_two

end
end QCF
