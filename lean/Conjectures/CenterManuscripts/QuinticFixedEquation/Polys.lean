import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Defs

open Polynomial

namespace QFE
noncomputable section

theorem prim_of_coprime (p : ℤ[X]) (h : IsCoprime (p.coeff 0) p.leadingCoeff) :
    p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  exact h.isUnit_of_dvd' (hr 0) (hr _)

theorem lead_even_of_map (a : ℤ[X]) (ha : 0 < a.natDegree)
    (hu : (a.map (Int.castRingHom (ZMod 2))).natDegree = 0) : (2 : ℤ) ∣ a.leadingCoeff := by
  have h : (a.map (Int.castRingHom (ZMod 2))).coeff a.natDegree = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_map, eq_intCast] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

theorem irr_crit (p : ℤ[X]) (hd : 0 < p.natDegree)
    (hc : IsCoprime (p.coeff 0) p.leadingCoeff)
    (hm : p.map (Int.castRingHom (ZMod 2)) = 1)
    (h4 : ¬ (4 : ℤ) ∣ p.leadingCoeff) : Irreducible p := by
  have prim := prim_of_coprime p hc
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have hmab : a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) = 1 := by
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
  apply h4
  obtain ⟨x, hx⟩ := lead_even_of_map a (by omega) ua
  obtain ⟨y, hy⟩ := lead_even_of_map b (by omega) ub
  exact ⟨x * y, by rw [hab, leadingCoeff_mul, hx, hy]; ring⟩

theorem TT_pow_natDeg_le (n : ℕ) : (TT ^ n).natDegree ≤ n := by
  rw [TT_pow]; exact natDegree_C_mul_X_pow_le _ _

theorem TT_pow_natDeg (n : ℕ) : (TT ^ n).natDegree = n := by
  rw [TT_pow]; exact natDegree_C_mul_X_pow _ _ (by positivity)

theorem TT_pow_lc (n : ℕ) : (TT ^ n).leadingCoeff = 17 ^ n := by
  rw [TT_pow]; exact leadingCoeff_C_mul_X_pow _ _

theorem TT_pow_ne (n : ℕ) : TT ^ n ≠ 0 := by
  rw [TT_pow]; exact mul_ne_zero (by simp) (pow_ne_zero _ X_ne_zero)

theorem JJ_natDeg (k : ℕ) : (JJ k).natDegree = dd k := by
  unfold JJ
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [TT_pow_natDeg]
  rw [natDegree_C]; exact dd_pos k

theorem JJ_lc (k : ℕ) : (JJ k).leadingCoeff = 17 ^ dd k := by
  unfold JJ
  rw [leadingCoeff_add_of_degree_lt, TT_pow_lc]
  rw [degree_C (by norm_num), TT_pow, degree_C_mul_X_pow _ (by positivity)]
  exact_mod_cast dd_pos k

theorem JJ_ne (k : ℕ) : JJ k ≠ 0 := by
  intro h; have := JJ_lc k; rw [h, leadingCoeff_zero] at this
  exact (pow_ne_zero _ (by norm_num : (17 : ℤ) ≠ 0)) this.symm

theorem GG_natDeg (k : ℕ) : (GG k).natDegree = dd k := by
  unfold GG
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [TT_pow_natDeg]
  rw [natDegree_C]; exact dd_pos k

theorem GG_lc (k : ℕ) : (GG k).leadingCoeff = 17 ^ dd k := by
  unfold GG
  rw [leadingCoeff_add_of_degree_lt, TT_pow_lc]
  rw [degree_C (by norm_num), TT_pow, degree_C_mul_X_pow _ (by positivity)]
  exact_mod_cast dd_pos k

theorem FF_main (k i : ℕ) : FF k i = 1 + C 2 * TT ^ (3 ^ i) * JJ k := rfl

theorem FF_rest_natDeg (k i : ℕ) : (C 2 * TT ^ (3 ^ i) * JJ k).natDegree = 3 ^ i + dd k := by
  rw [natDegree_mul (mul_ne_zero (by simp) (TT_pow_ne _)) (JJ_ne k), natDegree_C_mul (by norm_num),
    TT_pow_natDeg, JJ_natDeg]

theorem FF_natDeg (k i : ℕ) : (FF k i).natDegree = 3 ^ i + dd k := by
  rw [FF_main, natDegree_add_eq_right_of_natDegree_lt] <;> rw [FF_rest_natDeg]
  rw [natDegree_one]; have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega

theorem FF_lc (k i : ℕ) : (FF k i).leadingCoeff = 2 * 17 ^ (3 ^ i) * 17 ^ dd k := by
  have h2 := FF_rest_natDeg k i
  have hne : C 2 * TT ^ (3 ^ i) * JJ k ≠ 0 := by
    intro h; rw [h, natDegree_zero] at h2; have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega
  rw [FF_main, leadingCoeff_add_of_degree_lt, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
    TT_pow_lc, JJ_lc]
  rw [degree_one, degree_eq_natDegree hne, h2]
  exact_mod_cast (show (0:ℕ) < 3 ^ i + dd k by have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega)

theorem FF_coeff0 (k i : ℕ) : (FF k i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  have hd : 3 ^ i ≠ 0 := by positivity
  simp [FF, JJ, TT]

theorem FF_map2 (k i : ℕ) : (FF k i).map (Int.castRingHom (ZMod 2)) = 1 := by
  rw [FF_main, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C]
  have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  rw [h2, map_zero, zero_mul, zero_mul, add_zero, Polynomial.map_one]

theorem FF_coprime (k i : ℕ) : IsCoprime ((FF k i).coeff 0) (FF k i).leadingCoeff := by
  rw [FF_coeff0]; exact isCoprime_one_left

theorem not4 (a b : ℕ) : ¬ (4 : ℤ) ∣ 2 * 17 ^ a * 17 ^ b := by
  have ho : Odd ((17 : ℤ) ^ a * 17 ^ b) := (Odd.pow (by decide)).mul (Odd.pow (by decide))
  obtain ⟨t, ht⟩ := ho
  rw [mul_assoc, ht]; omega

theorem FF_irred (k i : ℕ) : Irreducible (FF k i) := by
  apply irr_crit _ (by rw [FF_natDeg]; have := dd_pos k; have : 0 < 3 ^ i := (by positivity); omega) (FF_coprime k i) (FF_map2 k i)
  rw [FF_lc]; exact not4 _ _

theorem FF_prim (k i : ℕ) : (FF k i).IsPrimitive :=
  prim_of_coprime _ (FF_coprime k i)

theorem GG_coeff (k n : ℕ) : (GG k).coeff n =
    (if n = 0 then 12 else 0) + (if n = dd k then 17 ^ dd k else 0) := by
  simp only [GG, TT_pow, coeff_add, coeff_C, coeff_C_mul_X_pow]

theorem prime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem GG_eis (k : ℕ) : (GG k).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have hd := dd_pos k
  refine ⟨?_, ?_, ?_⟩
  · rw [GG_lc, Ideal.mem_span_singleton]
    intro h
    have := prime3.dvd_of_dvd_pow h
    norm_num at this
  · intro n hn
    rw [GG_natDeg] at hn
    rw [GG_coeff, Ideal.mem_span_singleton]
    rw [if_neg (by omega : n ≠ dd k), add_zero]
    split_ifs <;> norm_num
  · rw [GG_coeff, if_pos rfl, if_neg (by omega), add_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_num

theorem GG_coprime (k : ℕ) : IsCoprime ((GG k).coeff 0) (GG k).leadingCoeff := by
  have hd := dd_pos k
  rw [GG_coeff, GG_lc, if_pos rfl, if_neg (by omega), add_zero]
  apply IsCoprime.pow_right
  rw [Int.isCoprime_iff_gcd_eq_one]; norm_num

theorem GG_prim (k : ℕ) : (GG k).IsPrimitive := prim_of_coprime _ (GG_coprime k)

theorem GG_irred (k : ℕ) : Irreducible (GG k) :=
  (GG_eis k).irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr prime3)
    (GG_prim k) (by rw [GG_natDeg]; exact dd_pos k)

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

theorem not_assoc_of_natDeg {p q : ℤ[X]} (h : p.natDegree ≠ q.natDegree) : ¬ Associated p q :=
  fun ha => h (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha))

theorem FF_natDeg_inj (k : ℕ) {i j : ℕ} (h : i ≠ j) : (FF k i).natDegree ≠ (FF k j).natDegree := by
  rw [FF_natDeg, FF_natDeg]
  intro e
  exact h (Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simp only at *; omega))

end
end QFE
