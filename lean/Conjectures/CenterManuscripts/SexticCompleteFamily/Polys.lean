import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.Defs

/-! Irreducibility and primitivity of GG P k and FF P k i in Z[X]. -/

open Polynomial

namespace SCF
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

theorem TT_pow_natDeg (P : Cfg) (n : ℕ) : (TT P ^ n).natDegree = n := by
  rw [TT_pow]; exact natDegree_C_mul_X_pow _ _ (pow_ne_zero _ P.d_ne_zero)

theorem TT_pow_lc (P : Cfg) (n : ℕ) : (TT P ^ n).leadingCoeff = P.d ^ n := by
  rw [TT_pow]; exact leadingCoeff_C_mul_X_pow _ _

theorem TT_pow_ne (P : Cfg) (n : ℕ) : TT P ^ n ≠ 0 := by
  rw [TT_pow]; exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ P.d_ne_zero)) (pow_ne_zero _ X_ne_zero)

theorem GG_natDeg (P : Cfg) (k : ℕ) : (GG P k).natDegree = dd k := by
  unfold GG
  rw [natDegree_add_eq_right_of_natDegree_lt, TT_pow_natDeg]
  rw [natDegree_C, TT_pow_natDeg]; exact dd_pos k

theorem GG_lc (P : Cfg) (k : ℕ) : (GG P k).leadingCoeff = P.d ^ dd k := by
  unfold GG
  rw [leadingCoeff_add_of_degree_lt, TT_pow_lc]
  refine lt_of_le_of_lt degree_C_le ?_
  rw [TT_pow, degree_C_mul_X_pow _ (pow_ne_zero _ P.d_ne_zero)]
  exact_mod_cast dd_pos k

theorem GG_coeff (P : Cfg) (k n : ℕ) :
    (GG P k).coeff n = (if n = 0 then P.c0 else 0) + (if n = dd k then P.d ^ dd k else 0) := by
  simp only [GG, TT_pow, coeff_add, coeff_C, coeff_C_mul_X_pow]

theorem GG_coeff0 (P : Cfg) (k : ℕ) : (GG P k).coeff 0 = P.c0 := by
  have hd := dd_pos k
  rw [GG_coeff, ite_eq_left_iff.mpr (fun h => absurd rfl h),
    ite_eq_right_iff.mpr (fun h => by omega), add_zero]

theorem GG_eval0 (P : Cfg) (k : ℕ) : (GG P k).eval 0 = P.c0 := by
  rw [← coeff_zero_eq_eval_zero, GG_coeff0]

theorem J1_natDeg (P : Cfg) (k : ℕ) : (J1 P k).natDegree = dd k := by
  unfold J1
  rw [natDegree_sub_eq_left_of_natDegree_lt, GG_natDeg]
  rw [natDegree_C, GG_natDeg]; exact dd_pos k

theorem J1_lc (P : Cfg) (k : ℕ) : (J1 P k).leadingCoeff = P.d ^ dd k := by
  unfold J1
  rw [leadingCoeff_sub_of_degree_lt, GG_lc]
  refine lt_of_le_of_lt degree_C_le ?_
  rw [degree_eq_natDegree (by intro h; have := GG_lc P k; rw [h, leadingCoeff_zero] at this; exact pow_ne_zero _ P.d_ne_zero this.symm),
    GG_natDeg]
  exact_mod_cast dd_pos k

theorem J1_ne (P : Cfg) (k : ℕ) : J1 P k ≠ 0 := by
  intro h; have := J1_lc P k; rw [h, leadingCoeff_zero] at this
  exact pow_ne_zero _ P.d_ne_zero this.symm

theorem J2_natDeg (P : Cfg) (k : ℕ) : (J2 P k).natDegree = dd k := by
  unfold J2
  rw [natDegree_sub_eq_left_of_natDegree_lt, GG_natDeg]
  rw [natDegree_one, GG_natDeg]; exact dd_pos k

theorem J2_lc (P : Cfg) (k : ℕ) : (J2 P k).leadingCoeff = P.d ^ dd k := by
  unfold J2
  rw [leadingCoeff_sub_of_degree_lt, GG_lc]
  refine lt_of_le_of_lt degree_one_le ?_
  rw [degree_eq_natDegree (by intro h; have := GG_lc P k; rw [h, leadingCoeff_zero] at this; exact pow_ne_zero _ P.d_ne_zero this.symm),
    GG_natDeg]
  exact_mod_cast dd_pos k

theorem J2_ne (P : Cfg) (k : ℕ) : J2 P k ≠ 0 := by
  intro h; have := J2_lc P k; rw [h, leadingCoeff_zero] at this
  exact pow_ne_zero _ P.d_ne_zero this.symm

theorem prime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem GG_eis (P : Cfg) (k : ℕ) : (GG P k).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have hd := dd_pos k
  refine ⟨?_, ?_, ?_⟩
  · rw [GG_lc, Ideal.mem_span_singleton]
    intro h
    have h3d : (3 : ℤ) ∣ P.d := prime3.dvd_of_dvd_pow h
    exact (prime3.coprime_iff_not_dvd.mp (d_coprime_3 P.hN P.h5)) h3d
  · intro n hn
    rw [GG_natDeg] at hn
    rw [GG_coeff, Ideal.mem_span_singleton]
    have hnd : (if n = dd k then P.d ^ dd k else 0) = 0 := ite_eq_right_iff.mpr (fun h => by omega)
    rw [hnd, add_zero]
    split_ifs
    · exact P.c0_dvd3
    · exact dvd_zero 3
  · rw [GG_coeff0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, show (3 : ℤ) ^ 2 = 9 by norm_num]
    exact P.c0_ndvd9

theorem GG_coprime (P : Cfg) (k : ℕ) : IsCoprime ((GG P k).coeff 0) (GG P k).leadingCoeff := by
  rw [GG_coeff0, GG_lc]
  exact P.cop_c0_d.pow_right

theorem GG_prim (P : Cfg) (k : ℕ) : (GG P k).IsPrimitive := prim_of_coprime _ (GG_coprime P k)

theorem GG_irred (P : Cfg) (k : ℕ) : Irreducible (GG P k) :=
  (GG_eis P k).irreducible ((Ideal.span_singleton_prime (by norm_num)).mpr prime3)
    (GG_prim P k) (by rw [GG_natDeg]; exact dd_pos k)

theorem FF_rest_ne (P : Cfg) (k i : ℕ) :
    C 2 * TT P ^ (3 ^ i) * J1 P k * J2 P k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (TT_pow_ne P _)) (J1_ne P k)) (J2_ne P k)

theorem FF_rest_natDeg (P : Cfg) (k i : ℕ) :
    (C 2 * TT P ^ (3 ^ i) * J1 P k * J2 P k).natDegree = 3 ^ i + dd k + dd k := by
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero (by simp) (TT_pow_ne P _)) (J1_ne P k)) (J2_ne P k),
    natDegree_mul (mul_ne_zero (by simp) (TT_pow_ne P _)) (J1_ne P k),
    natDegree_C_mul (by norm_num), TT_pow_natDeg, J1_natDeg, J2_natDeg]

theorem FF_natDeg (P : Cfg) (k i : ℕ) : (FF P k i).natDegree = 3 ^ i + dd k + dd k := by
  unfold FF
  rw [natDegree_add_eq_right_of_natDegree_lt, FF_rest_natDeg]
  rw [natDegree_one, FF_rest_natDeg]
  have := dd_pos k; positivity

theorem FF_lc (P : Cfg) (k i : ℕ) :
    (FF P k i).leadingCoeff = 2 * P.d ^ (3 ^ i) * P.d ^ dd k * P.d ^ dd k := by
  unfold FF
  rw [leadingCoeff_add_of_degree_lt, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul,
    leadingCoeff_C, TT_pow_lc, J1_lc, J2_lc]
  rw [degree_one, degree_eq_natDegree (FF_rest_ne P k i), FF_rest_natDeg]
  have := dd_pos k
  exact_mod_cast (by positivity : 0 < 3 ^ i + dd k + dd k)

theorem FF_eval0 (P : Cfg) (k i : ℕ) : (FF P k i).eval 0 = 1 := by
  simp [FF, TT]

theorem FF_coeff0 (P : Cfg) (k i : ℕ) : (FF P k i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, FF_eval0]

theorem FF_map2 (P : Cfg) (k i : ℕ) : (FF P k i).map (Int.castRingHom (ZMod 2)) = 1 := by
  unfold FF
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_C]
  have h2 : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  rw [h2, map_zero, zero_mul, zero_mul, zero_mul, add_zero, Polynomial.map_one]

theorem FF_coprime (P : Cfg) (k i : ℕ) : IsCoprime ((FF P k i).coeff 0) (FF P k i).leadingCoeff := by
  rw [FF_coeff0]; exact isCoprime_one_left

theorem not4_odd_prod {d : ℤ} (hd : Odd d) (a b c : ℕ) :
    ¬ (4 : ℤ) ∣ 2 * d ^ a * d ^ b * d ^ c := by
  have ho : Odd (d ^ a * d ^ b * d ^ c) := ((hd.pow).mul hd.pow).mul hd.pow
  obtain ⟨t, ht⟩ := ho
  rw [mul_assoc, mul_assoc, ← mul_assoc (d ^ a), ht]; omega

theorem FF_irred (P : Cfg) (k i : ℕ) : Irreducible (FF P k i) := by
  apply irr_crit _ (by rw [FF_natDeg]; have := dd_pos k; positivity)
    (FF_coprime P k i) (FF_map2 P k i)
  rw [FF_lc]; exact not4_odd_prod P.d_odd _ _ _

theorem FF_prim (P : Cfg) (k i : ℕ) : (FF P k i).IsPrimitive := prim_of_coprime _ (FF_coprime P k i)

theorem FA_prim (P : Cfg) (k : ℕ) : (FA P k).IsPrimitive := by
  unfold FA
  refine (GG_prim P k).mul ?_
  rw [Finset.prod_eq_multiset_prod]
  apply Multiset.prod_induction _ _ (fun a b ha hb => ha.mul hb) isPrimitive_one
  intro p hp
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hp
  exact FF_prim P k i

theorem FA_ne (P : Cfg) (k : ℕ) : FA P k ≠ 0 := (FA_prim P k).ne_zero

theorem FA_eval0 (P : Cfg) (k : ℕ) : (FA P k).eval 0 = P.c0 := by
  unfold FA
  rw [eval_mul, GG_eval0, eval_prod]
  have h1 : ∏ i : Fin k, eval 0 (FF P k i) = 1 :=
    Finset.prod_eq_one fun i _ => FF_eval0 P k i
  rw [h1, mul_one]

theorem GG_prime (P : Cfg) (k : ℕ) : Prime (GG P k) := (GG_irred P k).prime

theorem FF_prime (P : Cfg) (k i : ℕ) : Prime (FF P k i) := (FF_irred P k i).prime

theorem two_prime : Prime (C 2 : ℤ[X]) := prime_C_iff.mpr Int.prime_two

end
end SCF
