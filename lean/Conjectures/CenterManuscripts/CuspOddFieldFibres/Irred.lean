import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Defs
import Conjectures.CenterManuscripts.CuspOddFieldFibres.OddDescent

/-! Degrees, Eisenstein criteria and irreducibility of g and f_i over Z, Q and odd degree fields. -/

open Polynomial Module

namespace COF
noncomputable section

theorem shape_natDegree (a b : ℤ) (hb : b ≠ 0) (n : ℕ) (hn : 0 < n) :
    (C a + C b * X ^ n).natDegree = n := by
  rw [natDegree_C_add, natDegree_C_mul_X_pow n b hb]

theorem shape_lc (a b : ℤ) (hb : b ≠ 0) (n : ℕ) (hn : 0 < n) :
    (C a + C b * X ^ n).leadingCoeff = b := by
  rw [leadingCoeff_add_of_degree_lt, leadingCoeff_C_mul_X_pow]
  rw [degree_C_mul_X_pow n hb]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn)

theorem JJ_shape (m : ℕ) : JJ m = C 149 + C (219 ^ dd m) * X ^ dd m := by
  rw [JJ, TT_pow]

theorem one_TT_shape (m : ℕ) : (1 + TT ^ dd m : ℤ[X]) = C 1 + C (219 ^ dd m) * X ^ dd m := by
  rw [TT_pow, C_1]

theorem gg_shape (m : ℕ) : gg m = C 151 + C (219 ^ dd m) * X ^ dd m := by
  rw [gg, TT_pow]

theorem p219 (n : ℕ) : (219 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)

theorem JJ_natDegree (m : ℕ) : (JJ m).natDegree = dd m := by
  rw [JJ_shape]; exact shape_natDegree _ _ (p219 _) _ (dd_pos m)

theorem JJ_lc (m : ℕ) : (JJ m).leadingCoeff = 219 ^ dd m := by
  rw [JJ_shape]; exact shape_lc _ _ (p219 _) _ (dd_pos m)

theorem JJ_ne (m : ℕ) : JJ m ≠ 0 := by
  intro h; have := JJ_lc m; rw [h, leadingCoeff_zero] at this; exact p219 _ this.symm

theorem gg_natDegree (m : ℕ) : (gg m).natDegree = dd m := by
  rw [gg_shape]; exact shape_natDegree _ _ (p219 _) _ (dd_pos m)

theorem gg_lc (m : ℕ) : (gg m).leadingCoeff = 219 ^ dd m := by
  rw [gg_shape]; exact shape_lc _ _ (p219 _) _ (dd_pos m)

theorem OT_natDegree (m : ℕ) : (1 + TT ^ dd m : ℤ[X]).natDegree = dd m := by
  rw [one_TT_shape]; exact shape_natDegree _ _ (p219 _) _ (dd_pos m)

theorem OT_lc (m : ℕ) : (1 + TT ^ dd m : ℤ[X]).leadingCoeff = 219 ^ dd m := by
  rw [one_TT_shape]; exact shape_lc _ _ (p219 _) _ (dd_pos m)

theorem OT_ne (m : ℕ) : (1 + TT ^ dd m : ℤ[X]) ≠ 0 := by
  intro h; have := OT_lc m; rw [h, leadingCoeff_zero] at this; exact p219 _ this.symm

/-- the top part of f_i -/
def BB (m i : ℕ) : ℤ[X] := JJ m ^ 3 * (1 + TT ^ dd m) ^ ee i

/-- the lower part of f_i -/
def AA (m i : ℕ) : ℤ[X] := C (eps i) * (1 + 2 * TT ^ (3 ^ i) * JJ m) + JJ m ^ 3 * C (2 * cc i)

theorem ff_split (m i : ℕ) : ff m i = AA m i + BB m i := by
  simp only [ff, AA, BB]; ring

/-- degree of f_i -/
def NN (m i : ℕ) : ℕ := dd m * 2 ^ (i + 2)

theorem BB_natDegree (m i : ℕ) : (BB m i).natDegree = NN m i := by
  rw [BB, natDegree_mul (pow_ne_zero _ (JJ_ne m)) (pow_ne_zero _ (OT_ne m)), natDegree_pow,
    natDegree_pow, JJ_natDegree, OT_natDegree, NN, ← ee_add i]
  ring

theorem BB_lc (m i : ℕ) : (BB m i).leadingCoeff = 219 ^ NN m i := by
  rw [BB, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, JJ_lc, OT_lc, NN, ← ee_add i,
    ← pow_mul, ← pow_mul, ← pow_add]
  ring_nf

theorem three_pow_lt (m i : ℕ) (hi : i ≤ m) : 3 ^ i < dd m := by
  have h1 : 3 ^ i ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hi
  have h2 := dd_gt m
  omega

theorem AA_natDegree_le (m i : ℕ) : (AA m i).natDegree ≤ 3 ^ i + 3 * dd m := by
  have hT : ∀ n, (TT ^ n).natDegree ≤ n := fun n => by
    rw [TT_pow]; exact natDegree_C_mul_X_pow_le _ _
  have hJ := JJ_natDegree m
  have h1 : (2 * TT ^ (3 ^ i) * JJ m).natDegree ≤ 0 + 3 ^ i + dd m :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_ofNat 2).le (hT _)) hJ.le
  have h2 : (1 + 2 * TT ^ (3 ^ i) * JJ m).natDegree ≤ 3 ^ i + 3 * dd m := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) (h1.trans (by
      rw [zero_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by norm_num)) _)))
  have h3 : (JJ m ^ 3 * C (2 * cc i)).natDegree ≤ 3 * dd m + 0 :=
    natDegree_mul_le_of_le (natDegree_pow_le_of_le 3 hJ.le) (natDegree_C _).le
  unfold AA
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h2) (h3.trans (by
    rw [add_zero]; exact Nat.le_add_left _ _)))

theorem AA_lt (m i : ℕ) (hi : i ≤ m) : (AA m i).natDegree < (BB m i).natDegree := by
  rw [BB_natDegree]
  have h1 := AA_natDegree_le m i
  have h2 := three_pow_lt m i hi
  have h3 : 4 ≤ 2 ^ (i + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := i); omega
  have h4 : dd m * 4 ≤ NN m i := Nat.mul_le_mul_left _ h3
  omega

theorem ff_natDegree (m i : ℕ) (hi : i ≤ m) : (ff m i).natDegree = NN m i := by
  rw [ff_split, natDegree_add_eq_right_of_natDegree_lt (AA_lt m i hi), BB_natDegree]

theorem ff_lc (m i : ℕ) (hi : i ≤ m) : (ff m i).leadingCoeff = 219 ^ NN m i := by
  rw [ff_split, leadingCoeff_add_of_degree_lt (degree_lt_degree (AA_lt m i hi)), BB_lc]

theorem NN_pos (m i : ℕ) : 0 < NN m i := by unfold NN; have := dd_pos m; positivity

/-- reduction modulo two -/
abbrev red2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

theorem ff_mod2 (m i : ℕ) : (ff m i).map red2 = X ^ NN m i := by
  have h219 : red2 219 = 1 := by decide
  have h149 : red2 149 = 1 := by decide
  have heps : red2 (eps i) = 1 := by
    unfold eps; split_ifs <;> decide
  have hc : red2 (2 * cc i) = 0 := by
    rw [map_mul]; have : red2 2 = 0 := by decide
    rw [this, zero_mul]
  have hT : TT.map red2 = X := by
    rw [TT, Polynomial.map_mul, map_C, map_X, h219, C_1, one_mul]
  have hJ : (JJ m).map red2 = 1 + X ^ dd m := by
    rw [JJ, Polynomial.map_add, map_C, h149, C_1, Polynomial.map_pow, hT]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    exact CharTwo.two_eq_zero
  have key : (ff m i).map red2 = 1 + (1 + X ^ dd m) ^ (2 ^ (i + 2)) := by
    rw [ff, ← ee_add i]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, heps, hc,
      Polynomial.map_one, hT, hJ, C_1, C_0, Polynomial.map_ofNat, h2]
    ring
  rw [key, add_pow_char_pow, one_pow, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, ← pow_mul,
    NN]

theorem not_two_dvd_219pow (n : ℕ) : ¬ (2 : ℤ) ∣ 219 ^ n := by
  intro h
  have := Int.prime_two.dvd_of_dvd_pow h
  norm_num at this

theorem prim_of_coprime (p : ℤ[X]) (h : IsCoprime (p.coeff 0) p.leadingCoeff) :
    p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  exact h.isUnit_of_dvd' (hr 0) (hr _)

theorem coprime219 (a : ℤ) (ha : a % 219 = 1) (n : ℕ) : IsCoprime a (219 ^ n) := by
  apply IsCoprime.pow_right
  refine ⟨1, -(a / 219), ?_⟩
  rw [one_mul]; omega

theorem ff_primitive (m i : ℕ) (hi : i ≤ m) : (ff m i).IsPrimitive := by
  apply prim_of_coprime
  rw [ff_lc m i hi]
  exact coprime219 _ (coeff0_ff_mod219 m i) _

theorem ff_irreducible (m i : ℕ) (hi : i ≤ m) : Irreducible (ff m i) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr
    Int.prime_two
  apply irreducible_of_eisenstein_criterion hP
  · rw [ff_lc m i hi, Ideal.mem_span_singleton]; exact not_two_dvd_219pow _
  · intro n hn
    rw [Ideal.mem_span_singleton]
    have hn' : n < NN m i := by
      rw [← ff_natDegree m i hi]; exact_mod_cast (coe_lt_degree.mp hn)
    have h := congrArg (fun p => p.coeff n) (ff_mod2 m i)
    simp only [coeff_map, coeff_X_pow, if_neg (Nat.ne_of_lt hn')] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  · rw [← natDegree_pos_iff_degree_pos, ff_natDegree m i hi]; exact NN_pos m i
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have h4 := coeff0_ff_mod4 m i
    norm_num at h
    omega
  · exact ff_primitive m i hi

theorem gg_irreducible (m : ℕ) : Irreducible (gg m) := by
  have hpr : Prime (151 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hP : (Ideal.span {(151 : ℤ)}).IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr hpr
  have hcoeff : ∀ n, n < dd m → (gg m).coeff n = if n = 0 then 151 else 0 := by
    intro n hn
    rw [gg_shape, coeff_add, coeff_C, coeff_C_mul_X_pow, if_neg (Nat.ne_of_lt hn)]
    split_ifs <;> simp
  apply irreducible_of_eisenstein_criterion hP
  · rw [gg_lc, Ideal.mem_span_singleton]
    intro h
    have := hpr.dvd_of_dvd_pow h
    omega
  · intro n hn
    have hn' : n < dd m := by
      rw [← gg_natDegree m]; exact_mod_cast (coe_lt_degree.mp hn)
    rw [hcoeff n hn', Ideal.mem_span_singleton]
    split_ifs <;> simp
  · rw [← natDegree_pos_iff_degree_pos, gg_natDegree]; exact dd_pos m
  · rw [hcoeff 0 (dd_pos m), if_pos rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num
  · apply prim_of_coprime
    rw [gg_lc, hcoeff 0 (dd_pos m), if_pos rfl]
    exact IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))

theorem gg_primitive (m : ℕ) : (gg m).IsPrimitive := by
  apply prim_of_coprime
  rw [gg_lc, gg_shape, coeff_add, coeff_C, if_pos rfl, coeff_C_mul_X_pow,
    if_neg (Nat.ne_of_lt (dd_pos m)), add_zero]
  exact IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))

theorem dd_eq (m : ℕ) : dd m = 2 ^ (2 * m + 2) := by
  rw [dd, show 4 = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf

theorem NN_eq (m i : ℕ) : NN m i = 2 ^ (2 * m + 2 + (i + 2)) := by
  rw [NN, dd_eq, ← pow_add]

theorem map_K_eq {K : Type*} [Field K] [CharZero K] (p : ℤ[X]) :
    p.map (Int.castRingHom K) = (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) := by
  rw [Polynomial.map_map]; congr 1; ext; simp

theorem irred_K_of {K : Type*} [Field K] [NumberField K] (hK : Odd (finrank ℚ K)) (p : ℤ[X])
    (hp : Irreducible p) (hprim : p.IsPrimitive) (b : ℕ) (hd : p.natDegree = 2 ^ b) :
    Irreducible (p.map (Int.castRingHom K)) := by
  rw [map_K_eq]
  apply odd_descent hK _ ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hp) b
  rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hd]

theorem ff_irreducible_K {K : Type*} [Field K] [NumberField K] (hK : Odd (finrank ℚ K))
    (m i : ℕ) (hi : i ≤ m) : Irreducible ((ff m i).map (Int.castRingHom K)) :=
  irred_K_of hK _ (ff_irreducible m i hi) (ff_primitive m i hi) _ (by
    rw [ff_natDegree m i hi, NN_eq])

theorem gg_irreducible_K {K : Type*} [Field K] [NumberField K] (hK : Odd (finrank ℚ K))
    (m : ℕ) : Irreducible ((gg m).map (Int.castRingHom K)) :=
  irred_K_of hK _ (gg_irreducible m) (gg_primitive m) _ (by rw [gg_natDegree, dd_eq])

end
end COF
