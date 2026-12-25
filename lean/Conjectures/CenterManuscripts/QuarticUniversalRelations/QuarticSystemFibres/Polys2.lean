import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Polys

open Polynomial

namespace QSF
noncomputable section

lemma GG_eq (m : ℕ) : GG m = C 5 + C ((73:ℤ) ^ dd m) * X ^ dd m := by
  simp only [GG, gg, JJ, add_comp, C_comp, X_pow_comp, mul_pow, C_pow]
  rw [← add_assoc, ← C_add]
  norm_num

lemma GG_coeff (m n : ℕ) : (GG m).coeff n =
    (if n = 0 then 5 else 0) + (if n = dd m then (73:ℤ) ^ dd m else 0) := by
  rw [GG_eq, coeff_add, coeff_C, coeff_C_mul_X_pow]

lemma GG_natDegree (m : ℕ) : (GG m).natDegree = dd m := by
  rw [GG_eq, natDegree_C_add, natDegree_C_mul_X_pow _ _ (by positivity)]

lemma GG_leadingCoeff (m : ℕ) : (GG m).leadingCoeff = (73:ℤ) ^ dd m := by
  rw [leadingCoeff, GG_natDegree, GG_coeff]
  have := dd_pos m
  simp [this.ne']

lemma not_dvd_73pow (p : ℕ) (hp : p.Prime) (hp73 : p ≠ 73) (k : ℕ) : ¬ (p:ℤ) ∣ (73:ℤ) ^ k := by
  intro h
  have := Int.Prime.dvd_pow' hp h
  have h' : p ∣ 73 := by exact_mod_cast this
  rcases (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h' with rfl
  exact hp73 rfl

lemma GG_isPrimitive (m : ℕ) : (GG m).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h5 := hr 0
  have h73 := hr (dd m)
  rw [GG_coeff] at h5 h73
  have hd := (dd_pos m).ne'
  simp only [if_pos rfl, (dd_pos m).ne, if_false, add_zero, zero_add, hd] at h5 h73
  have hc : IsCoprime (5:ℤ) ((73:ℤ) ^ dd m) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact hc.isUnit_of_dvd' h5 h73

lemma FF_isPrimitive (m i : ℕ) : (FF m i).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have := hr 0
  rw [FF_coeff0] at this
  exact isUnit_of_dvd_one this

lemma FP_isPrimitive (m : ℕ) : (FP m).IsPrimitive := by
  unfold FP
  refine (GG_isPrimitive m).mul ?_
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isPrimitive_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (FF_isPrimitive m a).mul ih

lemma FP_ne_zero (m : ℕ) : FP m ≠ 0 := (FP_isPrimitive m).ne_zero

lemma GG_irreducible (m : ℕ) : Irreducible (GG m) := by
  have hP : (Ideal.span {(5:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))
  have hdeg : (GG m).degree = dd m := by
    rw [degree_eq_natDegree (GG_isPrimitive m).ne_zero, GG_natDegree]
  apply irreducible_of_eisenstein_criterion hP
  · rw [GG_leadingCoeff, Ideal.mem_span_singleton]
    exact not_dvd_73pow 5 (by norm_num) (by norm_num) _
  · intro n hn
    rw [hdeg, Nat.cast_lt] at hn
    rw [GG_coeff, if_neg hn.ne, add_zero, Ideal.mem_span_singleton]
    split_ifs <;> simp
  · rw [hdeg]; exact_mod_cast dd_pos m
  · rw [Ideal.span_singleton_pow, GG_coeff, Ideal.mem_span_singleton,
      if_pos rfl, if_neg (dd_pos m).ne]
    norm_num
  · exact GG_isPrimitive m

lemma GG_prime (m : ℕ) : Prime (GG m) := (GG_irreducible m).prime

lemma FF_prime {m i : ℕ} (hi : i ≤ m) : Prime (FF m i) := (FF_irreducible hi).prime

lemma two_prime : Prime (2 : ℤ[X]) := by
  rw [show (2 : ℤ[X]) = C 2 from rfl]
  exact prime_C_iff.mpr Int.prime_two

end
end QSF
