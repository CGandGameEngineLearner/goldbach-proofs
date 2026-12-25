import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Units

/-! The jet map rho : Bl -> Q[T]/(J^4), X -> T/73. -/

open Polynomial

namespace QSF
noncomputable section

/-- Q[T]/(J^4) -/
abbrev Q4 (m : ℕ) := ℚ[X] ⧸ Ideal.span {JJ ℚ m ^ 4}

/-- the quotient map -/
abbrev mk4 (m : ℕ) : ℚ[X] →+* Q4 m := Ideal.Quotient.mk _

lemma mk4_eq_iff (m : ℕ) (p q : ℚ[X]) : mk4 m p = mk4 m q ↔ JJ ℚ m ^ 4 ∣ p - q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma mk4_J4 (m : ℕ) : mk4 m (JJ ℚ m ^ 4) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

lemma mk4_J4_mul (m : ℕ) (q : ℚ[X]) : mk4 m (JJ ℚ m ^ 4 * q) = 0 := by
  rw [map_mul, mk4_J4, zero_mul]

lemma isUnit_mk4 (m : ℕ) (c : ℚ) (hc : c ≠ 0) (q : ℚ[X]) :
    IsUnit (mk4 m (C c + JJ ℚ m * q)) := by
  rw [map_add]
  apply IsNilpotent.isUnit_add_left_of_commute
  · exact ⟨4, by rw [← map_pow, mul_pow, mk4_J4_mul]⟩
  · exact (Polynomial.isUnit_C.mpr (Ne.isUnit hc)).map (mk4 m)
  · exact Commute.all _ _

/-- X -> T/73 from Z[X] to Q[T] -/
def sub73 : ℤ[X] →+* ℚ[X] := eval₂RingHom (C.comp (Int.castRingHom ℚ)) (C (73⁻¹ : ℚ) * X)

lemma sub73_X : sub73 X = C (73⁻¹ : ℚ) * X := eval₂_X _ _

lemma sub73_C (a : ℤ) : sub73 (C a) = C (a : ℚ) := eval₂_C _ _

lemma sub73_comp (p : ℤ[X]) : sub73 (p.comp (C 73 * X)) = p.map (Int.castRingHom ℚ) := by
  have h : sub73 (C 73 * X) = X := by
    rw [map_mul, sub73_X, sub73_C, ← mul_assoc, ← C_mul]
    norm_num
  rw [comp, hom_eval₂, h]
  have hc : sub73.comp C = C.comp (Int.castRingHom ℚ) := by
    ext a
    simp
  rw [hc]
  rfl

lemma gg_map (m : ℕ) : (gg ℤ m).map (Int.castRingHom ℚ) = gg ℚ m := by
  simp only [gg, JJ, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_one, map_ofNat, Polynomial.map_ofNat]

lemma ff_map (m i : ℕ) : (ff ℤ m i).map (Int.castRingHom ℚ) = ff ℚ m i := by
  simp only [ff, JJ, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_one, map_ofNat, Polynomial.map_ofNat]

lemma sub73_GG (m : ℕ) : sub73 (GG m) = gg ℚ m := by rw [GG, sub73_comp, gg_map]

lemma sub73_FF (m i : ℕ) : sub73 (FF m i) = ff ℚ m i := by rw [FF, sub73_comp, ff_map]

/-- the J-adic tail of f_i -/
def hh (m i : ℕ) : ℚ[X] := C 2 * X ^ (3 ^ i) + C 2 * JJ ℚ m ^ 3 * X ^ (i + 1)

lemma gg_form (m : ℕ) : gg ℚ m = C 2 + JJ ℚ m * 1 := by rw [gg, mul_one]

lemma ff_form (m i : ℕ) : ff ℚ m i = C 1 + JJ ℚ m * hh m i := by
  rw [ff, hh, C_1]; ring

lemma rho_unit (m : ℕ) : IsUnit (((mk4 m).comp sub73) (FP m)) := by
  rw [RingHom.comp_apply, FP, map_mul, map_prod, map_mul, map_prod, sub73_GG, gg_form]
  refine (isUnit_mk4 m 2 (by norm_num) 1).mul ?_
  rw [IsUnit.prod_univ_iff]
  intro i
  rw [sub73_FF, ff_form]
  exact isUnit_mk4 m 1 one_ne_zero _

/-- the jet map -/
def rho (m : ℕ) : Bl m →+* Q4 m := IsLocalization.Away.lift (FP m) (rho_unit m)

@[simp] lemma rho_alg (m : ℕ) (p : ℤ[X]) : rho m (algebraMap ℤ[X] (Bl m) p) = mk4 m (sub73 p) :=
  IsLocalization.Away.lift_eq _ _ _

lemma rho_GG (m : ℕ) : rho m (algebraMap ℤ[X] (Bl m) (GG m)) = mk4 m (C 2 + JJ ℚ m) := by
  rw [rho_alg, sub73_GG, gg]

lemma rho_FF (m i : ℕ) : rho m (algebraMap ℤ[X] (Bl m) (FF m i)) = mk4 m (1 + JJ ℚ m * hh m i) := by
  rw [rho_alg, sub73_FF, ff_form, C_1]

/-- the element 73 X of Bl, i.e. T -/
def TT (m : ℕ) : Bl m := algebraMap ℤ[X] (Bl m) (C 73 * X)

lemma rho_TT (m : ℕ) : rho m (TT m) = mk4 m X := by
  rw [TT, rho_alg, map_mul, sub73_X, sub73_C, ← mul_assoc, ← C_mul]
  norm_num

/-- digits: a polynomial of degree below d divisible by J vanishes -/
lemma digit_zero (m : ℕ) (p : ℚ[X]) (hp : p.natDegree < dd m) (h : JJ ℚ m ∣ p) : p = 0 := by
  by_contra hne
  have := natDegree_le_of_dvd h hne
  rw [JJ_natDegree] at this
  omega

end
end QSF
