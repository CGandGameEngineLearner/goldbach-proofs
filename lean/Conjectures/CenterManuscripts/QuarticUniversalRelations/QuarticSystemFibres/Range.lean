import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Jets

/-! Jets of Bl have Z[1/146] coefficients; the constants z/146^k are realised exactly. -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

/-- the defining predicate of RS -/
def rsP (m : ℕ) (x : Q4 m) : Prop :=
  ∃ N : ℕ, ∃ P : ℤ[X], (146 : Q4 m) ^ N * x = mk4 m (P.map (Int.castRingHom ℚ))

lemma rsP_mul {x y : Q4 m} (hx : rsP m x) (hy : rsP m y) : rsP m (x * y) := by
  obtain ⟨a, P, hP⟩ := hx
  obtain ⟨b, Q, hQ⟩ := hy
  refine ⟨a + b, P * Q, ?_⟩
  rw [Polynomial.map_mul, map_mul, ← hP, ← hQ]
  ring

lemma rsP_add {x y : Q4 m} (hx : rsP m x) (hy : rsP m y) : rsP m (x + y) := by
  obtain ⟨a, P, hP⟩ := hx
  obtain ⟨b, Q, hQ⟩ := hy
  refine ⟨a + b, 146 ^ b * P + 146 ^ a * Q, ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    map_add, map_mul, map_pow, map_ofNat]
  rw [← hP, ← hQ]
  ring

lemma rsP_neg {x : Q4 m} (hx : rsP m x) : rsP m (-x) := by
  obtain ⟨a, P, hP⟩ := hx
  exact ⟨a, -P, by rw [Polynomial.map_neg, map_neg, ← hP]; ring⟩

/-- classes of polynomials with Z[1/146] coefficients -/
def RS (m : ℕ) : Subring (Q4 m) :=
  { carrier := {x | rsP m x}, mul_mem' := rsP_mul, one_mem' := ⟨0, 1, by simp⟩,
    zero_mem' := ⟨0, 0, by simp⟩, neg_mem' := rsP_neg, add_mem' := rsP_add }

lemma mk4_map_mem (P : ℤ[X]) : mk4 m (P.map (Int.castRingHom ℚ)) ∈ RS m :=
  ⟨0, P, by rw [pow_zero, one_mul]⟩

lemma intC_mem (a : ℤ) : mk4 m (C (a : ℚ)) ∈ RS m := by
  have := mk4_map_mem (m := m) (C a)
  rwa [Polynomial.map_C, eq_intCast] at this

lemma X_mem : mk4 m X ∈ RS m := by
  have := mk4_map_mem (m := m) X
  rwa [Polynomial.map_X] at this

lemma e146 (N : ℕ) : (146 : Q4 m) ^ N = mk4 m (C ((146 : ℚ) ^ N)) := by
  simp only [map_pow, map_ofNat]

lemma half_mem : mk4 m (C (1/2)) ∈ RS m := by
  refine ⟨1, C 73, ?_⟩
  rw [e146, ← map_mul, ← C_mul, Polynomial.map_C, eq_intCast]
  norm_num

lemma inv73_mem : mk4 m (C (73⁻¹)) ∈ RS m := by
  refine ⟨1, C 2, ?_⟩
  rw [e146, ← map_mul, ← C_mul, Polynomial.map_C, eq_intCast]
  norm_num

lemma sub73_mem (p : ℤ[X]) : mk4 m (sub73 p) ∈ RS m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, sub73_X, sub73_C, map_mul, map_pow, map_mul]
    exact mul_mem (intC_mem a) (pow_mem (mul_mem inv73_mem X_mem) n)

lemma JJ_map (m : ℕ) : (JJ ℤ m).map (Int.castRingHom ℚ) = JJ ℚ m := by
  unfold JJ
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_ofNat]

lemma J_mem : mk4 m (JJ ℚ m) ∈ RS m := by
  have := mk4_map_mem (m := m) (JJ ℤ m)
  rwa [JJ_map] at this

lemma two_mem : mk4 m (C 2) ∈ RS m := by
  have := intC_mem (m := m) 2
  simpa using this

lemma hh_mem (i : ℕ) : mk4 m (hh m i) ∈ RS m := by
  unfold hh
  simp only [map_add, map_mul, map_pow]
  exact add_mem (mul_mem two_mem (pow_mem X_mem _))
    (mul_mem (mul_mem two_mem (pow_mem J_mem _)) (pow_mem X_mem _))

lemma U1_inv_mem (a : ℚ[X]) (ha : mk4 m a ∈ RS m) : (((U1 m a)⁻¹ : (Q4 m)ˣ) : Q4 m) ∈ RS m := by
  rw [U1_inv_val]
  simp only [map_sub, map_add, map_mul, map_pow, map_one]
  exact sub_mem (add_mem (sub_mem (one_mem _) (mul_mem J_mem ha))
    (mul_mem (pow_mem J_mem 2) (pow_mem ha 2))) (mul_mem (pow_mem J_mem 3) (pow_mem ha 3))

lemma rUG_inv_mem : (((rU m (uG m))⁻¹ : (Q4 m)ˣ) : Q4 m) ∈ RS m := by
  rw [rU_uG, mul_inv_rev, Units.val_mul, ← map_inv, cU_val]
  refine mul_mem (U1_inv_mem _ half_mem) ?_
  simpa using (half_mem (m := m))

lemma rUF_inv_mem (i : Fin (m + 1)) : (((rU m (uF m i))⁻¹ : (Q4 m)ˣ) : Q4 m) ∈ RS m := by
  rw [rU_uF]
  exact U1_inv_mem _ (hh_mem i)

lemma rho_mem (b : Bl m) : rho m b ∈ RS m := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FP m) b
  set V : (Bl m)ˣ := uG m * ∏ i, uF m i with hV
  have hFP : algebraMap ℤ[X] (Bl m) (FP m) = (V : Bl m) := FP_units m
  have e2 := congrArg (rho m) e
  rw [map_mul, map_pow, hFP, ← rU_val, rho_alg] at e2
  have hb : rho m b = mk4 m (sub73 a) * (((rU m V)⁻¹ : (Q4 m)ˣ) : Q4 m) ^ n := by
    rw [← e2, mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow,
      mul_one]
  rw [hb]
  refine mul_mem (sub73_mem a) (pow_mem ?_ n)
  rw [hV, map_mul, map_prod, mul_inv_rev, Units.val_mul]
  refine mul_mem ?_ rUG_inv_mem
  have key : ∀ s : Finset (Fin (m + 1)),
      (((∏ i ∈ s, rU m (uF m i))⁻¹ : (Q4 m)ˣ) : Q4 m) ∈ RS m := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, inv_one, Units.val_one]; exact one_mem _
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_inv_rev, Units.val_mul]
      exact mul_mem ih (rUF_inv_mem a)
  exact key Finset.univ

lemma JJ_ne_one (m : ℕ) : JJ ℤ m ≠ 1 := by
  intro h
  have := JJ_natDegree ℤ m
  rw [h, natDegree_one] at this
  exact (dd_pos m).ne this

/-- the constant digit of an element of A' lies in Z[1/146] -/
lemma piQ_mem {H : Finset (MvPolynomial (Fin (m + 1)) ℤ)} {b : Bl m} (hb : good m H b) :
    ∃ z : ℤ, ∃ k : ℕ, piQ m b = (z : ℚ) / 146 ^ k := by
  obtain ⟨γ, a, e, -, -, hr, -, -⟩ := hb
  rw [piQ_good hr]
  obtain ⟨N, P, hP⟩ := rho_mem b
  rw [hr, e146, ← map_mul] at hP
  obtain ⟨r, hr4⟩ := (mk4_eq_iff m _ _).mp hP.symm
  have hJm := JJ_monic ℤ m
  have hQ := modByMonic_add_div P (JJ ℤ m)
  have hQm := congrArg (Polynomial.map (Int.castRingHom ℚ)) hQ
  rw [Polynomial.map_add, Polynomial.map_mul, JJ_map] at hQm
  set Q := P %ₘ JJ ℤ m
  have hQd : Q.natDegree < dd m := by
    rw [← JJ_natDegree ℤ m]; exact natDegree_modByMonic_lt P hJm (JJ_ne_one m)
  have hd : JJ ℚ m ∣ Q.map (Int.castRingHom ℚ) - C ((146 : ℚ) ^ N * γ) := by
    refine ⟨JJ ℚ m ^ 3 * r - (P /ₘ JJ ℤ m).map (Int.castRingHom ℚ) +
      C ((146 : ℚ) ^ N) * (JJ ℚ m * a + JJ ℚ m ^ 2 * e), ?_⟩
    rw [C_mul]
    linear_combination hr4 + hQm
  have h0 := digit_zero m _ (lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt ((natDegree_map_le).trans_lt hQd) (by rw [natDegree_C]; exact dd_pos m))) hd
  have hc := congrArg (fun p : ℚ[X] => p.coeff 0) h0
  simp only [coeff_sub, coeff_map, coeff_C_zero, coeff_zero, eq_intCast] at hc
  refine ⟨Q.coeff 0, N, ?_⟩
  have h146 : (146 : ℚ) ^ N ≠ 0 := by positivity
  field_simp
  linarith

/-- an element with jet 1/2 -/
def e2 (m : ℕ) : Bl m :=
  algebraMap ℤ[X] (Bl m) ((8 + 16 * JJ ℤ m + 12 * JJ ℤ m ^ 2 + 4 * JJ ℤ m ^ 3).comp (C 73 * X)) *
    (((uG m)⁻¹ : (Bl m)ˣ) : Bl m) ^ 4

lemma rho_e2 : rho m (e2 m) = mk4 m (C (1/2)) := by
  set ι := (((rU m (uG m))⁻¹ : (Q4 m)ˣ) : Q4 m) with hιdef
  have hι : ι * mk4 m (C 2 + JJ ℚ m) = 1 := by
    rw [hιdef, ← rho_GG, ← uG_val, ← rU_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : C (1/2 : ℚ) * 2 = 1 := by
    rw [show (2 : ℚ[X]) = C 2 by simp only [map_ofNat], ← C_mul]
    norm_num
  have hq : mk4 m (C (1/2)) * mk4 m (C 2 + JJ ℚ m) ^ 4 =
      mk4 m (8 + 16 * JJ ℚ m + 12 * JJ ℚ m ^ 2 + 4 * JJ ℚ m ^ 3) := by
    rw [← map_pow, ← map_mul, mk4_eq_iff]
    refine ⟨C (1/2), ?_⟩
    simp only [map_ofNat]
    linear_combination (8 + 16 * JJ ℚ m + 12 * JJ ℚ m ^ 2 + 4 * JJ ℚ m ^ 3) * h2
  have hu : rho m (((uG m)⁻¹ : (Bl m)ˣ) : Bl m) = ι := by
    rw [hιdef, ← map_inv, rU_val]
  unfold e2
  rw [map_mul, map_pow, hu, rho_alg, sub73_comp]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    JJ_map]
  linear_combination (-ι ^ 4) * hq + (mk4 m (C (1/2)) * ((ι * mk4 m (C 2 + JJ ℚ m)) ^ 3 +
    (ι * mk4 m (C 2 + JJ ℚ m)) ^ 2 + ι * mk4 m (C 2 + JJ ℚ m) + 1)) * hι

lemma sub73_lin : sub73 (C 73 * X) = X := by
  rw [map_mul, sub73_X, sub73_C, ← mul_assoc, ← C_mul]
  norm_num

/-- an element with jet 1/73 -/
def e73 (m : ℕ) : Bl m :=
  10 + 9 * algebraMap ℤ[X] (Bl m) X * TT m ^ (3 ^ (m + 1)) * (108 + 54 * TT m ^ dd m +
    12 * TT m ^ (2 * dd m) + TT m ^ (3 * dd m))

lemma rho_e73 : rho m (e73 m) = mk4 m (C (73⁻¹)) := by
  unfold e73
  simp only [map_add, map_mul, map_pow, map_ofNat, rho_TT, rho_alg, sub73_X]
  have h73 : mk4 m (C (73⁻¹ : ℚ)) * 73 = 1 := by
    rw [show (73 : Q4 m) = mk4 m (C 73) by simp only [map_ofNat], ← map_mul, ← C_mul]
    norm_num
  have hj4 : (3 + mk4 m X ^ dd m) ^ 4 = 0 := by
    have := jj4 (m := m)
    simp only [jj, JJ, map_add, map_pow, map_ofNat] at this
    exact this
  rw [show dd m = 3 ^ (m + 1) + 1 from rfl] at hj4 ⊢
  linear_combination (-10) * h73 + 9 * mk4 m (C (73⁻¹ : ℚ)) * hj4

/-- every z / 146^k is the jet of an element of Bl -/
lemma const_real (z : ℤ) (k : ℕ) : ∃ b : Bl m, rho m b = mk4 m (C ((z : ℚ) / 146 ^ k)) := by
  refine ⟨z * (e2 m * e73 m) ^ k, ?_⟩
  rw [show (z : ℚ) / 146 ^ k = z * (1/2 * 73⁻¹) ^ k by
    rw [show (1/2 * 73⁻¹ : ℚ) = 146⁻¹ by norm_num, inv_pow, div_eq_mul_inv]]
  rw [map_mul, map_pow, map_mul, rho_e2, rho_e73, map_intCast]
  simp only [map_mul, map_pow, map_intCast]

end
end QSF
