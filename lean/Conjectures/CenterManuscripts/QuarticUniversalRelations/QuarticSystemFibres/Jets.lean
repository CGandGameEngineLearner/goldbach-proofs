import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Expand

/-! Jets of the units G^k prod F_i^(n_i) of Bl. -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

/-- rho on units -/
def rU (m : ℕ) : (Bl m)ˣ →* (Q4 m)ˣ := Units.map (rho m).toMonoidHom

lemma rU_val (u : (Bl m)ˣ) : ((rU m u : (Q4 m)ˣ) : Q4 m) = rho m u := rfl

/-- constants as units of Q4 -/
def cU (m : ℕ) : ℚˣ →* (Q4 m)ˣ := Units.map ((mk4 m).comp C).toMonoidHom

lemma cU_val (u : ℚˣ) : ((cU m u : (Q4 m)ˣ) : Q4 m) = mk4 m (C (u : ℚ)) := rfl

lemma cU_zpow (k : ℤ) : (((cU m (Units.mk0 2 two_ne_zero)) ^ k : (Q4 m)ˣ) : Q4 m) =
    mk4 m (C ((2:ℚ) ^ k)) := by
  rw [← map_zpow, cU_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]

lemma rU_uG : rU m (uG m) = cU m (Units.mk0 2 two_ne_zero) * U1 m (C (1/2)) := by
  ext
  rw [Units.val_mul, rU_val, cU_val, U1_val, uG_val, rho_GG, ← map_mul, Units.val_mk0]
  congr 1
  rw [mul_add, mul_one, mul_left_comm, ← C_mul]
  norm_num

lemma rU_uF (i : Fin (m + 1)) : rU m (uF m i) = U1 m (hh m i) := by
  ext
  rw [rU_val, uF_val, rho_FF, U1_val]

lemma rho_UU (k : ℤ) (n : Fin (m + 1) → ℤ) :
    rho m (UU m k n : Bl m) = mk4 m (C ((2:ℚ) ^ k)) * ((U1 m (C (1/2)) ^ k : (Q4 m)ˣ) : Q4 m) *
      ((∏ i : Fin (m + 1), U1 m (hh m i) ^ n i : (Q4 m)ˣ) : Q4 m) := by
  rw [← rU_val]
  unfold UU
  simp only [map_mul, map_zpow, map_prod, rU_uG, rU_uF]
  rw [(Commute.all (cU m (Units.mk0 2 two_ne_zero)) (U1 m (C (1/2)))).mul_zpow k, Units.val_mul,
    Units.val_mul, cU_zpow]

lemma rho_UU_one (n : Fin (m + 1) → ℤ) :
    rho m (UU m 1 n : Bl m) = mk4 m (C 2 + JJ ℚ m) *
      ((∏ i : Fin (m + 1), U1 m (hh m i) ^ n i : (Q4 m)ˣ) : Q4 m) := by
  rw [← rho_GG, ← uG_val, ← rU_val, ← rU_val, ← Units.val_mul]
  congr 1
  unfold UU
  rw [zpow_one, map_mul, map_prod]
  simp only [map_zpow, rU_uF]

/-- A = sum 2 n_i T^(3^i) -/
def AA (m : ℕ) (s : Finset (Fin (m + 1))) (n : Fin (m + 1) → ℤ) : ℚ[X] :=
  ∑ i ∈ s, monomial (3 ^ i.val) (2 * (n i : ℚ))

lemma pow_le_m (i : Fin (m + 1)) : 3 ^ i.val ≤ 3 ^ m :=
  Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp i.isLt)

lemma AA_deg (s : Finset (Fin (m + 1))) (n : Fin (m + 1) → ℤ) : (AA m s n).natDegree ≤ 3 ^ m := by
  unfold AA
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (pow_le_m i)

lemma AA_coeff0 (s : Finset (Fin (m + 1))) (n : Fin (m + 1) → ℤ) : (AA m s n).coeff 0 = 0 := by
  unfold AA
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial]

lemma LQ_eq (n : Fin (m + 1) → ℤ) : LQ m n = 1 + C 2 * AA m Finset.univ n := by
  unfold LQ LZ AA
  rw [Polynomial.map_add, Polynomial.map_sum, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun (i : Fin (m + 1)) _ => ?_
    rw [Polynomial.map_monomial, C_mul_monomial]
    congr 1
    simp only [eq_intCast]
    push_cast
    ring

lemma LQ_deg (n : Fin (m + 1) → ℤ) : (LQ m n).natDegree ≤ 3 ^ m := by
  rw [LQ_eq]
  refine natDegree_add_le_of_degree_le (by rw [natDegree_one]; exact Nat.zero_le _) ?_
  exact (natDegree_C_mul_le _ _).trans (AA_deg _ _)

lemma LQ_coeff0 (n : Fin (m + 1) → ℤ) : (LQ m n).coeff 0 = 1 := by
  rw [LQ_eq, coeff_add, coeff_C_mul, AA_coeff0]
  simp

lemma U1_hh_zpow (i : Fin (m + 1)) (k : ℤ) : ∃ c : ℚ,
    cong 3 (((U1 m (hh m i)) ^ k : (Q4 m)ˣ) : Q4 m)
      (1 + JJ ℚ m * monomial (3 ^ i.val) (2 * (k : ℚ)) +
        JJ ℚ m ^ 2 * (C (4 * c) * X ^ (2 * 3 ^ i.val))) := by
  obtain ⟨c, hc⟩ := U1_zpow3 (m := m) (hh m i) k
  refine ⟨c, cong_congr hc ⟨(k : ℚ[X]) * JJ ℚ m * C 2 * X ^ (i.val + 1) +
    C c * JJ ℚ m ^ 2 * C 2 * X ^ (i.val + 1) * (hh m i + C 2 * X ^ (3 ^ i.val)), ?_⟩⟩
  rw [← C_mul_X_pow_eq_monomial]
  unfold hh
  simp only [map_mul, map_intCast, map_ofNat]
  ring

lemma Fprod (n : Fin (m + 1) → ℤ) (s : Finset (Fin (m + 1))) : ∃ B : ℚ[X],
    B.natDegree ≤ 2 * 3 ^ m ∧ B.coeff 0 = 0 ∧
    cong 3 ((∏ i ∈ s, U1 m (hh m i) ^ n i : (Q4 m)ˣ) : Q4 m)
      (1 + JJ ℚ m * AA m s n + JJ ℚ m ^ 2 * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, cong_of_eq (by simp [AA])⟩
  | insert a s ha ih =>
    obtain ⟨B, hBd, hB0, hB⟩ := ih
    obtain ⟨c, hc⟩ := U1_hh_zpow a (n a)
    have h1 : 2 * 3 ^ a.val ≠ 0 := by positivity
    have ha' := pow_le_m a
    refine ⟨B + C (4 * c) * X ^ (2 * 3 ^ a.val) +
      monomial (3 ^ a.val) (2 * (n a : ℚ)) * AA m s n, ?_, ?_, ?_⟩
    · refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hBd ?_) ?_
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · refine natDegree_mul_le.trans ?_
        have e1 := natDegree_monomial_le (R := ℚ) (2 * (n a : ℚ)) (m := 3 ^ a.val)
        have e2 := AA_deg s n
        omega
    · have h1' : (0:ℕ) ≠ 2 * 3 ^ a.val := Ne.symm h1
      simp [hB0, mul_coeff_zero, AA_coeff0, coeff_X_pow, h1']
    · have e : AA m (insert a s) n = monomial (3 ^ a.val) (2 * (n a : ℚ)) + AA m s n :=
        Finset.sum_insert ha
      rw [Finset.prod_insert ha, Units.val_mul, e]
      refine cong_congr (cong_mul hc hB) ⟨monomial (3 ^ a.val) (2 * (n a : ℚ)) * B +
        C (4 * c) * X ^ (2 * 3 ^ a.val) * AA m s n +
        JJ ℚ m * C (4 * c) * X ^ (2 * 3 ^ a.val) * B, ?_⟩
      ring

/-- the jet of G prod F_i^(n_i) modulo J^3 -/
lemma rho_UU1 (n : Fin (m + 1) → ℤ) : ∃ M : ℚ[X], M.natDegree ≤ 2 * 3 ^ m ∧ M.coeff 0 = 0 ∧
    cong 3 (rho m (UU m 1 n : Bl m)) (C 2 + JJ ℚ m * LQ m n + JJ ℚ m ^ 2 * M) := by
  obtain ⟨B, hBd, hB0, hB⟩ := Fprod n Finset.univ
  refine ⟨AA m Finset.univ n + C 2 * B, ?_, ?_, ?_⟩
  · refine natDegree_add_le_of_degree_le ((AA_deg _ _).trans (by omega)) ?_
    exact (natDegree_C_mul_le _ _).trans hBd
  · rw [coeff_add, coeff_C_mul, AA_coeff0, hB0]
    ring
  · rw [rho_UU_one]
    refine cong_congr (cong_mul (cong_of_eq rfl) hB) ⟨B, ?_⟩
    rw [LQ_eq]
    ring

/-- the jet of G^k prod F_i^(n_i) modulo J^2 -/
lemma rho_UU2 (k : ℤ) (n : Fin (m + 1) → ℤ) : cong 2 (rho m (UU m k n : Bl m))
    (C ((2:ℚ) ^ k) * (1 + JJ ℚ m * ((k : ℚ[X]) * C (1/2) + AA m Finset.univ n))) := by
  obtain ⟨B, -, -, hB⟩ := Fprod n Finset.univ
  rw [rho_UU]
  refine cong_congr (cong_mul (cong_mul (cong_of_eq rfl) (U1_zpow2 (C (1/2)) k))
    (cong_mono hB (by norm_num))) ⟨C ((2:ℚ) ^ k) * ((k : ℚ[X]) * C (1/2) * AA m Finset.univ n +
      B + (k : ℚ[X]) * JJ ℚ m * C (1/2) * B), ?_⟩
  ring

end
end QSF
