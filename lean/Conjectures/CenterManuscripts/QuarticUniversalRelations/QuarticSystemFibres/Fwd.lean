import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Ev73

/-! The forward direction, part 1: the parameter u is G prod F_i^(n_i). -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

/-- Q[T]/(J^2) -/
abbrev Q2 (m : ℕ) := ℚ[X] ⧸ Ideal.span {JJ ℚ m ^ 2}

/-- the quotient map -/
abbrev mk2 (m : ℕ) : ℚ[X] →+* Q2 m := Ideal.Quotient.mk _

lemma span42 (m : ℕ) : Ideal.span {JJ ℚ m ^ 4} ≤ Ideal.span {JJ ℚ m ^ 2} := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ (by norm_num)

/-- Q4 -> Q2 -/
def f42 (m : ℕ) : Q4 m →+* Q2 m := Ideal.Quotient.factor (span42 m)

lemma f42_mk (p : ℚ[X]) : f42 m (mk4 m p) = mk2 m p := Ideal.Quotient.factor_mk _ _

lemma j2_pows : mk2 m (JJ ℚ m) ^ 2 = 0 ∧ mk2 m (JJ ℚ m) ^ 3 = 0 ∧ mk2 m (JJ ℚ m) ^ 4 = 0 ∧
    mk2 m (JJ ℚ m) ^ 5 = 0 ∧ mk2 m (JJ ℚ m) ^ 6 = 0 ∧ mk2 m (JJ ℚ m) ^ 7 = 0 ∧
    mk2 m (JJ ℚ m) ^ 8 = 0 := by
  have h2 : mk2 m (JJ ℚ m) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h3 : mk2 m (JJ ℚ m) ^ 3 = 0 := by rw [pow_succ, h2, zero_mul]
  have h4 : mk2 m (JJ ℚ m) ^ 4 = 0 := by rw [pow_succ, h3, zero_mul]
  have h5 : mk2 m (JJ ℚ m) ^ 5 = 0 := by rw [pow_succ, h4, zero_mul]
  have h6 : mk2 m (JJ ℚ m) ^ 6 = 0 := by rw [pow_succ, h5, zero_mul]
  have h7 : mk2 m (JJ ℚ m) ^ 7 = 0 := by rw [pow_succ, h6, zero_mul]
  have h8 : mk2 m (JJ ℚ m) ^ 8 = 0 := by rw [pow_succ, h7, zero_mul]
  exact ⟨h2, h3, h4, h5, h6, h7, h8⟩

lemma digits2 (p0 p1 : ℚ[X]) (h0 : p0.natDegree < dd m) (h1 : p1.natDegree < dd m)
    (h : mk2 m (p0 + JJ ℚ m * p1) = 0) : p0 = 0 ∧ p1 = 0 := by
  have hd : JJ ℚ m ^ 2 ∣ p0 + JJ ℚ m * p1 := by
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨e0, d1⟩ := digit_step 1 _ _ h0 hd
  exact ⟨e0, digit_zero m p1 h1 (by simpa using d1)⟩

/-- the second jet of the equation Y u = (u - 2)^4 -/
lemma jet2 {u y : Bl m} {w γ : ℚ} {Lh a e N : ℚ[X]}
    (hu : rho m u = mk4 m (C w * (1 + JJ ℚ m * Lh) + JJ ℚ m ^ 2 * N))
    (hy : rho m y = mk4 m (C γ + JJ ℚ m ^ 2 * a + JJ ℚ m ^ 3 * e))
    (hY : (u - 2) ^ 4 = (60 + 73 * y) * u) :
    mk2 m (C ((60 + 73 * γ) * w - (w - 2) ^ 4) +
      JJ ℚ m * (C ((60 + 73 * γ) * w - 4 * (w - 2) ^ 3 * w) * Lh)) = 0 := by
  have E := congrArg (fun q => f42 m (rho m q)) hY
  simp only [map_pow, map_sub, map_mul, map_add, map_ofNat, hu, hy, f42_mk] at E
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := j2_pows (m := m)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at E ⊢
  linear_combination (norm := skip) (-1 : Q2 m) * E
  ring_nf
  simp only [h2, h3, h4, h5, h6, h7, h8, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    zero_sub, neg_zero]
  try ring_nf

/-- the third jet of the equation (u-2)^2 (1 + 73 z (u-2)) = (31 + 73 x) u -/
lemma jet3 {u x z : Bl m} {γx γz : ℚ} {L M N ax ex az ez : ℚ[X]}
    (hu : rho m u = mk4 m (C 2 + JJ ℚ m * L + JJ ℚ m ^ 2 * M + JJ ℚ m ^ 3 * N))
    (hx : rho m x = mk4 m (C γx + JJ ℚ m ^ 2 * ax + JJ ℚ m ^ 3 * ex))
    (hz : rho m z = mk4 m (C γz + JJ ℚ m ^ 2 * az + JJ ℚ m ^ 3 * ez))
    (hX : (u - 2) ^ 2 * (1 + 73 * z * (u - 2)) = (31 + 73 * x) * u) :
    mk4 m (C (2 * (31 + 73 * γx)) + JJ ℚ m * (C (31 + 73 * γx) * L + JJ ℚ m *
      (C (31 + 73 * γx) * M + C 146 * ax - L ^ 2 + JJ ℚ m * (C (31 + 73 * γx) * N +
        C 73 * ax * L + C 146 * ex - C 2 * L * M - C (73 * γz) * L ^ 3)))) = 0 := by
  have E := congrArg (rho m) hX
  simp only [map_pow, map_sub, map_mul, map_add, map_ofNat, map_one, hu, hx, hz] at E
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := jj_pows (m := m)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one] at E ⊢
  linear_combination (norm := skip) (-1 : Q4 m) * E
  ring_nf
  simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_sub, neg_zero]
  try ring_nf

lemma w_cases (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (j : ℤ) (c0 : ℚ)
    (h0 : c0 * ((ε : ℚ) * 2 ^ j) - ((ε : ℚ) * 2 ^ j - 2) ^ 4 = 0)
    (h1 : c0 * ((ε : ℚ) * 2 ^ j) - 4 * ((ε : ℚ) * 2 ^ j - 2) ^ 3 * ((ε : ℚ) * 2 ^ j) = 0) :
    ε = 1 ∧ j = 1 := by
  have h : ((ε : ℚ) * 2 ^ j - 2) ^ 3 * (3 * ((ε : ℚ) * 2 ^ j) + 2) = 0 := by
    linear_combination h0 - h1
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast] at h
    rcases mul_eq_zero.mp h with h | h
    · have h' : (ε : ℚ) * 2 ^ N = 2 := by
        have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
        linear_combination this
      have hz : ε * 2 ^ N = 2 := by exact_mod_cast h'
      have hp : 0 < (2:ℤ) ^ N := by positivity
      rcases hε with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have h2 : (2:ℕ) ^ N = 2 ^ 1 := by
          have : (2:ℤ) ^ N = 2 := by linarith
          exact_mod_cast this
        have := Nat.pow_right_injective (le_refl 2) h2
        rw [this]; rfl
      · linarith
    · have hz : 3 * (ε * 2 ^ N) + 2 = 0 := by exact_mod_cast h
      generalize (2:ℤ) ^ N = P at hz
      rcases hε with rfl | rfl <;> omega
  · rw [zpow_neg, zpow_natCast] at h
    have hp : (2:ℚ) ^ N ≠ 0 := by positivity
    have hpz : 0 < (2:ℤ) ^ N := by positivity
    rcases mul_eq_zero.mp h with h | h
    · have h' : (ε : ℚ) * ((2:ℚ) ^ N)⁻¹ = 2 := by
        have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
        linear_combination this
      rw [mul_inv_eq_iff_eq_mul₀ hp] at h'
      have hz : ε = 2 * 2 ^ N := by exact_mod_cast h'
      generalize (2:ℤ) ^ N = P at hz hpz
      rcases hε with rfl | rfl <;> omega
    · have e : (3 * ((ε : ℚ) * ((2:ℚ) ^ N)⁻¹) + 2) * 2 ^ N = 3 * ε + 2 * 2 ^ N := by
        field_simp
      rw [h, zero_mul] at e
      have hz : 3 * ε + 2 * 2 ^ N = 0 := by exact_mod_cast e.symm
      generalize (2:ℤ) ^ N = P at hz hpz
      rcases hε with rfl | rfl <;> omega

lemma Lh_deg (k : ℤ) (n : Fin (m + 1) → ℤ) :
    ((k : ℚ[X]) * C (1/2) + AA m Finset.univ n).natDegree ≤ 3 ^ m := by
  refine natDegree_add_le_of_degree_le ?_ (AA_deg _ _)
  rw [← C_eq_intCast, ← C_mul, natDegree_C]
  exact Nat.zero_le _

lemma Lh_coeff0 (k : ℤ) (n : Fin (m + 1) → ℤ) :
    ((k : ℚ[X]) * C (1/2) + AA m Finset.univ n).coeff 0 = (k : ℚ) / 2 := by
  rw [coeff_add, AA_coeff0, ← C_eq_intCast, ← C_mul, coeff_C_zero]
  ring

lemma lt_dd (m : ℕ) : 3 ^ m < dd m := by
  unfold dd
  rw [pow_succ]
  have : 0 < 3 ^ m := by positivity
  omega

/-- the parameter u is G prod F_i^(n_i) -/
lemma fwd_u {H : Finset (MvPolynomial (Fin (m + 1)) ℤ)} {u y : Bl m} (hy : good m H y)
    (hY : (u - 2) ^ 4 = (60 + 73 * y) * u) (h16 : u ∣ 16) (h73 : (73 : Bl m) ∣ u - 5) :
    ∃ n : Fin (m + 1) → ℤ, u = (UU m 1 n : Bl m) := by
  obtain ⟨α, hα, ε, hε, k, n, rfl⟩ := divisor_16 m u h16
  have hev := ev_of_dvd h73
  rw [map_mul, map_mul, map_intCast, map_pow, map_ofNat, ev_UU] at hev
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero, Units.val_one, mul_one] at hev
    exact k_ne_zero α hα ε hε hev
  obtain ⟨γ, a, e, -, -, hry, -, -⟩ := hy
  obtain ⟨N, hN⟩ := rho_UU2 (m := m) k n
  have h1 : rho m ((ε : Bl m) * 2 ^ α) = mk4 m (C ((ε : ℚ) * 2 ^ α)) := by
    simp only [map_mul, map_intCast, map_pow, map_ofNat]
  have hu : rho m ((ε : Bl m) * 2 ^ α * (UU m k n : Bl m)) =
      mk4 m (C ((ε : ℚ) * 2 ^ α * 2 ^ k) *
        (1 + JJ ℚ m * ((k : ℚ[X]) * C (1/2) + AA m Finset.univ n)) +
        JJ ℚ m ^ 2 * (C ((ε : ℚ) * 2 ^ α) * N)) := by
    rw [map_mul, h1, hN, ← map_mul]
    congr 1
    simp only [map_mul]
    ring
  have key := jet2 hu hry hY
  have hd1 : (C ((60 + 73 * γ) * ((ε : ℚ) * 2 ^ α * 2 ^ k) -
      4 * ((ε : ℚ) * 2 ^ α * 2 ^ k - 2) ^ 3 * ((ε : ℚ) * 2 ^ α * 2 ^ k)) *
      ((k : ℚ[X]) * C (1/2) + AA m Finset.univ n)).natDegree < dd m :=
    lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (Lh_deg k n)) (lt_dd m)
  obtain ⟨d0, d1⟩ := digits2 _ _ (by rw [natDegree_C]; exact dd_pos m) hd1 key
  rw [C_eq_zero] at d0
  have hLh : ((k : ℚ[X]) * C (1/2) + AA m Finset.univ n) ≠ 0 := by
    intro h0
    have := Lh_coeff0 (m := m) k n
    rw [h0, coeff_zero] at this
    have : (k : ℚ) = 0 := by linarith
    exact hk (by exact_mod_cast this)
  have d1' := (mul_eq_zero.mp d1).resolve_right hLh
  rw [C_eq_zero] at d1'
  have hw : (ε : ℚ) * 2 ^ α * 2 ^ k = ε * 2 ^ ((α : ℤ) + k) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]; ring
  rw [hw] at d0 d1'
  obtain ⟨rfl, hj⟩ := w_cases ε hε _ _ d0 d1'
  obtain rfl : k = 1 - α := by omega
  rw [Int.cast_one, one_mul] at hev
  have h0 := alpha_zero α hα hev
  subst h0
  exact ⟨n, by simp⟩

end
end QSF
