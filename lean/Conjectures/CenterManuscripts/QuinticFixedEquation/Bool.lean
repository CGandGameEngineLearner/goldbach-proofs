import Mathlib
import Conjectures.CenterManuscripts.CuspSquareCoefficients
import Conjectures.CenterManuscripts.QuinticFixedEquation.Expand

/-! The linear conditions on the second digit and the boolean system they encode (P9). -/

open Polynomial

namespace QFE
noncomputable section

def lin (k : ℕ) (v : ℚ[X]) : Prop :=
  (∀ i : Fin k, v.coeff (2 * 3 ^ (i : ℕ)) + 2 * v.coeff (3 ^ (i : ℕ)) = 0) ∧
    (∑ i : Fin k, v.coeff (3 ^ (i : ℕ))) + 8 * v.coeff 0 = 0

theorem lin_zero (k : ℕ) : lin k 0 := by simp [lin]

theorem lin_add (k : ℕ) (v w : ℚ[X]) (hv : lin k v) (hw : lin k w) : lin k (v + w) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [coeff_add]; linear_combination hv.1 i + hw.1 i
  · simp only [coeff_add, Finset.sum_add_distrib]; linear_combination hv.2 + hw.2

theorem lin_smul (k : ℕ) (c : ℚ) (v : ℚ[X]) (hv : lin k v) : lin k (C c * v) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [coeff_C_mul]; linear_combination c * hv.1 i
  · simp only [coeff_C_mul, ← Finset.mul_sum]; linear_combination c * hv.2

theorem lin_neg (k : ℕ) (v : ℚ[X]) (hv : lin k v) : lin k (-v) := by
  have := lin_smul k (-1) v hv
  rwa [map_neg, map_one, neg_one_mul] at this

def L0 (k : ℕ) (n : Fin k → ℤ) : ℤ[X] :=
  C (-1 : ℤ) + ∑ i : Fin k, monomial (3 ^ (i : ℕ)) (4 * n i)

theorem L0_coeffs (k : ℕ) (n : Fin k → ℤ) :
    ((L0 k n) ^ 2).coeff 0 = 1 ∧ ∀ i : Fin k, ((L0 k n) ^ 2).coeff (3 ^ (i : ℕ)) = -8 * n i ∧
      ((L0 k n) ^ 2).coeff (2 * 3 ^ (i : ℕ)) = 16 * (n i) ^ 2 := by
  have hc := Conjectures.CenterManuscripts.CuspSquareCoefficients k (-1) n
  dsimp only at hc
  obtain ⟨h0, h1, _⟩ := hc
  refine ⟨by rw [L0, h0]; norm_num, fun i => ?_⟩
  obtain ⟨a, b⟩ := h1 i
  exact ⟨by rw [L0, a]; ring, by rw [L0, b]⟩

theorem Lp_L0 (k : ℕ) (n : Fin k → ℤ) :
    Lp k (-1) n = C (1 / 2) * (L0 k n).map (Int.castRingHom ℚ) := by
  rw [Lp, L0, Polynomial.map_add, Polynomial.map_sum, map_C, mul_add, Finset.mul_sum, ← C_mul]
  congr 1
  · congr 1; simp only [eq_intCast, Int.cast_neg, Int.cast_one]; ring
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← mul_assoc, ← C_mul]
    congr 2
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat]; ring

theorem Lsq_coeff (k : ℕ) (n : Fin k → ℤ) (m : ℕ) :
    ((Lp k (-1) n) ^ 2).coeff m = 1 / 4 * (((L0 k n) ^ 2).coeff m : ℚ) := by
  rw [Lp_L0, mul_pow, ← C_pow, ← Polynomial.map_pow, coeff_C_mul, coeff_map]
  norm_num

theorem Lsq_c0 (k : ℕ) (n : Fin k → ℤ) : ((Lp k (-1) n) ^ 2).coeff 0 = 1 / 4 := by
  rw [Lsq_coeff, (L0_coeffs k n).1]; norm_num

theorem Lsq_c1 (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    ((Lp k (-1) n) ^ 2).coeff (3 ^ (i : ℕ)) = -2 * (n i : ℚ) := by
  rw [Lsq_coeff, ((L0_coeffs k n).2 i).1]; push_cast; ring

theorem Lsq_c2 (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    ((Lp k (-1) n) ^ 2).coeff (2 * 3 ^ (i : ℕ)) = 4 * (n i : ℚ) ^ 2 := by
  rw [Lsq_coeff, ((L0_coeffs k n).2 i).2]; push_cast; ring

theorem Lp_natDeg_half (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    (Lp k kk n).natDegree ≤ (3 ^ k - 1) / 2 := by
  rw [Lp]
  refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have h1 : 3 ^ ((i : ℕ) + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) i.isLt
  rw [pow_succ] at h1
  omega

theorem Lsq_natDeg (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : ((Lp k kk n) ^ 2).natDegree < dd k := by
  refine lt_of_le_of_lt natDegree_pow_le ?_
  have := Lp_natDeg_half k kk n
  have := Nat.one_le_pow k 3 (by norm_num)
  unfold dd
  omega

theorem bool_sol (k : ℕ) (n : Fin k → ℤ) (h01 : ∀ i, n i = 0 ∨ n i = 1) (hs : ∑ i, n i = 1) :
    ∃ j, n = Pi.single j 1 := by
  classical
  have hj : ∃ j, n j = 1 := by
    by_contra hne
    simp only [not_exists] at hne
    have : ∑ i, n i = 0 := Finset.sum_eq_zero (fun i _ => (h01 i).resolve_right (hne i))
    omega
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hj]
  · rw [Pi.single_eq_of_ne hij]
    rcases h01 i with h | h
    · exact h
    · exfalso
      have hle : ∑ l ∈ ({i, j} : Finset (Fin k)), n l ≤ ∑ l, n l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun l _ _ => by rcases h01 l with h' | h' <;> omega)
      rw [Finset.sum_pair hij, h, hj, hs] at hle
      omega

theorem lin_iff (k : ℕ) (n : Fin k → ℤ) :
    lin k (C (-1 / 17) * (Lp k (-1) n) ^ 2) ↔ ∃ j, n = Pi.single j 1 := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    apply bool_sol
    · intro i
      have := h1 i
      rw [coeff_C_mul, coeff_C_mul, Lsq_c1, Lsq_c2] at this
      have h' : ((n i * (n i - 1) : ℤ) : ℚ) = 0 := by push_cast; linear_combination (-17 / 4) * this
      have h'' : n i * (n i - 1) = 0 := by exact_mod_cast h'
      rcases mul_eq_zero.mp h'' with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · simp only [coeff_C_mul, Lsq_c1, Lsq_c0] at h2
      have h' : (((∑ i, n i) - 1 : ℤ) : ℚ) = 0 := by
        push_cast
        rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
        linear_combination (17 / 2) * h2
      have : (∑ i, n i) - 1 = 0 := by exact_mod_cast h'
      omega
  · rintro ⟨j, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [coeff_C_mul, coeff_C_mul, Lsq_c1, Lsq_c2]
      by_cases hij : i = j
      · subst hij; simp; norm_num
      · rw [Pi.single_eq_of_ne hij]; simp
    · simp only [coeff_C_mul, Lsq_c1, Lsq_c0]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have : ∑ i : Fin k, (((Pi.single j (1 : ℤ) : Fin k → ℤ) i : ℤ) : ℚ) = 1 := by
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      rw [this]; norm_num

end
end QFE
