import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.Defs

/-! Base-3 exponent uniqueness and exact coefficients of L1^2 and L2^2
    for L1 = -1/2 + sum_i 2 n_i X^(3^i) and L2 = -1 - sum_i 2 n_i X^(3^i). -/

open Polynomial

namespace SCF
noncomputable section

def Lp1 (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : ℚ[X] :=
  C ((kk : ℚ) / 2) + ∑ i : Fin k, C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))

def Lp2 (k : ℕ) (n : Fin k → ℤ) : ℚ[X] :=
  C (-1 : ℚ) + ∑ i : Fin k, C (-2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))

theorem Lp1_term_natDeg_le (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    (C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))).natDegree ≤ 3 ^ (k - 1) := by
  have hi : (i : ℕ) ≤ k - 1 := Nat.le_sub_one_of_lt i.isLt
  exact le_trans (natDegree_C_mul_X_pow_le _ _) (Nat.pow_le_pow_right (by decide) hi)

theorem Lp1_natDeg_le (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    (Lp1 k kk n).natDegree ≤ 3 ^ (k - 1) := by
  unfold Lp1
  refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => Lp1_term_natDeg_le k n i

theorem Lp2_natDeg_le (k : ℕ) (n : Fin k → ℤ) :
    (Lp2 k n).natDegree ≤ 3 ^ (k - 1) := by
  unfold Lp2
  refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => by
    have hi : (i : ℕ) ≤ k - 1 := Nat.le_sub_one_of_lt i.isLt
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (Nat.pow_le_pow_right (by decide) hi)

theorem coeff_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℚ[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

theorem two_mul_pow3_lt_dd (k : ℕ) (hk : 0 < k) : 2 * 3 ^ (k - 1) < dd k := by
  unfold dd
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    omega

theorem Lp1_natDeg_lt (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) : (Lp1 k kk n).natDegree < dd k := by
  cases k with
  | zero =>
    have h0 : Lp1 0 kk n = C ((kk : ℚ) / 2) := by unfold Lp1; simp
    rw [h0, natDegree_C]; exact dd_pos 0
  | succ m =>
    have h1 := Lp1_natDeg_le (m + 1) kk n
    have h2 := two_mul_pow3_lt_dd (m + 1) (Nat.succ_pos m)
    omega

theorem L1sq_natDeg_lt (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    ((Lp1 k kk n) ^ 2).natDegree < dd k := by
  cases k with
  | zero =>
    have h0 : Lp1 0 kk n = C ((kk : ℚ) / 2) := by unfold Lp1; simp
    rw [h0, ← C_pow, natDegree_C]; exact dd_pos 0
  | succ m =>
    have h1 : ((Lp1 (m + 1) kk n) ^ 2).natDegree ≤ 2 * (Lp1 (m + 1) kk n).natDegree := natDegree_pow_le
    have h2 := Lp1_natDeg_le (m + 1) kk n
    have h3 := two_mul_pow3_lt_dd (m + 1) (Nat.succ_pos m)
    omega

theorem L2sq_natDeg_lt (k : ℕ) (n : Fin k → ℤ) :
    ((Lp2 k n) ^ 2).natDegree < dd k := by
  cases k with
  | zero =>
    have h0 : (Lp2 0 n) ^ 2 = C 1 := by unfold Lp2; simp
    rw [h0, natDegree_C]; exact dd_pos 0
  | succ m =>
    have h1 : ((Lp2 (m + 1) n) ^ 2).natDegree ≤ 2 * (Lp2 (m + 1) n).natDegree := natDegree_pow_le
    have h2 := Lp2_natDeg_le (m + 1) n
    have h3 := two_mul_pow3_lt_dd (m + 1) (Nat.succ_pos m)
    omega

theorem Lp1_coeff0 (k : ℕ) (kk : ℤ) (n : Fin k → ℤ) :
    (Lp1 k kk n).coeff 0 = (kk : ℚ) / 2 := by
  unfold Lp1
  rw [coeff_add, coeff_C_zero, coeff_finset_sum]
  have hsum : ∑ i : Fin k, (C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ))).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h => absurd h (by positivity : (0 : ℕ) ≠ 3 ^ (i : ℕ))
  rw [hsum, add_zero]

/-! ## Base-3 exponent uniqueness -/

theorem pow3_pos (a : ℕ) : 0 < 3 ^ a := by positivity

theorem pow3_ne_add_pow3 (a b c : ℕ) : 3 ^ a + 3 ^ b ≠ 3 ^ c := by
  intro h
  wlog hab : a ≤ b generalizing a b
  · exact this b a (by omega) (by omega)
  have hac : a < c := by
    have hgt : 3 ^ a < 3 ^ c := by have := pow3_pos b; omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hgt
  have hmul : 3 ^ a * (1 + 3 ^ (b - a)) = 3 ^ c := by
    rw [mul_add, mul_one, ← pow_add, show a + (b - a) = b by omega]; exact h
  have hd3 : 3 ∣ 1 + 3 ^ (b - a) := by
    have hdiv : 3 ^ a * 3 ∣ 3 ^ a * (1 + 3 ^ (b - a)) := by
      rw [hmul, ← pow_succ]; exact Nat.pow_dvd_pow 3 (by omega)
    exact (mul_dvd_mul_iff_left (pow3_pos a).ne').mp hdiv
  by_cases heq : b = a
  · rw [heq, Nat.sub_self, pow_zero] at hd3; norm_num at hd3
  · have h3b : 3 ∣ 3 ^ (b - a) := dvd_pow_self 3 (by omega)
    have := (Nat.dvd_add_left h3b).mp hd3; norm_num at this

theorem pow3_add_eq_two_mul_iff (a b c : ℕ) :
    3 ^ a + 3 ^ b = 2 * 3 ^ c ↔ a = c ∧ b = c := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      have hp : 3 ^ a = 3 ^ c := by omega
      have := Nat.pow_right_injective (by decide : 2 ≤ 3) hp
      exact ⟨this, this⟩
    · exfalso
      wlog hlt : a < b generalizing a b
      · exact this b a (by omega) (Ne.symm hab) (by omega)
      have h1 : 3 ^ a * (1 + 3 ^ (b - a)) = 2 * 3 ^ c := by
        rw [mul_add, mul_one, ← pow_add, show a + (b - a) = b by omega]; exact h
      have h3b : 3 ∣ 3 ^ (b - a) := dvd_pow_self 3 (by omega)
      have hcop : ¬ 3 ∣ (1 + 3 ^ (b - a)) := fun hd => by
        have := (Nat.dvd_add_left h3b).mp hd; norm_num at this
      have hca : c ≤ a := by
        by_contra hgt
        have hd3 : 3 ∣ 1 + 3 ^ (b - a) := by
          have hd : 3 ^ a * 3 ∣ 2 * 3 ^ c := by
            rw [← pow_succ]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) 2
          rw [← h1] at hd
          exact (mul_dvd_mul_iff_left (pow3_pos a).ne').mp hd
        exact hcop hd3
      have hle1 : 3 ^ c ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hca
      have hlt1 : 3 ^ a < 3 ^ b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr hlt
      omega
  · rintro ⟨rfl, rfl⟩; omega

theorem pow3_add_eq_add_iff (a b i j : ℕ) (hij : i < j) :
    3 ^ a + 3 ^ b = 3 ^ i + 3 ^ j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro h
    wlog hab : a ≤ b generalizing a b
    · have := this b a (by omega) (by omega); tauto
    have hai : a = i := by
      rcases lt_trichotomy a i with hlt | heq | hgt
      · exfalso
        have hd : 3 ^ a * 3 ∣ 3 ^ i + 3 ^ j := by
          rw [← pow_succ]; exact dvd_add (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
        rw [← h] at hd
        have h1 : 3 ^ a * (1 + 3 ^ (b - a)) = 3 ^ a + 3 ^ b := by
          rw [mul_add, mul_one, ← pow_add, show a + (b - a) = b by omega]
        rw [← h1] at hd
        have hd3 := (mul_dvd_mul_iff_left (pow3_pos a).ne').mp hd
        by_cases hba : b = a
        · rw [hba, Nat.sub_self, pow_zero] at hd3; norm_num at hd3
        · have h3b : 3 ∣ 3 ^ (b - a) := dvd_pow_self 3 (by omega)
          have := (Nat.dvd_add_left h3b).mp hd3; norm_num at this
      · exact heq
      · exfalso
        have hd : 3 ^ i * 3 ∣ 3 ^ a + 3 ^ b := by
          rw [← pow_succ]; exact dvd_add (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
        rw [h] at hd
        have h1 : 3 ^ i * (1 + 3 ^ (j - i)) = 3 ^ i + 3 ^ j := by
          rw [mul_add, mul_one, ← pow_add, show i + (j - i) = j by omega]
        rw [← h1] at hd
        have hd3 := (mul_dvd_mul_iff_left (pow3_pos i).ne').mp hd
        have h3j : 3 ∣ 3 ^ (j - i) := dvd_pow_self 3 (by omega)
        have := (Nat.dvd_add_left h3j).mp hd3; norm_num at this
    subst hai
    have hb : b = j := Nat.pow_right_injective (by decide : 2 ≤ 3) (add_left_cancel h)
    exact Or.inl ⟨rfl, hb⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- General formula for `(C c + sum_i C (f i) * X^(3^i))^2` coeff at `d`. -/
theorem sq_sum_pow3_coeff (k : ℕ) (c : ℚ) (f : Fin k → ℚ) (d : ℕ) :
    ((C c + ∑ i : Fin k, C (f i) * X ^ (3 ^ (i : ℕ))) ^ 2).coeff d =
      (if d = 0 then c ^ 2 else 0) +
      (∑ i : Fin k, if d = 3 ^ (i : ℕ) then 2 * c * f i else 0) +
      (∑ a : Fin k, ∑ b : Fin k, if d = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then f a * f b else 0) := by
  set S : ℚ[X] := ∑ i : Fin k, C (f i) * X ^ (3 ^ (i : ℕ))
  have hsq : (C c + S) ^ 2 = C (c ^ 2) + C (2 * c) * S + S * S := by
    rw [C_pow, C_mul, map_ofNat]; ring
  rw [hsq, coeff_add, coeff_add, coeff_C, coeff_C_mul]
  congr 1
  · congr 1
    simp only [S, coeff_finset_sum, coeff_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  · have hSS : S * S = ∑ a : Fin k, ∑ b : Fin k,
        C (f a * f b) * X ^ (3 ^ (a : ℕ) + 3 ^ (b : ℕ)) := by
      simp only [S, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [C_mul, pow_add]; ring
    rw [hSS, coeff_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul_X_pow]

theorem L1sq_c0 (k : ℕ) (n : Fin k → ℤ) : ((Lp1 k (-1) n) ^ 2).coeff 0 = 1 / 4 := by
  have h : Lp1 k (-1) n = C (-1 / 2 : ℚ) + ∑ i : Fin k, C (2 * (n i : ℚ)) * X ^ (3 ^ (i : ℕ)) := by
    unfold Lp1; norm_num
  rw [h, sq_sum_pow3_coeff]
  have h1 : ∑ i : Fin k, (if (0 : ℕ) = 3 ^ (i : ℕ) then 2 * (-1 / 2 : ℚ) * (2 * (n i : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun heq => absurd heq (pow3_pos i).ne
  have h2 : ∑ a : Fin k, ∑ b : Fin k,
      (if (0 : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      ite_eq_right_iff.mpr fun heq => by have := pow3_pos a; have := pow3_pos b; omega
  rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc), h1, h2]; norm_num

theorem L1sq_c1 (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    ((Lp1 k (-1) n) ^ 2).coeff (3 ^ (i : ℕ)) = -2 * (n i : ℚ) := by
  have h : Lp1 k (-1) n = C (-1 / 2 : ℚ) + ∑ j : Fin k, C (2 * (n j : ℚ)) * X ^ (3 ^ (j : ℕ)) := by
    unfold Lp1; norm_num
  rw [h, sq_sum_pow3_coeff]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq (pow3_pos i).ne'), zero_add]
  have h1 : (∑ j : Fin k, if 3 ^ (i : ℕ) = 3 ^ (j : ℕ) then 2 * (-1 / 2 : ℚ) * (2 * (n j : ℚ)) else 0) =
      -2 * (n i : ℚ) := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc)]; ring
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun heq => absurd (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) heq).symm) hj
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have h2 : ∑ a : Fin k, ∑ b : Fin k,
      (if 3 ^ (i : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      ite_eq_right_iff.mpr fun heq => absurd heq.symm (pow3_ne_add_pow3 a b i)
  rw [h1, h2, add_zero]

theorem L1sq_c2 (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    ((Lp1 k (-1) n) ^ 2).coeff (2 * 3 ^ (i : ℕ)) = 4 * (n i : ℚ) ^ 2 := by
  have h : Lp1 k (-1) n = C (-1 / 2 : ℚ) + ∑ j : Fin k, C (2 * (n j : ℚ)) * X ^ (3 ^ (j : ℕ)) := by
    unfold Lp1; norm_num
  rw [h, sq_sum_pow3_coeff]
  rw [ite_eq_right_iff.mpr (fun heq => by have := pow3_pos i; omega), zero_add]
  have h1 : (∑ j : Fin k, if 2 * 3 ^ (i : ℕ) = 3 ^ (j : ℕ) then 2 * (-1 / 2 : ℚ) * (2 * (n j : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr fun heq => by
      have := pow3_ne_add_pow3 i i j; omega
  have h2 : (∑ a : Fin k, ∑ b : Fin k,
      if 2 * 3 ^ (i : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) =
      4 * (n i : ℚ) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [ite_eq_left_iff.mpr (fun hc => absurd (by omega) hc)]; ring
      · intro b _ hb
        exact ite_eq_right_iff.mpr fun heq => absurd (Fin.ext ((pow3_add_eq_two_mul_iff i b i).mp heq.symm).2) hb
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun heq =>
        absurd (Fin.ext ((pow3_add_eq_two_mul_iff a b i).mp heq.symm).1) ha
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [h1, h2, zero_add]

theorem L1sq_cross (k : ℕ) (n : Fin k → ℤ) {i j : Fin k} (hij : i < j) :
    ((Lp1 k (-1) n) ^ 2).coeff (3 ^ (i : ℕ) + 3 ^ (j : ℕ)) = 8 * (n i : ℚ) * (n j : ℚ) := by
  have h : Lp1 k (-1) n = C (-1 / 2 : ℚ) + ∑ l : Fin k, C (2 * (n l : ℚ)) * X ^ (3 ^ (l : ℕ)) := by
    unfold Lp1; norm_num
  rw [h, sq_sum_pow3_coeff]
  rw [ite_eq_right_iff.mpr (fun heq => by have := pow3_pos i; have := pow3_pos j; omega), zero_add]
  have h1 : (∑ l : Fin k, if 3 ^ (i : ℕ) + 3 ^ (j : ℕ) = 3 ^ (l : ℕ) then 2 * (-1 / 2 : ℚ) * (2 * (n l : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => ite_eq_right_iff.mpr fun heq => absurd heq (pow3_ne_add_pow3 i j l)
  have hne : i ≠ j := ne_of_lt hij
  have h2 : (∑ a : Fin k, ∑ b : Fin k,
      if 3 ^ (i : ℕ) + 3 ^ (j : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) =
      8 * (n i : ℚ) * (n j : ℚ) := by
    have houter : ∀ a : Fin k, a ≠ i → a ≠ j →
        (∑ b : Fin k, if 3 ^ (i : ℕ) + 3 ^ (j : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ)
          then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) = 0 := fun a hai haj =>
      Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun heq => by
        rcases (pow3_add_eq_add_iff a b i j hij).mp heq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hai (Fin.ext h1))
        · exact False.elim (haj (Fin.ext h1))
    have hti : (∑ b : Fin k, if 3 ^ (i : ℕ) + 3 ^ (j : ℕ) = 3 ^ (i : ℕ) + 3 ^ (b : ℕ)
        then (2 * (n i : ℚ)) * (2 * (n b : ℚ)) else 0) = 4 * (n i : ℚ) * (n j : ℚ) := by
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc)]; ring
      · intro b _ hbj
        exact ite_eq_right_iff.mpr fun heq =>
          absurd (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) (by omega : 3 ^ (j : ℕ) = 3 ^ (b : ℕ))).symm) hbj
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have htj : (∑ b : Fin k, if 3 ^ (i : ℕ) + 3 ^ (j : ℕ) = 3 ^ (j : ℕ) + 3 ^ (b : ℕ)
        then (2 * (n j : ℚ)) * (2 * (n b : ℚ)) else 0) = 4 * (n j : ℚ) * (n i : ℚ) := by
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left_iff.mpr (fun hc => absurd (add_comm _ _) hc)]; ring
      · intro b _ hbi
        exact ite_eq_right_iff.mpr fun heq =>
          absurd (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) (by omega : 3 ^ (i : ℕ) = 3 ^ (b : ℕ))).symm) hbi
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hti]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, htj]
    have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
        (∑ b : Fin k, if 3 ^ (i : ℕ) + 3 ^ (j : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ)
          then (2 * (n a : ℚ)) * (2 * (n b : ℚ)) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha =>
        houter a (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
    rw [hrest, add_zero]; ring
  rw [h1, h2, zero_add]

theorem L2sq_c0 (k : ℕ) (n : Fin k → ℤ) : ((Lp2 k n) ^ 2).coeff 0 = 1 := by
  unfold Lp2
  rw [sq_sum_pow3_coeff]
  have h1 : ∑ i : Fin k, (if (0 : ℕ) = 3 ^ (i : ℕ) then 2 * (-1 : ℚ) * (-2 * (n i : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun heq => absurd heq (pow3_pos i).ne
  have h2 : ∑ a : Fin k, ∑ b : Fin k,
      (if (0 : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then (-2 * (n a : ℚ)) * (-2 * (n b : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      ite_eq_right_iff.mpr fun heq => by have := pow3_pos a; have := pow3_pos b; omega
  rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc), h1, h2]; norm_num

theorem L2sq_c1 (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    ((Lp2 k n) ^ 2).coeff (3 ^ (i : ℕ)) = 4 * (n i : ℚ) := by
  unfold Lp2
  rw [sq_sum_pow3_coeff]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq (pow3_pos i).ne'), zero_add]
  have h1 : (∑ j : Fin k, if 3 ^ (i : ℕ) = 3 ^ (j : ℕ) then 2 * (-1 : ℚ) * (-2 * (n j : ℚ)) else 0) =
      4 * (n i : ℚ) := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left_iff.mpr (fun hc => absurd rfl hc)]; ring
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun heq => absurd (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) heq).symm) hj
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have h2 : ∑ a : Fin k, ∑ b : Fin k,
      (if 3 ^ (i : ℕ) = 3 ^ (a : ℕ) + 3 ^ (b : ℕ) then (-2 * (n a : ℚ)) * (-2 * (n b : ℚ)) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      ite_eq_right_iff.mpr fun heq => absurd heq.symm (pow3_ne_add_pow3 a b i)
  rw [h1, h2, add_zero]

end
end SCF
