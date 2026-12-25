import Mathlib
import Conjectures.CenterManuscripts.CuspSquareCoefficients
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Ring

/-! Coefficients of L and L^2, and the functional lamL on L^2. -/

open Polynomial NumberField

namespace COF
noncomputable section

/-- the integer polynomial L in the variable T -/
def LZ (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : ℤ[X] :=
  Polynomial.C k + ∑ i : Fin (m + 1), Polynomial.monomial (3 ^ i.val) (4 * n i)

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

theorem LL_eq (k : ℤ) (n : Fin (m + 1) → ℤ) :
    LL K m k n = ((LZ m k n).map (Int.castRingHom K)).comp (C 219 * X) := by
  simp only [LL, LZ, TK, Polynomial.map_add, Polynomial.map_sum,
    Polynomial.map_monomial, add_comp, sum_comp, monomial_comp, eq_intCast]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    have hC : (C 219 : K[X]) = 219 := map_ofNat C 219
    simp [mul_pow, hC]

theorem LL_sq_coeff (k : ℤ) (n : Fin (m + 1) → ℤ) (j : ℕ) :
    (LL K m k n ^ 2).coeff j = ((LZ m k n ^ 2).coeff j : K) * 219 ^ j := by
  rw [LL_eq, ← pow_comp, ← Polynomial.map_pow, comp_C_mul_X_coeff, coeff_map]; rfl

theorem LL_coeff (k : ℤ) (n : Fin (m + 1) → ℤ) (j : ℕ) :
    (LL K m k n).coeff j = ((LZ m k n).coeff j : K) * 219 ^ j := by
  rw [LL_eq, comp_C_mul_X_coeff, coeff_map]; rfl

theorem three_pow_inj {i j : Fin (m + 1)} (h : 3 ^ i.val = 3 ^ j.val) : i = j :=
  Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h)

theorem LZ_coeff_zero (k : ℤ) (n : Fin (m + 1) → ℤ) : (LZ m k n).coeff 0 = k := by
  simp only [LZ, coeff_add, coeff_C_zero, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [if_neg]; exact (pow_pos (by norm_num : (0:ℕ) < 3) _).ne'

theorem LZ_coeff_pow (k : ℤ) (n : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (LZ m k n).coeff (3 ^ i.val) = 4 * n i := by
  simp only [LZ, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [if_neg (pow_pos (by norm_num : (0:ℕ) < 3) _).ne', zero_add, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [if_neg]; intro h; exact hj (three_pow_inj m h)
  · simp

theorem LL_eq_zero (k : ℤ) (n : Fin (m + 1) → ℤ) (h : LL K m k n = 0) : k = 0 ∧ ∀ i, n i = 0 := by
  constructor
  · have := congrArg (fun p => p.coeff 0) h
    simp only [LL_coeff, LZ_coeff_zero, coeff_zero, pow_zero, mul_one] at this
    exact_mod_cast this
  · intro i
    have := congrArg (fun p => p.coeff (3 ^ i.val)) h
    simp only [LL_coeff, LZ_coeff_pow, coeff_zero] at this
    have h2 : ((4 * n i : ℤ) : K) = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ (by norm_num))
    have : 4 * n i = 0 := by exact_mod_cast h2
    omega

theorem LL_inj (k k' : ℤ) (n n' : Fin (m + 1) → ℤ) (h : LL K m k n = LL K m k' n') : n = n' := by
  funext i
  have := congrArg (fun p => p.coeff (3 ^ i.val)) h
  simp only [LL_coeff, LZ_coeff_pow] at this
  have h2 := mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (219 : K) ≠ 0)) this
  have : 4 * n i = 4 * n' i := by exact_mod_cast h2
  omega

theorem LL_natDegree (k : ℤ) (n : Fin (m + 1) → ℤ) : (LL K m k n ^ 2).natDegree < dd m := by
  have hL : (LL K m k n).natDegree ≤ 3 ^ m := by
    rw [LL, TK]
    apply natDegree_add_le_of_degree_le
    · simp
    · have hT : (219 * X : K[X]).natDegree ≤ 1 := by compute_degree!
      apply natDegree_sum_le_of_forall_le
      intro i _
      calc (C (4 * (n i : K)) * (219 * X : K[X]) ^ (3 ^ i.val)).natDegree
          ≤ ((219 * X : K[X]) ^ (3 ^ i.val)).natDegree := natDegree_C_mul_le _ _
        _ ≤ 3 ^ i.val * (219 * X : K[X]).natDegree := natDegree_pow_le
        _ ≤ 3 ^ i.val * 1 := Nat.mul_le_mul_left _ hT
        _ ≤ 3 ^ m := by
          rw [mul_one]; exact Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp i.isLt)
  have := dd_gt m
  calc (LL K m k n ^ 2).natDegree ≤ 2 * (LL K m k n).natDegree := natDegree_pow_le
    _ ≤ 2 * 3 ^ m := Nat.mul_le_mul_left _ hL
    _ < dd m := this

/-! The quadratic coefficients. -/

theorem sq_coeffs (n : Fin (m + 1) → ℤ) :
    (LZ m 1 n ^ 2).coeff 0 = 1 ∧
      (∀ i, (LZ m 1 n ^ 2).coeff (3 ^ i.val) = 8 * n i ∧
        (LZ m 1 n ^ 2).coeff (2 * 3 ^ i.val) = 16 * n i ^ 2) ∧
      ∀ i j, i < j → (LZ m 1 n ^ 2).coeff (3 ^ i.val + 3 ^ j.val) = 32 * n i * n j := by
  have h := Conjectures.CenterManuscripts.CuspSquareCoefficients (m + 1) 1 n
  simp only at h
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by rw [LZ, h0]; norm_num, fun i => ?_, h2⟩
  obtain ⟨a, b⟩ := h1 i
  exact ⟨by rw [LZ, a]; ring, b⟩

theorem sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (i : ι) (hi : f i = 1)
    (hs : ∑ j, f j = 1) : ∀ j, j ≠ i → f j = 0 := by
  intro j hj
  have := Finset.add_le_sum (f := f) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  omega

theorem csig_val (n : Fin (m + 1) → ℤ) (σ : Fin (m + 1) →₀ ℕ) (hσ : ∑ i, σ i ≤ 2) :
    (LZ m 1 n ^ 2).coeff (ex m σ) = csig m σ * ∏ i, n i ^ σ i := by
  classical
  obtain ⟨c0, c1, c2⟩ := sq_coeffs m n
  by_cases h0 : ∑ i, σ i = 0
  · have hz : ∀ i, σ i = 0 := fun i => (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    have : ex m σ = 0 := by simp [ex, hz]
    rw [this, c0, csig, if_pos h0]; simp [hz]
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ 0 := by
    by_contra hc; push_neg at hc; exact h0 (Finset.sum_eq_zero fun i _ => hc i)
  have hle : σ i ≤ ∑ j, σ j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  by_cases h1 : ∑ j, σ j = 1
  · have hi1 : σ i = 1 := by omega
    have hz := sum_single (fun j => σ j) i hi1 h1
    have hex : ex m σ = 3 ^ i.val := by
      rw [ex, Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp), hi1,
        one_mul]
    have hp : ∏ j, n j ^ σ j = n i := by
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [hz j hj, pow_zero]) (by simp), hi1, pow_one]
    rw [hex, (c1 i).1, csig, if_neg h0, if_pos h1, hp]
    all_goals (push_cast; ring)
  have h2 : ∑ j, σ j = 2 := by omega
  by_cases hi2 : σ i = 2
  · have hz : ∀ j, j ≠ i → σ j = 0 := by
      intro j hj
      have := Finset.add_le_sum (f := fun j => σ j) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
      omega
    have hex : ex m σ = 2 * 3 ^ i.val := by
      rw [ex, Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp), hi2]
    have hp : ∏ j, n j ^ σ j = n i ^ 2 := by
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [hz j hj, pow_zero]) (by simp), hi2]
    rw [hex, (c1 i).2, csig, if_neg h0, if_neg h1, if_pos ⟨i, hi2⟩, hp]
    all_goals (push_cast; ring)
  · have hi1 : σ i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, σ j = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2; omega
    obtain ⟨j, hj, hj0⟩ : ∃ j ∈ Finset.univ.erase i, σ j ≠ 0 := by
      by_contra hc; push_neg at hc; rw [Finset.sum_eq_zero hc] at hrest; exact absurd hrest (by norm_num)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjle : σ j ≤ ∑ l ∈ Finset.univ.erase i, σ l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
    have hj1 : σ j = 1 := by omega
    have hz : ∀ l, l ≠ i → l ≠ j → σ l = 0 := by
      intro l hli hlj
      have := Finset.add_le_sum (f := fun l => σ l) (s := Finset.univ.erase i)
        (fun _ _ => Nat.zero_le _) hj (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩) hlj.symm
      omega
    have hsplit : ∀ (f : Fin (m + 1) → ℕ), (∀ l, σ l = 0 → f l = 0) →
        ∑ l, f l = f i + f j := by
      intro f hf
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj, Finset.sum_eq_zero]
      · ring
      · intro l hl
        have h1' := Finset.ne_of_mem_erase hl
        have h2' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        exact hf l (hz l h2' h1')
    have hex : ex m σ = 3 ^ i.val + 3 ^ j.val := by
      rw [ex, hsplit (fun l => σ l * 3 ^ l.val) (fun l hl => by simp [hl]), hi1, hj1]; ring
    have hp : ∏ l, n l ^ σ l = n i * n j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj,
        Finset.prod_eq_one, hi1, hj1]
      · ring
      · intro l hl
        have h1' := Finset.ne_of_mem_erase hl
        have h2' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        rw [hz l h2' h1', pow_zero]
    have hno : ¬ ∃ l, σ l = 2 := by
      rintro ⟨l, hl⟩
      by_cases hli : l = i
      · rw [hli] at hl; omega
      by_cases hlj : l = j
      · rw [hlj] at hl; omega
      rw [hz l hli hlj] at hl; omega
    rw [hex, csig, if_neg h0, if_neg h1, if_neg hno, hp]
    rcases lt_or_gt_of_ne hji.symm with hlt | hlt
    · rw [c2 i j hlt]; push_cast; ring
    · rw [add_comm, c2 j i hlt]; push_cast; ring

theorem csig_ne (σ : Fin (m + 1) →₀ ℕ) : (csig m σ : K) ≠ 0 := by
  unfold csig; split_ifs <;> norm_num

/-- the functional on L^2 computes the value of h at n -/
theorem lam_sq (h : MvPolynomial (Fin (m + 1)) ℤ) (hh : h.totalDegree ≤ 2) (n : Fin (m + 1) → ℤ) :
    lamL K m h (LL K m 1 n ^ 2) = (MvPolynomial.eval n h : K) := by
  rw [lamL_apply, MvPolynomial.eval_eq', Int.cast_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hdeg : ∑ i, σ i ≤ 2 := by
    have := MvPolynomial.le_totalDegree hσ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  rw [LL_sq_coeff, csig_val m n σ hdeg]
  have h1 := csig_ne K m σ
  have h2 : (219 : K) ^ ex m σ ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp

end
end COF
