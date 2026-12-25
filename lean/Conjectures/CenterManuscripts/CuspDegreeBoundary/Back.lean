import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Forward
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Congr

/-! Coefficients of L, injectivity of n to UU m 1 n, the 2- and 3-adic exponent count,
and the residue checks mod 73. -/

open Polynomial

namespace CDB
noncomputable section

variable (m : ℕ)

theorem LL_coeff0 (k : ℤ) (n : Fin (m + 1) → ℤ) : (LL m k n).coeff 0 = k := by
  rw [LL, coeff_add, coeff_C, if_pos rfl, finsetSum_coeff]
  rw [Finset.sum_eq_zero]
  · ring
  · intro j _
    rw [coeff_monomial, Finsupp.single_apply, if_neg (pow_ne_zero _ (by norm_num))]

theorem LL_coeff (k : ℤ) (n : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (LL m k n).coeff (3 ^ i.val) = 4 * n i := by
  rw [LL, coeff_add, coeff_C, if_neg (pow_ne_zero _ (by norm_num)), zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [coeff_monomial, Finsupp.single_apply, if_pos rfl]
  · intro j _ hj
    rw [coeff_monomial, Finsupp.single_apply, if_neg]
    intro h
    exact hj (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h))
  · simp

theorem LQ_inj (k k' : ℤ) (n n' : Fin (m + 1) → ℤ) (h : LQ m k n = LQ m k' n') :
    k = k' ∧ n = n' := by
  have h' : LL m k n = LL m k' n' := map_injective _ Int.cast_injective h
  refine ⟨?_, ?_⟩
  · have := congrArg (fun p => p.coeff 0) h'
    simpa [LL_coeff0] using this
  · funext i
    have := congrArg (fun p => p.coeff (3 ^ i.val)) h'
    simp only [LL_coeff] at this
    omega

theorem LQ_zero (k : ℤ) (n : Fin (m + 1) → ℤ) (h : LQ m k n = 0) : k = 0 ∧ n = fun _ => 0 := by
  have h0 : LQ m 0 (fun _ => 0) = 0 := by simp [LQ, LL]
  exact LQ_inj m k 0 n _ (h.trans h0.symm)

theorem mk2C (a : ℚ) : mk2 m (C a) = algebraMap ℚ (Q2 m) a := rfl

theorem mk2J : mk2 m (JT m) = jj2 m := rfl

theorem digits2' (γ : ℚ) (v q : ℚ[X]) (hv : v.natDegree < dd m)
    (h : mk2 m (C γ + JT m * v + JT m ^ 2 * q) = 0) : γ = 0 ∧ v = 0 := by
  apply digits2 m γ v hv
  rw [map_add, (mk2_eq_zero m _).mpr (dvd_mul_right _ _), add_zero] at h
  exact h

theorem phi2_eq (z : BB m) : phi2 m z = pr m (phi3 m z) := rfl

theorem phi2_good (γ : ℚ) (w : ℚ[X]) (z : BB m)
    (h : phi3 m z = algebraMap ℚ (Q3 m) γ + jj3 m ^ 2 * mk3 m w) :
    phi2 m z = algebraMap ℚ (Q2 m) γ := by
  rw [phi2_eq, h, map_add, map_mul, map_pow, pr_alg, pr_jj, jj2_sq, zero_mul, add_zero]

theorem phi2_UU' (k : ℤ) (n : Fin (m + 1) → ℤ) : phi2 m (UU m k n : BB m) =
    mk2 m (C ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0)) * (1 + JT m * (C (1 / 2) * LQ m k n))) := by
  rw [phi2_UU]
  simp only [map_mul, map_add, map_one, mk2C, mk2J]

theorem UU_inj (n n' : Fin (m + 1) → ℤ) (h : (UU m 1 n : BB m) = (UU m 1 n' : BB m)) : n = n' := by
  have h2 := congrArg (phi2 m) h
  rw [phi2_UU', phi2_UU', ← sub_eq_zero, ← map_sub] at h2
  set c := (2 : ℚ) ^ (1 : ℤ) * ((3 : ℚ) ^ 12) ^ (n 0)
  set c' := (2 : ℚ) ^ (1 : ℤ) * ((3 : ℚ) ^ 12) ^ (n' 0)
  have hc : c ≠ 0 := by positivity
  have e : C c * (1 + JT m * (C (1 / 2) * LQ m 1 n)) - C c' * (1 + JT m * (C (1 / 2) * LQ m 1 n')) =
      C (c - c') + JT m * (C (c / 2) * LQ m 1 n - C (c' / 2) * LQ m 1 n') + JT m ^ 2 * 0 := by
    rw [show c / 2 = c * (1 / 2) by ring, show c' / 2 = c' * (1 / 2) by ring]
    simp only [C_sub, C_mul]
    ring
  rw [e] at h2
  have hdeg : (C (c / 2) * LQ m 1 n - C (c' / 2) * LQ m 1 n').natDegree < dd m :=
    (natDegree_sub_le _ _).trans_lt (max_lt (LQ_natDeg_lt m 1 n _) (LQ_natDeg_lt m 1 n' _))
  obtain ⟨h1, h3⟩ := digits2' m _ _ _ hdeg h2
  have hcc : c = c' := sub_eq_zero.mp h1
  rw [← hcc, sub_eq_zero] at h3
  have hC : C (c / 2) ≠ 0 := by rw [Ne, C_eq_zero]; exact div_ne_zero hc two_ne_zero
  exact (LQ_inj m 1 1 n n' (mul_left_cancel₀ hC h3)).2

theorem pad (α : ℕ) (k n0 : ℤ) (e : ℕ)
    (h : (2 : ℚ) ^ α * ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ n0) = 2 * 3 ^ (12 * (e + 1))) :
    (α : ℤ) + k = 1 ∧ n0 = e + 1 := by
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    have := padicValRat.of_nat (p := 2) (n := 3)
    simp only [Nat.cast_ofNat] at this
    rw [this]
    norm_num [multiplicity_eq_zero]
  have h2' : padicValRat 3 (2 : ℚ) = 0 := by
    have := padicValRat.of_nat (p := 3) (n := 2)
    simp only [Nat.cast_ofNat] at this
    rw [this]
    norm_num [multiplicity_eq_zero]
  have s2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  have s3 : padicValRat 3 (3 : ℚ) = 1 := by
    have := padicValRat.self (p := 3) (by norm_num)
    simpa using this
  have n2 : (2 : ℚ) ≠ 0 := by norm_num
  have n3 : (3 : ℚ) ≠ 0 := by norm_num
  have A := congrArg (padicValRat 2) h
  have B := congrArg (padicValRat 3) h
  rw [padicValRat.mul (by positivity) (by positivity), padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.zpow, padicValRat.zpow, padicValRat.pow,
    padicValRat.mul n2 (by positivity), padicValRat.pow] at A B
  rw [s2, h3] at A
  rw [h2', s3] at B
  constructor
  · linarith
  · push_cast at B
    linarith

theorem unit151_inv (h151 : IsUnit (151 : ZMod 73)) :
    ((h151.unit ^ (-1 : ℤ) : (ZMod 73)ˣ) : ZMod 73) * 151 = 1 := by
  rw [zpow_neg_one]
  calc _ = ((h151.unit⁻¹ : (ZMod 73)ˣ) : ZMod 73) * (h151.unit : ZMod 73) := by
        rw [IsUnit.unit_spec]
    _ = 1 := Units.inv_mul _

end
end CDB
