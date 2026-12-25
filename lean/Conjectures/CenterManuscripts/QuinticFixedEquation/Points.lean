import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Expand

/-! The points attached to the parameters U_n = 2 G^-1 prod F_i^(n_i), and the curve predicate. -/

open Polynomial

namespace QFE
noncomputable section

/-- the curve predicate of the statement, with e = 0 -/
def qq (x y : RatFunc ℚ) : Prop :=
  let U : Polynomial (RatFunc ℚ) := Polynomial.X
  Polynomial.resultant ((U - 1) ^ 3 * (U - 2) ^ 2 - Polynomial.C (14 + 17 * y) * U)
    ((U - 1) ^ 2 * (U - 2) * (1 + Polynomial.C (17 * ((0 : ℕ) : RatFunc ℚ)) * (U - 1)) -
      Polynomial.C (7 + 17 * x) * U) = 0

theorem qq_of_root (x y r : RatFunc ℚ) (hx : r * (7 + 17 * x) = (r - 1) ^ 2 * (r - 2))
    (hy : r * (14 + 17 * y) = (r - 1) ^ 3 * (r - 2) ^ 2) : qq x y := by
  unfold qq
  rw [resultant_eq_zero_iff]
  refine ⟨Or.inl ?_, ?_⟩
  · intro hf
    have := congrArg (eval 0) hf
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero, eval_ofNat] at this
    norm_num at this
  · rintro ⟨a, b, hab⟩
    have := congrArg (eval r) hab
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_one] at this
    have h1 : (r - 1) ^ 3 * (r - 2) ^ 2 - (14 + 17 * y) * r = 0 := by linear_combination -hy
    have h2 : (r - 1) ^ 2 * (r - 2) - (7 + 17 * x) * r = 0 := by linear_combination -hx
    rw [h1, h2, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this

abbrev io (k : ℕ) : BB k →+* RatFunc ℚ := iota (FA k) (FA_ne k)

theorem io_inj (k : ℕ) : Function.Injective (io k) := iota_inj (FA k) (FA_ne k)

/-- the polynomials over B -/
def fB (k : ℕ) (y : BB k) : (BB k)[X] := (X - 1) ^ 3 * (X - 2) ^ 2 - C (14 + 17 * y) * X

def gB (k : ℕ) (x : BB k) : (BB k)[X] :=
  (X - 1) ^ 2 * (X - 2) * (1 + C (17 * ((0 : ℕ) : BB k)) * (X - 1)) - C (7 + 17 * x) * X

theorem qq_res (k : ℕ) (x y : BB k) (h : qq (io k x) (io k y)) :
    Polynomial.resultant (fB k y) (gB k x) = 0 := by
  unfold qq at h
  have hf : ((X - 1) ^ 3 * (X - 2) ^ 2 - C (14 + 17 * io k y) * X : (RatFunc ℚ)[X]) =
      (fB k y).map (io k) := by
    simp [fB, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat (io k)]
  have hg : ((X - 1) ^ 2 * (X - 2) * (1 + C (17 * ((0 : ℕ) : RatFunc ℚ)) * (X - 1)) -
      C (7 + 17 * io k x) * X : (RatFunc ℚ)[X]) = (gB k x).map (io k) := by
    simp [gB, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat (io k)]
  simp only [] at h
  rw [hf, hg, natDegree_map_eq_of_injective (io_inj k), natDegree_map_eq_of_injective (io_inj k),
    resultant_map_map] at h
  exact (io_inj k) (h.trans (map_zero _).symm)

/-! the parameters -/

def vU (k : ℕ) (n : Fin k → ℤ) : (BB k)ˣ := gU k * ∏ i, fU k i ^ (-(n i))

theorem vU_inv (k : ℕ) (n : Fin k → ℤ) : (vU k n)⁻¹ = gU k ^ (-1 : ℤ) * ∏ i, fU k i ^ n i := by
  rw [vU, mul_inv, ← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem vU_cong (k : ℕ) (n : Fin k → ℤ) : ∃ z : BB k, (vU k n : BB k) = 12 + 17 * z := by
  have e : (vU k n : BB k) =
      ((1 : ℤ) : BB k) * 2 ^ 0 * ((gU k ^ (1 : ℤ) * ∏ i, fU k i ^ (-(n i)) : (BB k)ˣ) : BB k) := by
    simp [vU]
  have h : red k ((vU k n : BB k) - 12) = 0 := by
    rw [map_sub, e, red_unit]
    simp
    rw [map_ofNat (red k) 12, map_ofNat RatFunc.C 12, sub_self]
  obtain ⟨z, hz⟩ := CuspReduction.ker (FA k) 17 (FA_prim k) _ h
  refine ⟨z, ?_⟩
  rw [← sub_eq_iff_eq_add', hz]
  norm_num

def zz (k : ℕ) (n : Fin k → ℤ) : BB k := (vU_cong k n).choose

theorem zz_spec (k : ℕ) (n : Fin k → ℤ) : (vU k n : BB k) = 12 + 17 * zz k n :=
  (vU_cong k n).choose_spec

def Un (k : ℕ) (n : Fin k → ℤ) : BB k := 2 * (((vU k n)⁻¹ : (BB k)ˣ) : BB k)

def wn (k : ℕ) (n : Fin k → ℤ) : BB k := -(2 + 3 * zz k n) * (((vU k n)⁻¹ : (BB k)ˣ) : BB k)

def xP {R : Type} [CommRing R] (w z : R) : R :=
  -289 * w ^ 2 * z - 187 * w ^ 2 - 68 * w * z - 44 * w - 4 * z - 3

def yP {R : Type} [CommRing R] (w z : R) : R :=
  -83521 * w ^ 4 * z - 54043 * w ^ 4 - 34391 * w ^ 3 * z - 22253 * w ^ 3 - 5202 * w ^ 2 * z -
    3366 * w ^ 2 - 340 * w * z - 220 * w - 8 * z - 6

def Xn (k : ℕ) (n : Fin k → ℤ) : BB k := xP (wn k n) (zz k n)

def Yn (k : ℕ) (n : Fin k → ℤ) : BB k := yP (wn k n) (zz k n)

theorem vU_mul (k : ℕ) (n : Fin k → ℤ) :
    (vU k n : BB k) * (((vU k n)⁻¹ : (BB k)ˣ) : BB k) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem Un_eq (k : ℕ) (n : Fin k → ℤ) : Un k n = 3 + 17 * wn k n := by
  unfold Un wn
  linear_combination (-3 * (((vU k n)⁻¹ : (BB k)ˣ) : BB k)) * zz_spec k n + 3 * vU_mul k n

theorem Un_half (k : ℕ) (n : Fin k → ℤ) : Un k n * (1 - (vU k n : BB k)) = Un k n - 2 := by
  unfold Un
  linear_combination (-2) * vU_mul k n

theorem Un_x (k : ℕ) (n : Fin k → ℤ) :
    Un k n * (7 + 17 * Xn k n) = (Un k n - 1) ^ 2 * (Un k n - 2) := by
  have h1 : 7 + 17 * Xn k n = (Un k n - 1) ^ 2 * (1 - (vU k n : BB k)) := by
    rw [Un_eq, zz_spec, Xn, xP]; ring
  rw [h1]
  linear_combination (Un k n - 1) ^ 2 * Un_half k n

theorem Un_y (k : ℕ) (n : Fin k → ℤ) :
    Un k n * (14 + 17 * Yn k n) = (Un k n - 1) ^ 3 * (Un k n - 2) ^ 2 := by
  have h1 : 14 + 17 * Yn k n = (Un k n - 1) ^ 3 * (Un k n - 2) * (1 - (vU k n : BB k)) := by
    rw [Un_eq, zz_spec, Yn, yP]; ring
  rw [h1]
  linear_combination (Un k n - 1) ^ 3 * (Un k n - 2) * Un_half k n

theorem Un_form (k : ℕ) (n : Fin k → ℤ) :
    Un k n = ((1 : ℤ) : BB k) * 2 ^ 1 * ((gU k ^ (-1 : ℤ) * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) := by
  rw [Un, vU_inv]; simp

theorem qq_pt (k : ℕ) (n : Fin k → ℤ) : qq (io k (Xn k n)) (io k (Yn k n)) := by
  apply qq_of_root _ _ (io k (Un k n))
  · have := congrArg (io k) (Un_x k n)
    simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using this
  · have := congrArg (io k) (Un_y k n)
    simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using this

end
end QFE
