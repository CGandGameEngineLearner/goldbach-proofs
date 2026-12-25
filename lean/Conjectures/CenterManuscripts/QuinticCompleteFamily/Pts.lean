import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Good

/-! The curve predicate, and the forward direction: a solution of the quadratic system with
first coordinate e gives a point of A' on the curve with parameter e. -/

open Polynomial

namespace QCF
noncomputable section

/-- the curve predicate of the statement -/
def qq (e : ℕ) (x y : RatFunc ℚ) : Prop :=
  let U : Polynomial (RatFunc ℚ) := Polynomial.X
  Polynomial.resultant ((U - 1) ^ 3 * (U - 2) ^ 2 - Polynomial.C (14 + 17 * y) * U)
    ((U - 1) ^ 2 * (U - 2) * (1 + Polynomial.C (17 * (e : RatFunc ℚ)) * (U - 1)) -
      Polynomial.C (7 + 17 * x) * U) = 0

theorem qq_of_root (e : ℕ) (x y r : RatFunc ℚ)
    (hx : r * (7 + 17 * x) = (r - 1) ^ 2 * (r - 2) * (1 + 17 * (e : RatFunc ℚ) * (r - 1)))
    (hy : r * (14 + 17 * y) = (r - 1) ^ 3 * (r - 2) ^ 2) : qq e x y := by
  unfold qq
  rw [resultant_eq_zero_iff]
  refine ⟨Or.inl ?_, ?_⟩
  · intro hf
    have := congrArg (eval 0) hf
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero, eval_ofNat] at this
    norm_num at this
  · rintro ⟨a, b, hab⟩
    have := congrArg (eval r) hab
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at this
    have h1 : (r - 1) ^ 3 * (r - 2) ^ 2 - (14 + 17 * y) * r = 0 := by linear_combination -hy
    have h2 : (r - 1) ^ 2 * (r - 2) * (1 + 17 * (e : RatFunc ℚ) * (r - 1)) - (7 + 17 * x) * r = 0 := by
      linear_combination -hx
    rw [h1, h2, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this

abbrev io (k : ℕ) : BB k →+* RatFunc ℚ := iota (FA k) (FA_ne k)

theorem io_inj (k : ℕ) : Function.Injective (io k) := iota_inj (FA k) (FA_ne k)

def fB (k : ℕ) (y : BB k) : (BB k)[X] := (X - 1) ^ 3 * (X - 2) ^ 2 - C (14 + 17 * y) * X

def gB (k : ℕ) (e : ℕ) (x : BB k) : (BB k)[X] :=
  (X - 1) ^ 2 * (X - 2) * (1 + C (17 * (e : BB k)) * (X - 1)) - C (7 + 17 * x) * X

theorem qq_res (k e : ℕ) (x y : BB k) (h : qq e (io k x) (io k y)) :
    Polynomial.resultant (fB k y) (gB k e x) = 0 := by
  unfold qq at h
  have hf : ((X - 1) ^ 3 * (X - 2) ^ 2 - C (14 + 17 * io k y) * X : (RatFunc ℚ)[X]) =
      (fB k y).map (io k) := by
    simp [fB, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat (io k)]
  have hg : ((X - 1) ^ 2 * (X - 2) * (1 + C (17 * (e : RatFunc ℚ)) * (X - 1)) -
      C (7 + 17 * io k x) * X : (RatFunc ℚ)[X]) = (gB k e x).map (io k) := by
    simp [gB, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_ofNat (io k)]
  simp only [] at h
  rw [hf, hg, natDegree_map_eq_of_injective (io_inj k), natDegree_map_eq_of_injective (io_inj k),
    resultant_map_map] at h
  exact (io_inj k) (h.trans (map_zero _).symm)

/-! the points -/

theorem uU_cong (k : ℕ) (n : Fin k → ℤ) : ∃ w : BB k, (uU k n : BB k) = 3 + 17 * w := by
  have h : red k ((uU k n : BB k) - 3) = 0 := by
    rw [map_sub, uU_form, red_unit]
    simp
    rw [map_ofNat (red k) 3, map_ofNat RatFunc.C 3, sub_self]
  obtain ⟨w, hw⟩ := CuspReduction.ker (FA k) 17 (FA_prim k) _ h
  refine ⟨w, ?_⟩
  rw [← sub_eq_iff_eq_add', hw]
  norm_num

def ww (k : ℕ) (n : Fin k → ℤ) : BB k := (uU_cong k n).choose

theorem ww_spec (k : ℕ) (n : Fin k → ℤ) : (uU k n : BB k) = 3 + 17 * ww k n :=
  (uU_cong k n).choose_spec

def xP {R : Type} [CommRing R] (w e : R) : R :=
  83521 * e * w ^ 4 + 34391 * e * w ^ 3 + 5202 * e * w ^ 2 + 340 * e * w + 8 * e +
    289 * w ^ 3 + 85 * w ^ 2 + w - 1

def yP {R : Type} [CommRing R] (w : R) : R :=
  83521 * w ^ 5 + 39304 * w ^ 4 + 7225 * w ^ 3 + 646 * w ^ 2 + 14 * w - 2

def Xn (k : ℕ) (n : Fin k → ℤ) (e : ℕ) : BB k :=
  xP (ww k n) (e : BB k) * (((uU k n)⁻¹ : (BB k)ˣ) : BB k)

def Yn (k : ℕ) (n : Fin k → ℤ) : BB k := yP (ww k n) * (((uU k n)⁻¹ : (BB k)ˣ) : BB k)

theorem uU_mul (k : ℕ) (n : Fin k → ℤ) :
    (uU k n : BB k) * (((uU k n)⁻¹ : (BB k)ˣ) : BB k) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem Xn_eq (k : ℕ) (n : Fin k → ℤ) (e : ℕ) :
    (uU k n : BB k) * (7 + 17 * Xn k n e) = ((uU k n : BB k) - 1) ^ 2 * ((uU k n : BB k) - 2) *
      (1 + 17 * (e : BB k) * ((uU k n : BB k) - 1)) := by
  have key : 7 * (uU k n : BB k) + 17 * xP (ww k n) (e : BB k) = ((uU k n : BB k) - 1) ^ 2 *
      ((uU k n : BB k) - 2) * (1 + 17 * (e : BB k) * ((uU k n : BB k) - 1)) := by
    rw [ww_spec, xP]; ring
  unfold Xn
  linear_combination (17 * xP (ww k n) (e : BB k)) * uU_mul k n + key

theorem Yn_eq (k : ℕ) (n : Fin k → ℤ) :
    (uU k n : BB k) * (14 + 17 * Yn k n) = ((uU k n : BB k) - 1) ^ 3 * ((uU k n : BB k) - 2) ^ 2 := by
  have key : 14 * (uU k n : BB k) + 17 * yP (ww k n) =
      ((uU k n : BB k) - 1) ^ 3 * ((uU k n : BB k) - 2) ^ 2 := by
    rw [ww_spec, yP]; ring
  unfold Yn
  linear_combination (17 * yP (ww k n)) * uU_mul k n + key

theorem qq_pt (k : ℕ) (n : Fin k → ℤ) (e : ℕ) : qq e (io k (Xn k n e)) (io k (Yn k n)) := by
  apply qq_of_root _ _ _ (io k (uU k n))
  · have := congrArg (io k) (Xn_eq k n e)
    simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_natCast] using this
  · have := congrArg (io k) (Yn_eq k n)
    simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using this

theorem Yn_mem (k : ℕ) (Qs : List (MvPolynomial (Fin k) ℤ)) (n : Fin k → ℤ) : Yn k n ∈ Ap Qs := by
  obtain ⟨h1, h2⟩ := jets_y k n _ (Yn_eq k n)
  exact ⟨-14 / 17, 0, 0, by rw [natDegree_zero]; exact dd_pos k,
    by rw [natDegree_zero]; exact dd_pos k, lin_zero Qs, h1, h2⟩

theorem Xn_mem (k : ℕ) (Qs : List (MvPolynomial (Fin (k + 1)) ℤ))
    (hQ : ∀ q ∈ Qs, q.totalDegree ≤ 2) (n : Fin (k + 1) → ℤ) (e : ℕ)
    (hn : ∀ q ∈ Qs, MvPolynomial.eval n q = 0) (h0 : n 0 = (e : ℤ)) : Xn (k + 1) n e ∈ Ap Qs := by
  obtain ⟨h1, h2⟩ := jets_x (k + 1) n _ e (Xn_eq (k + 1) n e)
  exact ⟨-7 / 17, V1 n, V2 e, V1_natDeg n, V2_natDeg _ e, (lin_iff Qs hQ n e).mpr ⟨hn, h0⟩, h1, h2⟩

end
end QCF
