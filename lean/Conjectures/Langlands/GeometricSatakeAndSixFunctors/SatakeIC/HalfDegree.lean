
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.IncidenceBar


/-! Integral low-half projection. At even rank the middle coefficient is omitted. -/
noncomputable section
namespace LFInfra.SatakeIC

open Polynomial Finset

def low (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range ((n + 1) / 2), C (p.coeff i) * X ^ i

theorem coeff_low (n : ℕ) (p : ℤ[X]) (i : ℕ) :
    (low n p).coeff i = if 2 * i < n then p.coeff i else 0 := by
  simp only [low, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  simp only [show i < (n + 1) / 2 ↔ 2 * i < n by omega]

@[simp] theorem low_zero (n : ℕ) : low n 0 = 0 := by simp [low]
@[simp] theorem low_rank_zero (p : ℤ[X]) : low 0 p = 0 := by simp [low]

theorem low_lt {n : ℕ} (hn : 0 < n) (p : ℤ[X]) :
    2 * (low n p).natDegree < n := by
  have : (low n p).natDegree ≤ (n - 1) / 2 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_low, ite_eq_right (by omega)]
  omega

theorem zero_of_low_anti {n : ℕ} {p : ℤ[X]} (hb : p.natDegree ≤ n)
    (hl : low n p = 0) (ha : reflect n p = -p) : p = 0 := by
  have vanish (i : ℕ) (hi : 2 * i < n) : p.coeff i = 0 := by
    simpa only [coeff_low, ite_eq_left hi, coeff_zero] using
      congrArg (fun q : ℤ[X] => q.coeff i) hl
  ext i
  rw [coeff_zero]
  by_cases h : i ≤ n
  · have e := congrArg (fun q : ℤ[X] => q.coeff i) ha
    simp only [coeff_reflect, revAt_le h, coeff_neg] at e
    rcases lt_trichotomy (2 * i) n with l | l | l
    · exact vanish i l
    · rw [show n - i = i by omega] at e
      omega
    · rw [vanish (n - i) (by omega)] at e
      omega
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

variable {P : Type*} [PartialOrder P] (w : Grading P)

def lower (f : Table P) : Table P where
  toFun x y := low (w.rank x y) (f x y)
  eq_zero_of_not_le' _ _ h := by
    rw [IncidenceAlgebra.apply_eq_zero_of_not_le h, low_zero]

theorem lower_apply (f : Table P) (x y : P) : lower w f x y = low (w.rank x y) (f x y) :=
  rfl

theorem lower_sub (f g : Table P) : lower w (f - g) = lower w f - lower w g := by
  refine IncidenceAlgebra.ext fun x y _ => ?_
  ext i
  simp only [lower_apply, IncidenceAlgebra.sub_apply, coeff_low, coeff_sub]
  split <;> simp

variable {w} {f : Table P}

theorem Half.lower_bar (hf : Half w f) : lower w (bar w f) = 0 := by
  refine IncidenceAlgebra.ext fun x y h => ?_
  rcases h.eq_or_lt with rfl | h
  · simp [lower_apply, IncidenceAlgebra.zero_apply]
  ext i
  rw [lower_apply, coeff_low, IncidenceAlgebra.zero_apply, coeff_zero]
  split
  · have := hf.lt x y h
    rw [coeff_bar w f x y (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

variable [DecidableEq P]

theorem Half.lower_eq (hf : Half w f) : lower w f = f - 1 := by
  refine IncidenceAlgebra.ext fun x y h => ?_
  rw [lower_apply, IncidenceAlgebra.sub_apply, IncidenceAlgebra.one_apply]
  rcases h.eq_or_lt with rfl | h
  · simp [hf.diag x]
  rw [ite_eq_right h.ne, sub_zero]
  ext i
  rw [coeff_low]
  split
  · rfl
  · have := hf.lt x y h
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem half_project (w : Grading P) (a : Table P) : Half w (1 - lower w a) := by
  constructor
  · intro x
    simp [IncidenceAlgebra.sub_apply, lower_apply]
  · intro x y h
    rw [IncidenceAlgebra.sub_apply, IncidenceAlgebra.one_apply, ite_eq_right h.ne,
      zero_sub, natDegree_neg]
    exact low_lt (w.rank_pos h) _

end LFInfra.SatakeIC
