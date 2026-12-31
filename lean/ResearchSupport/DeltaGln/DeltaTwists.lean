import ResearchSupport.DeltaGln.DBounds
import ResearchSupport.DeltaGln.DeltaCoefficients
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Exact projection onto any reduced class and uniform removal of higher prime powers. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace GoldbachGL

def twisted (f : ℕ → ℝ) {h : ℕ} (χ : DirichletCharacter ℂ h) (y : ℕ) : ℂ :=
  ∑ p ∈ Icc 1 y, χ p * (f p : ℂ)

theorem ap_fourier (f : ℕ → ℝ) {h a : ℕ} (ha : a < h) (ha' : Nat.Coprime a h)
    (y : ℕ) [NeZero h] :
    (h.totient : ℂ) * (ap f h a y : ℂ) =
      ∑ χ : DirichletCharacter ℂ h, χ (a : ZMod h)⁻¹ * twisted f χ y := by
  have hu : IsUnit (a : ZMod h) := (ZMod.isUnit_iff_coprime a h).mpr ha'
  simp only [ap, twisted, Complex.ofReal_sum, sum_filter, mul_sum]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ h)))]
  refine sum_congr rfl fun p _ => ?_
  simp only [← mul_assoc, ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  by_cases e : p % h = a
  · simp [e]
  · simp [e,Ne.symm e]

theorem ap_le_twists (f : ℕ → ℝ) {h a y : ℕ} {B : ℝ} (ha : a < h)
    (ha' : Nat.Coprime a h) (ht : ∀ χ : DirichletCharacter ℂ h, ‖twisted f χ y‖ ≤ B) :
    |ap f h a y| ≤ B := by
  have hh := Nat.zero_lt_of_lt ha
  let : NeZero h := ⟨hh.ne'⟩
  have hc : Fintype.card (DirichletCharacter ℂ h) = h.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ h
  apply le_of_mul_le_mul_left _ (show 0 < (h.totient : ℝ) by
    exact_mod_cast Nat.totient_pos.mpr hh)
  calc
    _ = ‖(h.totient : ℂ) * (ap f h a y : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _χ : DirichletCharacter ℂ h, B := by
      rw [ap_fourier f ha ha']
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ)
    _ = _ := by rw [sum_const, card_univ, hc, nsmul_eq_mul]

def primeLog (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

def uMoment (θ : ℕ → ℝ) (m p : ℕ) : ℝ :=
  primeLog p * (Polynomial.Chebyshev.U ℝ m).eval (Real.cos (θ p))

theorem primeLog_nonneg (p : ℕ) : 0 ≤ primeLog p := by
  unfold primeLog
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem coeff_sum_split (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)
    (y : ℕ) :
    (∑ k ∈ Icc 1 y, DeltaEuler.coeff θ m χ k) =
      twisted (uMoment θ m) χ y +
        ∑ k ∈ (Icc 1 y).filter (fun k => ¬ k.Prime), DeltaEuler.coeff θ m χ k := by
  unfold twisted
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [DeltaEuler.coeff_prime θ m χ hp]
    simp only [uMoment, primeLog, ite_eq_left hp, ite_eq_right (not_not.mpr hp), Complex.ofReal_mul]
    ring
  · simp [hp, uMoment, primeLog]

theorem mangoldt_tail {y n : ℕ} (hy : y ≤ n) (hn : 1 ≤ n) :
    (∑ k ∈ (Icc 1 y).filter (fun k => ¬ k.Prime), Λ k) ≤
      2 * Real.sqrt n * Real.log n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi := Chebyshev.psi_sub_theta_le hp
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hi
  refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans hi
  · apply filter_subset_filter
    intro i hi
    exact mem_Ioc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hy⟩
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem twist_from_coeff (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)
    {y n : ℕ} (hy : y ≤ n) (hn : 1 ≤ n) {A : ℝ}
    (hs : ‖∑ k ∈ Icc 1 y, DeltaEuler.coeff θ m χ k‖ ≤ ((m:ℝ)+1)*A) :
    ‖twisted (uMoment θ m) χ y‖ ≤
      ((m:ℝ)+1) * (A + 2 * Real.sqrt n * Real.log n) := by
  let T := (Icc 1 y).filter (fun k => ¬ k.Prime)
  have tail : ‖∑ k ∈ T, DeltaEuler.coeff θ m χ k‖ ≤
      ((m:ℝ)+1) * (2 * Real.sqrt n * Real.log n) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun k (_hk : k ∈ T) => DeltaEuler.coeff_norm θ m χ k)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mangoldt_tail hy hn) (by positivity)
  rw [eq_sub_iff_add_eq.mpr (coeff_sum_split θ m χ y).symm, mul_add]
  exact (norm_sub_le ..).trans (add_le_add hs tail)

theorem moment_from_coeff (θ : ℕ → ℝ) (m : ℕ) {h a y n : ℕ}
    (ha : a < h) (ha' : Nat.Coprime a h) (hy : y ≤ n) (hn : 1 ≤ n) {A : ℝ}
    (hs : ∀ χ : DirichletCharacter ℂ h,
      ‖∑ k ∈ Icc 1 y, DeltaEuler.coeff θ m χ k‖ ≤ ((m:ℝ)+1)*A) :
    |ap (uMoment θ m) h a y| ≤
      ((m:ℝ)+1) * (A + 2 * Real.sqrt n * Real.log n) :=
  ap_le_twists _ ha ha' fun χ => twist_from_coeff θ m χ hy hn (hs χ)

end GoldbachGL
