
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! At an unramified place, compute the logarithm of the norm from the actual
Euler factor, using the convergent Taylor series. No choice of global logarithm. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open scoped ComplexConjugate
open Filter Topology

abbrev Roots := Fin 2 → ℂ

def tracePower (a : Roots) (m : ℕ) := ∑ i, a i ^ m

theorem hermitian (a b : Roots) (m : ℕ) :
    (∑ i, ∑ j, (a i * conj (b j))^m) = tracePower a m * conj (tracePower b m) := by
  simp only [tracePower, map_sum, map_pow, Finset.sum_mul, Finset.mul_sum, mul_pow]
  rw [Finset.sum_comm]

theorem square_coefficient (a : Roots) (m : ℕ) :
    (∑ i, ∑ j, (a i * conj (a j))^m) = (‖tracePower a m‖^2 : ℝ) := by
  rw [hermitian, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem coefficient_nonneg (a : Roots) (m : ℕ) :
    0 ≤ (∑ i, ∑ j, (a i * conj (a j))^m).re := by
  rw [square_coefficient, Complex.ofReal_re]
  exact sq_nonneg _

def shift (L : ℂ → ℂ) (t : ℝ) (s : ℂ) : ℂ := L (s + t * Complex.I)

def parameter (q : ℝ) (s : ℂ) : ℂ := Complex.exp (-s * Real.log q)

def eulerFactor (a b : Roots) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i, ∏ j, (1 - a i * conj (b j) * parameter q s)⁻¹

def InDisk (a b : Roots) (q : ℝ) (s : ℂ) : Prop :=
  ∀ i j, ‖a i * conj (b j) * parameter q s‖ < 1

theorem one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at hz
  exact (lt_irrefl _ hz)

theorem euler_ne {a b : Roots} {q : ℝ} {s : ℂ} (h : InDisk a b q s) :
    eulerFactor a b q s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
    inv_ne_zero (one_sub_ne (h i j))

theorem log_single {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (z^m).re / m) (Real.log ‖(1-z)⁻¹‖) := by
  simpa [Complex.log_re, Complex.div_natCast_re] using
    Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log hz)

theorem log_factor {a b : Roots} {q : ℝ} {s : ℂ} (h : InDisk a b q s) :
    HasSum (fun m : ℕ => (tracePower a m * conj (tracePower b m) *
      parameter q s ^ m).re / m) (Real.log ‖eulerFactor a b q s‖) := by
  have hn (i j : Fin 2) : ‖(1 - a i * conj (b j) * parameter q s)⁻¹‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (inv_ne_zero (one_sub_ne (h i j)))
  unfold eulerFactor
  simp only [norm_prod]
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hn i j)]
  simp_rw [Real.log_prod (fun j _ => hn _ j)]
  have hi := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => log_single (h i j)))
  apply hi.congr_fun
  intro m
  rw [← hermitian]
  simp only [Finset.sum_mul, Complex.re_sum, Finset.sum_div, mul_pow]

def weight (q σ : ℝ) (m : ℕ) : ℝ := Real.exp (-(m : ℝ) * σ * Real.log q) / m

def phase (q t : ℝ) (m : ℕ) : ℝ := m * t * Real.log q

def oscillation (z : ℂ) (θ : ℝ) : ℝ := z.re * Real.cos θ + z.im * Real.sin θ

theorem weighted_real (z : ℂ) (q σ t : ℝ) (m : ℕ) :
    (z * parameter q (σ + t * Complex.I) ^ m).re / m =
      weight q σ m * oscillation z (phase q t m) := by
  unfold parameter
  rw [← Complex.exp_nat_mul, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  have hr : ((m : ℂ) * (-((σ : ℂ) + t * Complex.I) * Real.log q)).re =
      -(m : ℝ) * σ * Real.log q := by simp; ring
  have hi : ((m : ℂ) * (-((σ : ℂ) + t * Complex.I) * Real.log q)).im =
      -phase q t m := by simp [phase]; ring
  rw [hr, hi, Real.cos_neg, Real.sin_neg]
  unfold weight oscillation
  ring

theorem log_expansion {a b : Roots} {q σ t : ℝ}
    (h : InDisk a b q (σ + t * Complex.I)) :
    HasSum (fun m => weight q σ m *
      oscillation (tracePower a m * conj (tracePower b m)) (phase q t m))
      (Real.log ‖shift (eulerFactor a b q) t σ‖) :=
  (log_factor h).congr_fun fun m => (weighted_real _ q σ t m).symm

theorem self_log {a : Roots} {q σ t : ℝ} (h : InDisk a a q (σ + t * Complex.I)) :
    HasSum (fun m => weight q σ m * (‖tracePower a m‖^2 * Real.cos (phase q t m)))
      (Real.log ‖shift (eulerFactor a a q) t σ‖) := by
  apply (log_expansion h).congr_fun
  intro m
  simp only [oscillation, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

end LanglandsAutomorphic.GL2Global
