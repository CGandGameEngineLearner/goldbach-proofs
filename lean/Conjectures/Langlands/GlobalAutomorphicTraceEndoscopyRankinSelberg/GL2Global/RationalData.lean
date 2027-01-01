
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.BoundaryOrder
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.EvenPowers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Function-field input for the exceptional half-period. In the variable
T = D^(-s), D = q₀^e with e the order of the constant self-twist group,
the reduced denominator is (1-T)(1-DT). The even moment identity is the
coefficient comparison for the logarithmic derivative, with indices displayed. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open Filter Topology
open scoped ComplexConjugate

variable {V J : Type*} [Fintype J] {a : V → Roots} {L : ℂ → ℂ}

def rationalDen (D t : ℝ) (s : ℂ) :=
  (1 - shift (parameter D) t s) * (1 - D * shift (parameter D) t s)

def numerator (r : J → ℂ) (D t : ℝ) (s : ℂ) :=
  ∏ j, (1 - r j * shift (parameter D) t s)

def localMoment (a : V → Roots) (d : V → ℕ) (e : ℕ) (p : V × ℕ) : ℝ :=
  ((d p.1 : ℝ) / e) * (∑ i, ∑ j, (a p.1 i * conj (a p.1 j)) ^ p.2).re

structure RationalData (a : V → Roots) (L : ℂ → ℂ) (J : Type*) [Fintype J] where
  D : ℝ
  size : 1 < D
  root : J → ℂ
  nonzero : ∀ i, root i ≠ 0
  reduced : ∀ i, root i ≠ D
  reciprocal : ∀ i, 1 < ‖root i‖ → ∃ j, root i * conj (root j) = D
  factor : ∀ (t σ : ℝ), 1 < σ →
    shift L t σ * rationalDen D t σ = numerator root D t σ
  degree : V → ℕ
  positive : ∀ v, 0 < degree v
  e : ℕ
  index_pos : 0 < e
  place : ∃ v, a v 0 ≠ 0
  pairs : ℕ → Finset (V × ℕ)
  indexing : ∀ n v m, (v,m) ∈ pairs n ↔ 0 < m ∧ degree v * m = e * (2*n)
  trace : ∀ n, 0 < n →
    (∑ p ∈ pairs n, localMoment a degree e p) +
    (∑ j, (root j ^ (2*n)).re) = 1 + D^(2*n)

namespace RationalData
variable (R : RationalData a L J)

theorem nonneg (p : V × ℕ) : 0 ≤ localMoment a R.degree R.e p :=
  mul_nonneg (by positivity) (coefficient_nonneg _ _)

theorem strict_at (v : V) (n m : ℕ) (hm : 0 < m) (hn : 0 < n)
    (he : R.degree v * m = R.e * (2*n)) (h : tracePower (a v) m ≠ 0) :
    (∑ j, (R.root j ^ (2*n)).re) < 1 + R.D^(2*n) := by
  rw [← R.trace n hn]
  apply lt_add_of_pos_left
  apply Finset.sum_pos' (fun p _ => R.nonneg p)
  refine ⟨(v, m), (R.indexing n v m).mpr ⟨hm, he⟩, ?_⟩
  simp only [localMoment, square_coefficient, Complex.ofReal_re]
  exact mul_pos (div_pos (by exact_mod_cast R.positive v) (by exact_mod_cast R.index_pos))
    (pow_pos (norm_pos_iff.mpr h) _)

theorem strict_moment :
    ∃ n : ℕ, 0 < n ∧ (∑ j, (R.root j ^ (2*n)).re) < 1 + R.D^(2*n) := by
  obtain ⟨v, hv⟩ := R.place
  have hd := R.positive v
  have he := R.index_pos
  rcases two_powers (a v) hv (2*R.e) with h | h
  · exact ⟨_, hd, R.strict_at v _ _ (by positivity) hd (by ring) h⟩
  · have hn : 0 < 2 * R.degree v := by positivity
    exact ⟨_, hn, R.strict_at v _ _ (by positivity) hn (by ring) h⟩

theorem no_negative_root : ∀ j, R.root j ≠ -(R.D : ℂ) := by
  refine no_antipode R.D R.size R.root R.nonzero R.reciprocal ?_ R.strict_moment
  intro n hn
  rw [← R.trace n hn]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun p _ => R.nonneg p)

end RationalData

def rotation (D t : ℝ) := Complex.exp (((-t * Real.log D : ℝ) : ℂ) * Complex.I)

theorem rotation_double (D t : ℝ) : rotation D (2*t) = rotation D t ^ 2 := by
  unfold rotation
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem parameter_one {D : ℝ} (hD : 1 < D) (t : ℝ) :
    shift (parameter D) t 1 = rotation D t / D := by
  have hp := lt_trans zero_lt_one hD
  have he : Complex.exp (Real.log D) = (D : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp]
  unfold shift parameter rotation
  rw [div_eq_mul_inv, ← he, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem den_zero {D t : ℝ} (hD : 1 < D) (h : rationalDen D t 1 = 0) : rotation D t = 1 := by
  have hp := lt_trans zero_lt_one hD
  have hn : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold rationalDen at h
  rw [parameter_one hD, mul_div_cancel₀ _ hn] at h
  rcases mul_eq_zero.mp h with he | he
  · have e : rotation D t = (D : ℂ) := (div_eq_one_iff_eq hn).mp (sub_eq_zero.mp he).symm
    have ho := congrArg norm e
    rw [rotation, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hp.le] at ho
    exact (hD.ne ho).elim
  · exact (sub_eq_zero.mp he).symm

theorem analytic_shift_param (D t : ℝ) : AnalyticAt ℂ (shift (parameter D) t) 1 := by
  exact (((analyticAt_id.add analyticAt_const).neg).mul analyticAt_const).cexp

theorem analytic_den (D t : ℝ) : AnalyticAt ℂ (rationalDen D t) 1 := by
  have h := analytic_shift_param D t
  exact (analyticAt_const.sub h).mul (analyticAt_const.sub (analyticAt_const.mul h))

theorem analytic_num (r : J → ℂ) (D t : ℝ) : AnalyticAt ℂ (numerator r D t) 1 := by
  apply Finset.analyticAt_fun_prod
  exact fun _ _ => analyticAt_const.sub (analyticAt_const.mul (analytic_shift_param D t))

end LanglandsAutomorphic.GL2Global
