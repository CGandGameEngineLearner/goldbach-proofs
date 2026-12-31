
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.CurveHN.Diagonal
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.CurveHN.DivisorZetaTail
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.CurveHN.HNCountermodel


/-! Exact checks with a rational curve, a normalized polynomial with cancellation,
and nonzero constant paths that do not define an invertible fraction. -/

noncomputable section
namespace LFInfra.CurveHN.Regression

open Polynomial

/-- Boundary tests include n = 0 and a gap between two occupied degrees. -/
def lattice (d : ℕ) (hd : 0 < d) : DivisorModel where
  q := 2
  g := 0
  δ := d
  h := 1
  fieldSize := by decide
  step := hd
  classNumber := by decide
  classes n := if d ∣ n then 1 else 0
  lattice _ := rfl
  ell n _ := n + 1
  rr _ _ _ := rfl

theorem lattice_counts :
    (lattice 2 (by decide)).A 0 = 1 ∧ (lattice 2 (by decide)).A 1 = 0 ∧
    (lattice 2 (by decide)).A 2 = 7 := by
  have ht := fun n => (lattice 2 (by decide)).tail (n := n) (by simp [lattice])
  rw [ht, ht, ht]
  norm_num [lattice]

theorem step_two_sharp : (lattice 2 (by decide)).numerator.natDegree = 2 := by
  let E := lattice 2 (by decide)
  have hc : E.numerator.coeff 2 = 2 := by
    rw [DivisorModel.numerator, PowerSeries.coeff_trunc, ite_eq_left (by decide),
      E.cleared_coeff]
    have hd : E.δ = 2 := rfl
    have hq : E.q = 2 := rfl
    rw [hd, hq]
    norm_num [E, lattice_counts.1, lattice_counts.2.2]
  apply le_antisymm E.degree_bound
  exact Polynomial.le_natDegree_of_ne_zero (show E.numerator.coeff 2 ≠ 0 by omega)

def two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Blocks 2 where
  two := le_rfl
  size i := if i = 0 then a else b
  positive i := by split <;> assumption

def b21 := two 2 1 (by decide) (by decide)
def b22 := two 2 2 (by decide) (by decide)
def b31 := two 3 1 (by decide) (by decide)

def b123 : Blocks 3 where
  two := by decide
  size i := i.val + 1
  positive _ := Nat.succ_pos _

theorem exponents :
    b21.cross = 2 ∧ b22.cross = 4 ∧ b31.cross = 3 ∧ b123.cross = 11 := by
  decide +kernel

def sphere : Picard := ⟨2, 0, 1, by norm_num, one_ne_zero⟩

theorem orders {k : ℕ} (B : Blocks k) :
    meromorphicOrderAt (sphere.diagonal B).value (2 : ℂ)⁻¹ = -(B.cross : WithTop ℤ) ∧
    meromorphicOrderAt (sphere.diagonal B).value 2 = B.cross := by
  apply sphere.sharp B
  · intro t _
    simp [sphere]
  · norm_num [sphere, ne_eq, eq_comm, inv_eq_iff_eq_inv]
  · simp [sphere]
  · simp [sphere]

theorem orders21 :
    meromorphicOrderAt (sphere.diagonal b21).value (2 : ℂ)⁻¹ = -2 ∧
    meromorphicOrderAt (sphere.diagonal b21).value 2 = 2 := by
  simpa only [exponents.1, Nat.cast_ofNat] using orders b21

theorem orders22 :
    meromorphicOrderAt (sphere.diagonal b22).value (2 : ℂ)⁻¹ = -4 ∧
    meromorphicOrderAt (sphere.diagonal b22).value 2 = 4 := by
  simpa only [exponents.2.1, Nat.cast_ofNat] using orders b22

theorem orders31 :
    meromorphicOrderAt (sphere.diagonal b31).value (2 : ℂ)⁻¹ = -3 ∧
    meromorphicOrderAt (sphere.diagonal b31).value 2 = 3 := by
  simpa only [exponents.2.2.1, Nat.cast_ofNat] using orders b31

theorem orders123 :
    meromorphicOrderAt (sphere.diagonal b123).value (2 : ℂ)⁻¹ = -11 ∧
    meromorphicOrderAt (sphere.diagonal b123).value 2 = 11 := by
  simpa only [exponents.2.2.2, Nat.cast_ofNat] using orders b123

theorem not_invertible_at_q : (sphere.diagonal b21).regularized 2 = 0 := by
  exact toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (by rw [orders21.2]; norm_num)

/-- The constant path 1/2 is nonzero, but lies inside the polar locus. -/
theorem constant_pole {k : ℕ} (B : Blocks k) :
    (C (2 : ℂ)⁻¹ : ℂ[X]) ≠ 0 ∧
      (sphere.scattering B (fun _ => C (2 : ℂ)⁻¹)).den = 0 := by
  have h : sphere.D.eval (2 : ℂ)⁻¹ = 0 := by
    rw [Picard.eval_D]
    norm_num [sphere]
  refine ⟨C_ne_zero.mpr (inv_ne_zero (by norm_num)), ?_⟩
  simp only [Picard.scattering, Blocks.pull, comp_C, h, C_0,
    Finset.prod_pow_eq_pow_sum]
  exact zero_pow B.cross_pos.ne'

theorem constant_zero {k : ℕ} (B : Blocks k) :
    (sphere.scattering B (fun _ => C 2)).num = 0 ∧
    (sphere.scattering B (fun _ => C 2)).den ≠ 0 := by
  have hn : sphere.N.eval 2 = 0 := by simp [Picard.eval_N, sphere]
  have hd : sphere.D.eval 2 ≠ 0 := by norm_num [Picard.eval_D, sphere]
  simp only [Picard.scattering, Blocks.pull, comp_C, hn, C_0, Finset.prod_pow_eq_pow_sum]
  exact ⟨zero_pow B.cross_pos.ne', pow_ne_zero _ (C_ne_zero.mpr hd)⟩

/-- A normalized FE polynomial, without the geometric zero restrictions. -/
def cancelled : Picard where
  q := 2
  g := 1
  P := (1 - X) * (1 - C 2 * X)
  nq := by norm_num
  np := by
    intro he
    have := congrArg (eval 0) he
    simp at this

theorem cancelled_FE : cancelled.P.eval 0 = 1 ∧ cancelled.FE := by
  refine ⟨by simp [cancelled], ?_⟩
  intro t ht
  simp [cancelled]
  field_simp
  ring

theorem same_polynomial : cancelled.N = cancelled.D := by
  simp only [Picard.N, Picard.D, cancelled, mul_comp, sub_comp, X_comp, C_comp, one_comp,
    pow_one, inv_eq_one_div]
  have hc : C (1 / 2 : ℂ) * C 2 = (1 : ℂ[X]) := by rw [← C_mul]; norm_num
  have h₂ : C (2 : ℂ) * C (1 / 2) = (1 : ℂ[X]) := by rw [mul_comm]; exact hc
  rw [← mul_assoc (C (2 : ℂ)) (C (1 / 2)) X, h₂, one_mul]
  linear_combination (X * (1 - X) * (1 - C (2 : ℂ) * X)) * h₂

theorem cancellation {k : ℕ} (B : Blocks k) (x : ℂ) :
    meromorphicOrderAt (cancelled.diagonal B).value x = 0 ∧
    (cancelled.diagonal B).regularized x ≠ 0 := by
  have he : (cancelled.diagonal B).num = (cancelled.diagonal B).den := by
    rw [Picard.diagonal_eq, same_polynomial]
  have hd : (cancelled.diagonal B).den ≠ 0 := by
    rw [Picard.diagonal_eq]
    exact pow_ne_zero _ cancelled.D_ne
  have hn := he.symm ▸ hd
  refine ⟨?_, ((cancelled.diagonal B).invertible_iff hd x).mpr (by rw [he])⟩
  rw [Fraction.order_formula _ hn hd, he, sub_self, WithTop.coe_zero]

end LFInfra.CurveHN.Regression
