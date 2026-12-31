
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension


/-!
# Principal factors and absolute convergence

First sum independently along each diagonal coordinate. Then pass to the
fibres of the determinant valuation. This order matters for complex parameters.
-/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ

variable {n : ℕ}

theorem multiply_series {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    {a b : ℂ} (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) := by
  apply h.mul k
  exact summable_mul_of_summable_norm h.summable.norm k.summable.norm

theorem product_series {ι : Type*} (f : Fin n → ι → ℂ) (s : Fin n → ℂ)
    (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun a : Fin n → ι => ∏ i, f i (a i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => s i.succ) (fun i => h i.succ)
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).hasSum_iff.mp
    refine (multiply_series (h 0) ht).congr_fun ?_
    intro a
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

def factor (t : Fin n → ℂ) : ℂ := ∏ i, (1 - t i)⁻¹

def parameter (z : Fin n → ℂ) (u : ℂ) : Fin n → ℂ := fun i => z i * u

def principal (z : Fin n → ℂ) (u : ℂ) := factor (parameter z u)

def monomial (t : Fin n → ℂ) (m : Fin n → ℕ) : ℂ := ∏ i, t i ^ m i

def compositions (n d : ℕ) := piAntidiag (univ : Finset (Fin n)) d

theorem in_degree (m : Fin n → ℕ) (d : ℕ) :
    m ∈ compositions n d ↔ ∑ i, m i = d := by
  simp [compositions]

def homogeneous (z : Fin n → ℂ) (d : ℕ) : ℂ :=
  ∑ m ∈ compositions n d, monomial z m

theorem euler (t : Fin n → ℂ) (ht : ∀ i, ‖t i‖ < 1) :
    HasSum (monomial t) (factor t) :=
  product_series (fun i m => t i ^ m) _ (fun i => hasSum_geometric_of_norm_lt_one (ht i))

theorem graded (z : Fin n → ℂ) (u : ℂ) (h : ∀ i, ‖z i * u‖ < 1) :
    HasSum (fun d => homogeneous z d * u ^ d) (principal z u) := by
  refine ((euler (parameter z u) h).tsum_fiberwise (fun m => ∑ i, m i)).congr_fun ?_
  intro d
  have hfib : (∑' b : ((fun m : Fin n → ℕ => ∑ i, m i) ⁻¹' {d}), monomial (parameter z u) b.1) = ∑ m ∈ compositions n d, monomial (parameter z u) m := by
    let e : compositions n d ≃ ((fun m : Fin n → ℕ => ∑ i, m i) ⁻¹' {d}) := Equiv.subtypeEquivRight fun m => in_degree m d
    rw [← e.tsum_eq (fun b => monomial (parameter z u) b.1), tsum_fintype]
    exact Finset.sum_coe_sort (compositions n d) (fun m => monomial (parameter z u) m)
  rw [hfib, homogeneous, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have he := (in_degree m d).mp hm
  simp only [monomial, parameter, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, he]

theorem principal_one (a u : ℂ) :
    principal (fun _ : Fin 1 => a) u = (1 - a * u)⁻¹ := by
  simp [principal, factor, parameter]

theorem principal_two (z : Fin 2 → ℂ) (u : ℂ) :
    principal z u = ((1 - z 0 * u) * (1 - z 1 * u))⁻¹ := by
  simp [principal, factor, parameter, Fin.prod_univ_two]

theorem principal_three (z : Fin 3 → ℂ) (u : ℂ) :
    principal z u = ((1 - z 0 * u) * (1 - z 1 * u) * (1 - z 2 * u))⁻¹ := by
  simp [principal, factor, parameter, Fin.prod_univ_three, mul_assoc]

end LanglandsAutomorphic.GodementJacquetCS.GJ
