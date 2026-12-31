
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SmithElimination


/-!
# Existence in the Cartan decomposition of GLₙ(F)

An invertible diagonal matrix has nonzero entries, so the scalar
discrete valuation factors it as an integral unit matrix times a torus
element. The integral part of GLₙ is exactly the union of the resulting
double cosets with nonnegative exponents. Ordering the exponents is
independent of elimination.
-/

noncomputable section
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open Whittaker

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {n : ℕ}

namespace Smith

omit [IsUltrametricDist F] in
theorem diag_ne {g : GroupOf n F} (h : ∀ i j, i ≠ j → g.val i j = 0)
    (i : Fin n) : g.val i i ≠ 0 := by
  have he : (g.val * g.inv) i i = 1 := by rw [Units.val_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)] at he
  · exact left_ne_zero_of_mul_eq_one he
  intro j _ hji
  rw [h i j hji.symm, zero_mul]

/-- A diagonal unit matrix belongs to K. -/
theorem diagonal_unit (u : Fin n → F) (hu : ∀ i, u i ≠ 0)
    (h₁ : ∀ i, u i ∈ integers F) (h₂ : ∀ i, (u i)⁻¹ ∈ integers F) :
    ∃ k ∈ compact (integers F) n, k.val = diagonal u := by
  let k : GroupOf n F := {
    val := diagonal u
    inv := diagonal fun i => (u i)⁻¹
    val_inv := by
      rw [diagonal_mul_diagonal]
      simp [mul_inv_cancel₀ (hu _)]
    inv_val := by
      rw [diagonal_mul_diagonal]
      simp [inv_mul_cancel₀ (hu _)] }
  have aux (v : Fin n → F) (hv : ∀ i, v i ∈ integers F) (i j : Fin n) :
      diagonal v i j ∈ integers F := by
    rw [diagonal_apply]
    split
    · exact hv _
    · exact (integers F).zero_mem
  exact ⟨k, ⟨aux _ h₁, aux _ h₂⟩, rfl⟩

end Smith

namespace Uniformizer

variable (U : Uniformizer F)

/-- Unsorted Cartan decomposition over the whole field. -/
theorem smith_int (g : GroupOf n F) :
    ∃ μ : Fin n → ℤ, g ∈ doubleCoset (integers F) (torus (norm_pos_iff.mp U.norm_pos) μ) := by
  obtain ⟨a,ha,b,hb,h⟩ := Smith.diagonalize g
  choose μ u he hu hv using fun i => U.valued _ (Smith.diag_ne h i)
  have hn : ∀ i, u i ≠ 0 := by
    intro i hi
    exact Smith.diag_ne h i (by rw [he i, hi, zero_mul])
  obtain ⟨k,hk,hval⟩ := Smith.diagonal_unit u hn hu hv
  have eq : a * g * b = k * torus (norm_pos_iff.mp U.norm_pos) μ := by
    apply Units.ext
    rw [Units.val_mul k, hval]
    change _ = diagonal u * diagonal (fun i => U.π ^ μ i)
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq, he]
    · rw [diagonal_apply_ne _ hij, h i j hij]
  let K := compact (integers F) n
  refine ⟨μ, _, K.mul_mem (K.inv_mem ha) hk, _, K.inv_mem hb, ?_⟩
  rw [mul_assoc a⁻¹ k, ← eq, mul_assoc a g b, inv_mul_cancel_left, mul_inv_cancel_right]

/-- Integrality passes through both sides of a double coset. -/
theorem integral_iff {g : GroupOf n F} {μ : Fin n → ℤ}
    (h : g ∈ doubleCoset (integers F) (torus (norm_pos_iff.mp U.norm_pos) μ)) :
    Whittaker.integral (integers F) g ↔ ∀ i, 0 ≤ μ i := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  constructor
  · intro h i
    have ht := integral_mul (integral_mul ha.2 h) hb.2
    rw [mul_assoc a, inv_mul_cancel_left, mul_inv_cancel_right] at ht
    have hi := ht i i
    change diagonal (fun j => U.π ^ μ j) i i ∈ integers F at hi
    rw [diagonal_apply_eq] at hi
    exact nonnegative_power (norm_pos_iff.mp U.norm_pos) U.digits.uniformizer U.digits.nonunit hi
  · intro h
    refine integral_mul (integral_mul ha.1 ?_) hb.1
    intro i j
    change diagonal (fun k => U.π ^ μ k) i j ∈ integers F
    rw [diagonal_apply]
    split
    · exact zpow_mem U.digits.uniformizer (h _)
    · exact (integers F).zero_mem

/-- Unsorted Cartan decomposition of the nonsingular integral matrices. -/
theorem smith (g : GroupOf n F) (hg : Whittaker.integral (integers F) g) :
    ∃ μ : Fin n → ℕ, g ∈ doubleCoset (integers F)
      (torus (norm_pos_iff.mp U.norm_pos) (fun i => (μ i : ℤ))) := by
  obtain ⟨μ,hμ⟩ := U.smith_int g
  have hn := (U.integral_iff hμ).mp hg
  refine ⟨fun i => (μ i).toNat, ?_⟩
  simpa only [Int.toNat_of_nonneg (hn _)] using hμ

end Uniformizer
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
