
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Pairing


/-! A self-adjoint finite core coupled to a free half-line by an arbitrary
column. The first vertex has mass w. The Hecke operator acts on all functions,
including generalized eigenfunctions of infinite norm. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open scoped ComplexConjugate InnerProductSpace
open Sum

structure Jacobi (C : Type) [Fintype C] where
  w : ℝ
  pos : 0 < w
  potential : ℝ
  column : C → ℂ
  A : Module.End ℂ (C → ℂ)
  symmetric : ∀ x y, basePair (A x) y = basePair x (A y)

variable {C : Type} [Fintype C]

def flux (T : ℕ) (φ ψ : Wave C) : ℂ :=
  ray φ (T+1) * conj (ray ψ T) - ray φ T * conj (ray ψ (T+1))

def eigenvalue (u : ℂ) := u + u⁻¹

namespace Jacobi
variable (J : Jacobi C)

def hecke (φ : Wave C) : Wave C
  | inl c => J.A (core φ) c + ray φ 0 * J.column c
  | inr (_,0) =>
    (basePair (core φ) J.column + J.potential * ray φ 0 + ray φ 1) / (J.w : ℂ)
  | inr (_,n+1) => ray φ n + ray φ (n+2)

def Eigen (u : ℂ) (φ : Wave C) := J.hecke φ = eigenvalue u • φ

theorem core_left (φ ψ : Wave C) :
    basePair (core (J.hecke φ)) (core ψ) =
      basePair (J.A (core φ)) (core ψ) + ray φ 0 * basePair J.column (core ψ) := by
  simp [basePair, core, hecke, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]

theorem core_right (φ ψ : Wave C) :
    basePair (core φ) (core (J.hecke ψ)) =
      basePair (core φ) (J.A (core ψ)) + basePair (core φ) J.column * conj (ray ψ 0) := by
  simp only [basePair, core, hecke, Finset.sum_mul, ← Finset.sum_add_distrib,
    map_add, map_mul, mul_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem base_conj (x y : C → ℂ) : conj (basePair x y) = basePair y x := by
  simp [basePair, mul_comm]

theorem green_zero (φ ψ : Wave C) :
    pairing J.w 0 (J.hecke φ) ψ - pairing J.w 0 φ (J.hecke ψ) = flux 0 φ ψ := by
  have hw : (J.w : ℂ) ≠ 0 := by exact_mod_cast J.pos.ne'
  have eq (x : Wave C) : ray (J.hecke x) 0 =
      (basePair (core x) J.column + J.potential * ray x 0 + ray x 1) / (J.w : ℂ) := rfl
  simp only [pairing, core_left, core_right, J.symmetric, Finset.range_zero,
    Finset.sum_empty, add_zero, eq, map_div₀, map_add, map_mul, base_conj, Complex.conj_ofReal, flux]
  field_simp
  ring

theorem green (T : ℕ) (φ ψ : Wave C) :
    pairing J.w T (J.hecke φ) ψ - pairing J.w T φ (J.hecke ψ) = flux T φ ψ := by
  induction T with
  | zero => exact J.green_zero φ ψ
  | succ T ih =>
    have eq (x : Wave C) : ray (J.hecke x) (T+1) = ray x T + ray x (T+2) := rfl
    rw [pairing_succ, pairing_succ, eq, eq, map_add, sub_eq_iff_eq_add.mp ih]
    unfold flux
    ring

/-- Cutting both inputs before applying the operator makes the boundary
form zero. The nonzero flux in Green's identity comes from cutting after it. -/
theorem symmetric_cut (T : ℕ) (φ ψ : Wave C) :
    pairing J.w T (J.hecke (arthur T φ)) (arthur T ψ) =
      pairing J.w T (arthur T φ) (J.hecke (arthur T ψ)) := by
  apply sub_eq_zero.mp
  rw [green]
  simp [flux, ray, cut, height]

theorem eigen_green {u v : ℂ} {φ ψ : Wave C} (hu : J.Eigen u φ) (hv : J.Eigen v ψ)
    (T : ℕ) :
    (eigenvalue u - conj (eigenvalue v)) * pairing J.w T φ ψ = flux T φ ψ := by
  rw [← J.green, hu, hv, pairing_smul_left, pairing_smul_right, sub_mul]

theorem cusp_orthogonal {u v : ℂ} {φ ψ : Wave C} (hu : J.Eigen u φ) (hv : J.Eigen v ψ)
    (hc : constantTerm ψ = 0) (hne : eigenvalue u ≠ conj (eigenvalue v)) (T : ℕ) :
    pairing J.w T φ ψ = 0 := by
  have hr (n : ℕ) : ray ψ n = 0 := congrFun hc (inr ((),n))
  have h := J.eigen_green hu hv T
  simp only [flux, hr, map_zero, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

end Jacobi
end LanglandsAutomorphic.TraceMaassSelberg
