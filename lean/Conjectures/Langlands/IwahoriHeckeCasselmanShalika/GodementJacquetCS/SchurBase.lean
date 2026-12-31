
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Powerset


/-!
# Weyl alternants and the exterior-power Pieri rule

We keep powers as a separate family `x j k`. This makes the same determinant
calculation work for negative coweights in a ring of formal power series,
where the parameters are units but the ambient ring is not a field.
-/

noncomputable section

open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Character of the exterior power of the standard representation. -/
def e (z : Fin n → R) (r : ℕ) : R :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∏ j ∈ S, z j

theorem e_top (z : Fin n → R) : e z n = ∏ j, z j := by
  have hp : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [e, hp]

/-- The staircase is `(n-1, n-2, ..., 0)`. -/
def weylMatrix (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => x j (μ i + i.rev.val)

/-- Alternant, including the sign of the decreasing staircase. -/
def alternant (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : R :=
  (weylMatrix x μ).det

theorem alternant_zero_ne [IsDomain R] {z : Fin n → R} {x : Fin n → ℤ → R}
    (hpow : ∀ j (k : ℕ), x j k = z j ^ k) (hinj : Function.Injective z) :
    alternant x 0 ≠ 0 := by
  have hm : weylMatrix x 0 = (Matrix.vandermonde z).transpose.submatrix Fin.revPerm id := by
    ext i j
    simp only [weylMatrix, Matrix.of_apply, Pi.zero_apply, zero_add, hpow,
      Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.revPerm_apply, id_eq]
  rw [alternant, hm, Matrix.det_permute, Matrix.det_transpose]
  exact mul_ne_zero ((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom R)).ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)

/-- Vanishing on a wall is what deletes the invalid classical Pieri terms.
It is applied only one minuscule step from a dominant coweight. -/
theorem alternant_wall (x : Fin n → ℤ → R) {μ : Fin n → ℤ} (hμ : Antitone μ)
    (S : Finset (Fin n)) (hS : ¬Antitone (fun i => μ i + if i ∈ S then 1 else 0)) :
    alternant x (fun i => μ i + if i ∈ S then 1 else 0) = 0 := by
  cases n with
  | zero => exact (hS fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hS
    push Not at hS
    obtain ⟨i, hi⟩ := hS
    have hle := hμ (Fin.castSucc_le_succ i)
    apply Matrix.det_zero_of_row_eq (@Fin.castSucc_lt_succ _ i).ne
    funext j
    simp only [weylMatrix, Matrix.of_apply, Fin.val_rev]
    congr 1
    split_ifs at * <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

theorem subset_rename (σ : Equiv.Perm (Fin n)) (r : ℕ) (f : Finset (Fin n) → R) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r, f S) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, f (S.map σ.toEmbedding) := by
  have h := powersetCard_map σ.toEmbedding r univ
  rw [map_univ_equiv] at h
  conv_lhs => rw [h, sum_map]
  rfl

/-- For a fixed permutation in the Leibniz expansion, shifting rows
indexed by σ(S) multiplies the term by the product indexed by S. -/
theorem weyl_product {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (μ : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (∏ j, weylMatrix x (fun i => μ i + if i ∈ S.map σ.toEmbedding then 1 else 0) (σ j) j) =
      (∏ j, weylMatrix x μ (σ j) j) * ∏ j ∈ S, z j := by
  have h : (∏ j ∈ S, z j) = ∏ j : Fin n, if j ∈ S then z j else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [h, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [weylMatrix, Matrix.of_apply, mem_map_equiv, Equiv.symm_apply_apply]
  split_ifs
  · rw [add_right_comm, hx]
  · simp

theorem alternant_pieri {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (μ : Fin n → ℤ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      alternant x (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * alternant x μ := by
  simp only [alternant, Matrix.det_apply']
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [subset_rename σ, e, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [weyl_product hx]
  ac_rfl

end LanglandsAutomorphic.GodementJacquetCS.CS
