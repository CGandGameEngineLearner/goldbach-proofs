import Lib.General.NumberTheory.HermitianLattices

/-!
# The hermitian family of a system of period matrices

Let `K` be a field and `ι` a finite set of coordinates. For every embedding `σ : K →+* ℂ` let
`P σ` be an invertible complex `ι × ι` matrix and `κ σ > 0` a real number. Then
`⟨x, y⟩_σ = κ σ * ⟨P σ (σ x), P σ (σ y)⟩` is a family of positive definite hermitian forms on
`ι → K` (`New.Arakelov.HermFam.ofPeriods`), whose Gram matrix on a family `v` is
`(P σ * σ(v))ᴴ * (κ σ • 1) * (P σ * σ(v))` (`HermFam.ofPeriods_gram`).

This is the metric of the Lie lattice of an abelian scheme `𝒜` over `Spec 𝓞 K` in a chart of
étale coordinates `z_i` at the origin: `ι → K` is the tangent space of the generic fibre in the
coordinates `dz_i`, `P σ` is the inverse of the matrix `J σ` of the derivative at `0` of
`z ∘ exp_σ` for a uniformisation `exp_σ : ℂ^ι → 𝒜_σ(ℂ)` with period lattice `Λ_σ`, and
`κ σ ^ g = π ^ g / covol Λ_σ`, so that the Gram determinant of the basis `∂/∂z_i` is
`π ^ g * |det J σ|⁻² / covol Λ_σ` — the metric dual to `‖α‖² = (2π)⁻ᵍ ∫ |α ∧ ᾱ|` on
`det Ω` (Faltings; Yuan–Zhang, *On the averaged Colmez conjecture*, §1.1). The Faltings height
is minus the degree `New.Arakelov.deg` of the Lie lattice for this family.

The only non-formal step is that vectors of `ι → K` that are linearly independent over `K` stay
linearly independent over `ℂ` under `σ` (`embMatrix_mulVec_injective`).
-/

noncomputable section

namespace New.Arakelov

open Matrix
open scoped ComplexOrder

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex matrix whose columns are the images under `σ` of the vectors `v j`. -/
def embMatrix (σ : K →+* ℂ) {n : ℕ} (v : Fin n → ι → K) : Matrix ι (Fin n) ℂ :=
  Matrix.of fun k j ↦ σ (v j k)

omit [DecidableEq ι] in
/-- Vectors of `ι → K` that are linearly independent over `K` stay linearly independent over `ℂ`
under an embedding `σ`: the matrix of their images acts injectively. -/
lemma embMatrix_mulVec_injective (σ : K →+* ℂ) {n : ℕ} {v : Fin n → ι → K}
    (hv : LinearIndependent K v) : Function.Injective (embMatrix σ v).mulVec := by
  let := σ.toAlgebra
  have : FaithfulSMul K ℂ := (faithfulSMul_iff_algebraMap_injective K ℂ).mpr σ.injective
  have h : LinearIndependent ℂ (fun j ↦ algebraMap K ℂ ∘ v j) :=
    linearIndependent_algebraMap_comp_iff.2 hv
  rw [Fintype.linearIndependent_iff] at h
  intro x y hxy
  have hsub : (embMatrix σ v).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h0 : ∀ j, (x - y) j = 0 := by
    refine h (x - y) ?_
    ext k
    have hk := congrFun hsub k
    simp only [Matrix.mulVec, dotProduct, embMatrix, Matrix.of_apply, Pi.zero_apply] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply,
      RingHom.algebraMap_toAlgebra]
    rw [← hk]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact funext fun j ↦ sub_eq_zero.1 (h0 j)

omit [DecidableEq ι] in
/-- `P (σ v_j)` is the `j`-th column of `P * σ(v)`. -/
lemma mulVec_comp_eq_col (P : Matrix ι ι ℂ) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → ι → K)
    (j : Fin n) : P *ᵥ (σ ∘ v j) = fun k ↦ (P * embMatrix σ v) k j := by
  ext k
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, embMatrix]

/-- The entries of the Gram matrix of the period metric. -/
lemma gram_entry_eq (P : Matrix ι ι ℂ) (c : ℝ) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → ι → K)
    (i j : Fin n) :
    (c : ℂ) * (star (P *ᵥ (σ ∘ v i)) ⬝ᵥ (P *ᵥ (σ ∘ v j))) =
      ((P * embMatrix σ v)ᴴ * (c • (1 : Matrix ι ι ℂ)) * (P * embMatrix σ v)) i j := by
  rw [mulVec_comp_eq_col, mulVec_comp_eq_col, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul]
  simp [dotProduct, Matrix.conjTranspose_apply]

/-- The family of hermitian forms `⟨x, y⟩_σ = κ σ * ⟨P σ (σ x), P σ (σ y)⟩` on `ι → K` given by
invertible complex matrices `P σ` and positive real numbers `κ σ`. -/
def HermFam.ofPeriods (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) : HermFam K (ι → K) where
  form σ x y := (κ σ : ℂ) * (star (P σ *ᵥ (σ ∘ x)) ⬝ᵥ (P σ *ᵥ (σ ∘ y)))
  add_right σ x y z := by
    have h : (σ ∘ (y + z) : ι → ℂ) = σ ∘ y + σ ∘ z := by ext k; simp
    rw [h, Matrix.mulVec_add, dotProduct_add, mul_add]
  smul_right σ a x y := by
    have h : (σ ∘ (a • y) : ι → ℂ) = σ a • (σ ∘ y) := by ext k; simp
    rw [h, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  conj_symm σ x y := by
    simp only [dotProduct, map_mul, map_sum, Pi.star_apply, Complex.conj_ofReal,
      RCLike.star_def, starRingEnd_self_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  posDef σ n v hv := by
    have h_inj : Function.Injective (P σ * embMatrix σ v).mulVec := by
      have hPinj : Function.Injective (P σ).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.2
          ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hP σ)))
      intro x y hxy
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
      exact embMatrix_mulVec_injective σ hv (hPinj hxy)
    have h_eq : (Matrix.of fun i j ↦ (κ σ : ℂ) *
        (star (P σ *ᵥ (σ ∘ v i)) ⬝ᵥ (P σ *ᵥ (σ ∘ v j)))) =
        (P σ * embMatrix σ v)ᴴ * (κ σ • (1 : Matrix ι ι ℂ)) * (P σ * embMatrix σ v) := by
      ext i j
      exact gram_entry_eq (P σ) (κ σ) σ v i j
    rw [h_eq]
    exact Matrix.PosDef.conjTranspose_mul_mul_same (Matrix.PosDef.one.smul (hκ σ)) h_inj

/-- The Gram matrix of the family `HermFam.ofPeriods P hP κ hκ` on vectors `v`. -/
lemma HermFam.ofPeriods_gram (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → ι → K) :
    (HermFam.ofPeriods P hP κ hκ).gram σ v =
      (P σ * embMatrix σ v)ᴴ * (κ σ • (1 : Matrix ι ι ℂ)) * (P σ * embMatrix σ v) := by
  ext i j
  exact gram_entry_eq (P σ) (κ σ) σ v i j

end New.Arakelov
