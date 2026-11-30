import New.Congruences.BrumerStark.RibetSeparatingElement
import New.Congruences.BrumerStark.HilbertRibetClass
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # The global eigenbasis and the ordinary change-of-basis entries

These are the basis and both unit coordinates in DK (111)–(116). The roots are
labelled by their Hensel residues, and the same change of basis is used at every
ordinary place of a constituent. -/

namespace ERH.DKRibet

open Matrix Submodule

variable {K : Type*} [Field K]

/-- A labelled family of distinct roots of full size produces an invertible matrix of
eigenvectors in the given order. -/
theorem exists_labelled_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n K) (eigen : n → K) (hinj : Function.Injective eigen)
    (hr : ∀ j, D.charpoly.IsRoot (eigen j)) :
    ∃ U : GL n K, D * U.val = U.val * diagonal eigen := by
  have he (j) : Module.End.HasEigenvalue D.mulVecLin (eigen j) :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly ..).2 (D.charpoly_mulVecLin ▸ hr j)
  choose v hv using fun j ↦ (he j).exists_hasEigenvector
  let M : Matrix n n K := Matrix.of fun i j ↦ v j i
  have hli : LinearIndependent K M.col := Module.End.eigenvectors_linearIndependent' D.mulVecLin eigen hinj v hv
  have hdet : M.det ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hMx⟩ := M.exists_mulVec_eq_zero_iff.mpr hz
    exact hx ((Matrix.mulVec_injective_iff.mpr hli) (hMx.trans (Matrix.mulVec_zero M).symm))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
  change D * M = M * diagonal eigen
  ext i j
  have h := congrFun (Module.End.mem_eigenspace_iff.mp (hv j).1) i
  rw [mul_diagonal, mul_comm (M i j)]
  change (D *ᵥ M.col j) i = eigen j * M i j
  rw [show M.col j = v j from rfl, show M i j = v j i from rfl]
  simpa only [Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul] using h

/-- The span of an eigenvector of unit eigenvalue is stable in both directions. -/
theorem stable_eigenline {G : Type*} [Group G] (ρ : G →* GL (Fin 2) K)
    (τ : G) (v : Fin 2 → K) (a : Kˣ) (hv : (ρ τ).val *ᵥ v = (a : K) • v) :
    τ ∈ ordinaryLineStabilizer ρ (K ∙ v) := by
  have hinj : Function.Injective (ρ τ).val.mulVec := by
    intro x y h
    have hh := congrArg ((ρ τ)⁻¹).val.mulVec h
    change ((ρ τ)⁻¹).val *ᵥ ((ρ τ).val *ᵥ x) = ((ρ τ)⁻¹).val *ᵥ ((ρ τ).val *ᵥ y) at hh
    simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] using hh
  intro x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := mem_span_singleton.mp hx
    refine mem_span_singleton.mpr ⟨r * (↑a⁻¹ : K), hinj ?_⟩
    simp [mulVec_smul, hv, smul_smul, hr]
  · rintro hx
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
    exact mem_span_singleton.mpr ⟨r*(a:K), by rw [mulVec_smul, hv, smul_smul]⟩

/-- A local first column transverse to both global eigenspaces has both entries nonzero
in that basis. Transversality is obtained from the single nonstabilization in 9.3. -/
theorem ordinary_coordinates_ne_zero {G : Type*} [Group G] (ρ : G →* GL (Fin 2) K)
    (τ : G) (U M : GL (Fin 2) K) (eigen : Fin 2 → Kˣ)
    (hU : (ρ τ).val * U.val = U.val * diagonal (fun j ↦ (eigen j : K)))
    (hm : τ ∉ ordinaryLineStabilizer ρ (K ∙ M.val.col 0)) :
    ∀ i, (U⁻¹*M).val i 0 ≠ 0 := by
  let y := (U⁻¹*M).val.col 0
  have hy : U.val *ᵥ y = M.val.col 0 := by
    rw [← Matrix.col_mul_eq_mulVec_col, ← Units.val_mul]
    simp
  have fixed (a : Kˣ) (ha : (diagonal (fun j ↦ (eigen j : K))) *ᵥ y = (a : K) • y) : False := by
    apply hm
    apply stable_eigenline ρ τ _ a
    rw [← hy, mulVec_mulVec, hU, ← mulVec_mulVec, ha, mulVec_smul]
  intro i hi
  change y i = 0 at hi
  fin_cases i
  · change y 0 = 0 at hi
    apply fixed (eigen 1)
    ext j
    fin_cases j <;> simp [Matrix.mulVec_diagonal, hi]
  · change y 1 = 0 at hi
    apply fixed (eigen 0)
    ext j
    fin_cases j <;> simp [Matrix.mulVec_diagonal, hi]

end ERH.DKRibet
