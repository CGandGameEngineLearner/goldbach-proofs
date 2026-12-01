import Lib.CM.Colmez.FaltingsHeightFrame
import Lib.CM.Colmez.FaltingsHeightReindex

/-!
# The Faltings height and a table of marked tangent scales

Let `A` be a smooth commutative group scheme over `Spec 𝓞 K` with a chart `z` at the origin of
its generic fibre, indexed by a finite type `ι` (the marked directions), such that the
coordinate vectors `∂/∂z_τ` are integral tangent vectors. Suppose that at every embedding
`σ : K → ℂ` the pair `(diag (t σ), 1)` is a period datum of `(A, z)`: there is a uniformising
family of the complex fibre whose period lattice has covolume `π ^ #ι` and along which
`d(z_τ ∘ e)_0 = t σ τ⁻¹ · dw_τ`. Then

* `faltingsHeight_eq_of_single_mem`: for any period data `(P σ, κ σ)`,
  `h(A) = (½ Σ_σ log (κ_σ^g |det P_σ|²) − log [L : 𝓞 K^ι]) / [K : ℚ]`, `L` the Lie lattice;
* `sum_mean_log_normSq_eq`: for the diagonal data,
  `Σ_τ (Σ_σ log |t σ τ|²) / [K : ℚ] = 2 h(A) + 2 log [L : 𝓞 K^ι] / [K : ℚ]`.

The second statement is the interpretation of a determinant identity for marked scales
(the sum over the marked directions of the mean over the embeddings of `log |t σ τ|²`) in terms
of the Faltings height: such an identity holds for the height `h(A)` if and only if the index
`[L : 𝓞 K^ι]` of the lattice of the coordinate tangent vectors in the Lie lattice has the
corresponding value.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : ℤ → Matrix ι ι (of K)}

/-- **The Faltings height through the chart frame**, for the function `faltingsHeight`. -/
theorem faltingsHeight_eq_of_single_mem {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m) {P : (K →+* ℂ) → Matrix ι ι ℂ}
    (hP : ∀ σ, (P σ).det ≠ 0) {κ : (K →+* ℂ) → ℝ} (hκ : ∀ σ, 0 < κ σ)
    (h_per : ∀ σ, IsPeriodDatum A z σ (P σ) (κ σ))
    (h : ∀ i, (Pi.single i 1 : ι → K) ∈ lieLattice A z) :
    faltingsHeight A =
      ((1 / 2) * ∑ σ : K →+* ℂ,
          Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) -
        Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex
            (lieLattice A z).toAddSubgroup : ℝ)) / finrank ℚ K := by
  rw [faltingsHeight_eq_of_fintype hsm hz ⟨P, hP, κ, hκ, h_per, rfl⟩,
    faltingsHeightInChart_eq_of_single_mem A z P hP κ hκ (lieLattice_fg hsm hz) h]

/-- **The determinant identity of a table of marked scales.** If `(diag (t σ), 1)` is a period
datum of `(A, z)` at every embedding `σ` and the coordinate vectors are integral tangent
vectors, the sum over the marked directions `τ` of the mean over the embeddings of
`log |t σ τ|²` is `2 h(A) + 2 log [L : 𝓞 K^ι] / [K : ℚ]`. -/
theorem sum_mean_log_normSq_eq {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m) {t : (K →+* ℂ) → ι → ℂ}
    (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ, IsPeriodDatum A z σ (Matrix.diagonal (t σ)) 1)
    (h : ∀ i, (Pi.single i 1 : ι → K) ∈ lieLattice A z) :
    ∑ τ : ι, (∑ σ : K →+* ℂ, Real.log (Complex.normSq (t σ τ))) / finrank ℚ K =
      2 * faltingsHeight A +
        2 * Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex
            (lieLattice A z).toAddSubgroup : ℝ) / finrank ℚ K := by
  have h_det (σ : K →+* ℂ) : (Matrix.diagonal (t σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ ht σ τ
  have h_height := faltingsHeight_eq_of_single_mem hsm hz h_det (fun _ ↦ one_pos) h_per h
  have h_log (σ : K →+* ℂ) :
      Real.log ((1 : ℝ) ^ Fintype.card ι * Complex.normSq (Matrix.diagonal (t σ)).det) =
        ∑ τ : ι, Real.log (Complex.normSq (t σ τ)) := by
    rw [one_pow, one_mul, Matrix.det_diagonal, map_prod]
    exact Real.log_prod fun τ _ ↦ (Complex.normSq_pos.2 (ht σ τ)).ne'
  simp only [h_log] at h_height
  have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [h_height, ← Finset.sum_div, Finset.sum_comm]
  field_simp
  ring

end New.Arakelov
