import Lib.CM.Colmez.LieLattice
import Lib.CM.Colmez.DegreeTransport

/-!
# The Faltings height through the determinant of the chart frame

Let `A` be a commutative group scheme over `Spec 𝓞 K` and `z` a chart at the origin of its
generic fibre, with Lie lattice `L ⊆ K^ι`. If the coordinate vectors `∂/∂z_i` (the standard
basis of `K^ι`) are integral tangent vectors, i.e. `𝓞 K^ι ⊆ L`, then for period matrices `P σ`
and scalars `κ σ` the height computed in the chart is

`h = ( ½ Σ_σ log (κ_σ^g |det P_σ|²) − log [L : 𝓞 K^ι] ) / [K : ℚ]`

(`faltingsHeightInChart_eq_of_single_mem`): the archimedean term is the determinant of the
tangent frame `∂/∂z` in the uniformising coordinates, and the finite term is the index of the
lattice spanned by that frame in the Lie lattice (the index of the invariant differentials in
`𝓞 K · dz_1 ∧ … ∧ dz_g`). This is the form in which the height meets a table of marked
tangent scales: for a diagonal period matrix `P_σ = diag(t_σ(τ))` and `κ_σ = 1` the first term
is `½ Σ_σ Σ_τ log |t_σ(τ)|²`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} (z : ι → Γ(A.left, V))

/-- The standard frame of `K^ι`, indexed by `Fin (#ι)`. -/
def standardFrame (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] :
    Fin (Fintype.card ι) → ι → K :=
  fun j ↦ Pi.single ((Fintype.equivFin ι).symm j) 1

omit [NumberField K] in
lemma range_standardFrame : Set.range (standardFrame K ι) = Set.range fun i : ι ↦
    (Pi.single i 1 : ι → K) := by
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fintype.equivFin ι i, by simp [standardFrame]⟩

omit [NumberField K] in
lemma linearIndependent_standardFrame : LinearIndependent K (standardFrame K ι) := by
  have h := ((Pi.basisFun K ι).reindex (Fintype.equivFin ι)).linearIndependent
  have h_eq : (⇑((Pi.basisFun K ι).reindex (Fintype.equivFin ι)) : _ → ι → K) =
      standardFrame K ι := by
    funext j
    simp [standardFrame]
  rwa [h_eq] at h

omit [NumberField K] in
/-- The standard frame is a frame of every lattice that contains it. -/
lemma isFrame_standardFrame {E : Submodule (𝓞 K) (ι → K)}
    (h : ∀ i, (Pi.single i 1 : ι → K) ∈ E) : IsFrame K E (standardFrame K ι) := by
  refine ⟨fun j ↦ h _, linearIndependent_standardFrame, fun x _ ↦ ?_⟩
  have h_top : Submodule.span K (Set.range (standardFrame K ι)) = ⊤ := by
    rw [range_standardFrame]
    have h_fun : (fun i : ι ↦ (Pi.single i 1 : ι → K)) = ⇑(Pi.basisFun K ι) := by
      funext i
      simp
    rw [h_fun]
    exact (Pi.basisFun K ι).span_eq
  rw [h_top]
  exact Submodule.mem_top

omit [NumberField K] in
/-- **The Gram determinant of the standard frame** for a period family is
`κ ^ g * |det P|²`. -/
lemma gram_standardFrame_det_re (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (σ : K →+* ℂ) :
    ((HermFam.ofPeriods P hP κ hκ).gram σ (standardFrame K ι)).det.re =
      κ σ ^ Fintype.card ι * Complex.normSq (P σ).det := by
  rw [gram_det_ofPeriods P hP κ hκ σ (standardFrame K ι) (Fintype.equivFin ι).symm]
  have h_one : (embMatrix σ (standardFrame K ι)).submatrix id
      ((Fintype.equivFin ι).symm).symm = (1 : Matrix ι ι ℂ) := by
    ext k i
    simp [embMatrix, standardFrame, Matrix.one_apply, Pi.single_apply]
  rw [h_one, Matrix.det_one, star_one, one_mul, mul_one]
  have h_sq : star (P σ).det * (P σ).det = ((Complex.normSq (P σ).det : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The Faltings height through the chart frame.** If the Lie lattice `L` of `A` in the
chart `z` is finitely generated and contains the standard basis vectors, the height computed
in the chart with period matrices `P σ` and scalars `κ σ` is
`(½ Σ_σ log (κ_σ^g |det P_σ|²) − log [L : 𝓞 K^ι]) / [K : ℚ]`. -/
theorem faltingsHeightInChart_eq_of_single_mem (P : (K →+* ℂ) → Matrix ι ι ℂ)
    (hP : ∀ σ, (P σ).det ≠ 0) (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ)
    (hE : (lieLattice A z).FG) (h : ∀ i, (Pi.single i 1 : ι → K) ∈ lieLattice A z) :
    faltingsHeightInChart A z P hP κ hκ =
      ((1 / 2) * ∑ σ : K →+* ℂ,
          Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) -
        Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex
            (lieLattice A z).toAddSubgroup : ℝ)) / finrank ℚ K := by
  rw [faltingsHeightInChart, arakelovDegree_eq_degreeOfFamily _ hE (isFrame_standardFrame h)]
  unfold degreeOfFamily
  rw [range_standardFrame]
  simp only [gram_standardFrame_det_re]
  ring

end New.Arakelov
