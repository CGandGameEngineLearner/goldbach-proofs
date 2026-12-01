import New.Derivatives.Vacuum.MarkedCotangentHeight
import Lib.CM.Colmez.FaltingsHeightMarked

/-!
# The marked scale table and the geometric Faltings height: the bridge

The endpoint's clause `hμ_det` (the sum over the marked directions of the mean over the
embeddings of the marked scales `μ_emb`) is here derived from the ONE geometric height
`New.Arakelov.faltingsHeight` (Team E, `Lib/CM/Colmez`) of a group scheme `A` over `Spec 𝓞 L`,
`L ⊆ ℂ` a number field, under three facts about `A` (the stage model):

* (M1) `A` is smooth, with a chart `z` at the origin of its generic fibre indexed by the marked
  directions `P.Φ s`, whose coordinate tangent vectors `∂/∂z_τ` are integral;
* (M2) at every embedding `σ` of `L` the pair `(diag (t σ), 1)` is a period datum of `(A, z)`
  (a uniformising family with period lattice of covolume `π ^ g` along which
  `d(z_τ ∘ e)_0 = (t σ τ)⁻¹ dw_τ`), and `μ_emb σ τ = log |t σ τ|²`;
* (M3) the index of the lattice of the coordinate tangent vectors in the Lie lattice satisfies
  `2 log [Lie : 𝓞 L^{Φ_s}] / [L : ℚ] = stageDiscrCorrection P s`.

`sum_avgOverComplexEmbs_eq_of_isPeriodDatum`: under (M1), (M2),
`∑_τ avg_σ μ_emb σ τ = 2 faltingsHeight A + 2 log [Lie : 𝓞 L^{Φ_s}] / [L : ℚ]`.
`hμ_det_of_faltingsHeight`: with (M3) and the identification of the height of the half-ideal
module with `faltingsHeight A`, the clause `hμ_det`.
`exists_markedCotangentMetric_of_isPeriodDatum`: the same data give a
`MarkedCotangentMetric P s L μ_emb` whose `faltingsHeight` IS `New.Arakelov.faltingsHeight A`.

No fact (M1)–(M3) is proved here: they are hypotheses, to be supplied on the actual model.
-/

noncomputable section

namespace ERH.MarkedCotangent

open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat Module

variable {L : IntermediateField ℚ ℂ} [NumberField L] {A : Over (Spec (of (𝓞 L)))} [AddObj A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : ℤ → Matrix ι ι (of L)}

/-- A sum over the ring embeddings of `L` is the sum over its `ℚ`-algebra embeddings. -/
lemma sum_ringHom_eq_sum_algHom (f : (L →+* ℂ) → ℝ) :
    ∑ σ : L →+* ℂ, f σ = ∑ emb : L →ₐ[ℚ] ℂ, f emb.toRingHom :=
  (Equiv.sum_comp (RingHom.equivRatAlgHom (R := L) (S := ℂ)).symm f).symm

/-- **The sum of the means of the marked scales through the geometric height.** -/
theorem sum_avgOverComplexEmbs_eq_of_isPeriodDatum {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) (hz : IsLieChart A (genericBase L) V z m)
    {t : (L →+* ℂ) → ι → ℂ} (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ, IsPeriodDatum A z σ (Matrix.diagonal (t σ)) 1)
    (h_single : ∀ i, (Pi.single i 1 : ι → L) ∈ lieLattice A z)
    {μ_emb : (L →ₐ[ℚ] ℂ) → ι → ℝ}
    (hμ : ∀ emb τ, μ_emb emb τ = Real.log (Complex.normSq (t emb.toRingHom τ))) :
    ∑ τ : ι, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * faltingsHeight A +
        2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → L))).toAddSubgroup.relIndex
            (lieLattice A z).toAddSubgroup : ℝ) / finrank ℚ L := by
  rw [← sum_mean_log_normSq_eq hsm hz ht h_per h_single]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [avgOverComplexEmbs, hμ]
  rw [sum_ringHom_eq_sum_algHom fun σ ↦ Real.log (Complex.normSq (t σ τ))]

/-- **A `MarkedCotangentMetric` whose height is the geometric Faltings height.** Under (M1) and
(M2) there is a `MarkedCotangentMetric P s L μ_emb` (the marked directions being the index type
of the chart) with `faltingsHeight` equal to `New.Arakelov.faltingsHeight A`, and whose
index-and-volume term is `2 log [Lie : 𝓞 L^ι] / [L : ℚ]`. -/
theorem exists_markedCotangentMetric_of_isPeriodDatum
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s : ℕ} [DecidableEq (P.Φ s)] {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)}
    {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)} {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) (hz : IsLieChart A (genericBase L) V z m)
    {t : (L →+* ℂ) → P.Φ s → ℂ} (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ, IsPeriodDatum A z σ (Matrix.diagonal (t σ)) 1)
    (h_single : ∀ i, (Pi.single i 1 : P.Φ s → L) ∈ lieLattice A z)
    {μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (hμ : ∀ emb τ, μ_emb emb τ = Real.log (Complex.normSq (t emb.toRingHom τ))) :
    ∃ M : MarkedCotangentMetric P s L μ_emb,
      M.faltingsHeight = faltingsHeight A ∧
      avgOverComplexEmbs L M.logVolRatio -
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ M.wedgeCoord : ℝ)| =
        2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : P.Φ s ↦
          (Pi.single i 1 : P.Φ s → L))).toAddSubgroup.relIndex
            (lieLattice A z).toAddSubgroup : ℝ) / finrank ℚ L := by
  have h_sum := sum_avgOverComplexEmbs_eq_of_isPeriodDatum hsm hz ht h_per h_single hμ
  set v : ℝ := 2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : P.Φ s ↦
    (Pi.single i 1 : P.Φ s → L))).toAddSubgroup.relIndex
      (lieLattice A z).toAddSubgroup : ℝ) / finrank ℚ L with hv
  have h_comm : avgOverComplexEmbs L (fun emb ↦ ∑ τ : P.Φ s, μ_emb emb τ) =
      ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) := by
    simp only [avgOverComplexEmbs]
    rw [← Finset.sum_div, Finset.sum_comm]
  have h_avg : avgOverComplexEmbs L (fun emb ↦ v - ∑ τ : P.Φ s, μ_emb emb τ) =
      v - avgOverComplexEmbs L (fun emb ↦ ∑ τ : P.Φ s, μ_emb emb τ) := by
    have h_fun : (fun emb : L →ₐ[ℚ] ℂ ↦ v - ∑ τ : P.Φ s, μ_emb emb τ) =
        (fun _ ↦ v) + fun emb ↦ (-1 : ℝ) * ∑ τ : P.Φ s, μ_emb emb τ := by
      funext emb
      simp only [Pi.add_apply]
      ring
    rw [h_fun, New.avgOverComplexEmbs_add, avgOverComplexEmbs_const,
      New.avgOverComplexEmbs_const_mul]
    ring
  refine ⟨{ logFaltingsNormSq := fun emb ↦ v - ∑ τ : P.Φ s, μ_emb emb τ
            wedgeCoord := 1
            wedgeCoord_ne_zero := one_ne_zero
            logVolRatio := fun _ ↦ v
            wedge_arch_eq := fun emb ↦ by simp }, ?_, ?_⟩
  · change -(1 / 2 : ℝ) * avgOverComplexEmbs L (fun emb ↦ v - ∑ τ : P.Φ s, μ_emb emb τ) = _
    rw [h_avg, h_comm, h_sum]
    ring
  · change avgOverComplexEmbs L (fun _ ↦ v) -
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ (1 : L) : ℝ)| = v
    rw [avgOverComplexEmbs_const]
    simp

/-- **The clause `hμ_det` from the geometric Faltings height.** Under (M1), (M2), (M3) and the
identification of the height of the half-ideal module with `New.Arakelov.faltingsHeight A`, the
sum over the marked directions of the means of the marked scales is twice that height plus the
stage discriminant correction. -/
theorem hμ_det_of_faltingsHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s : ℕ} [DecidableEq (P.Φ s)] {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)}
    {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)} {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) (hz : IsLieChart A (genericBase L) V z m)
    {t : (L →+* ℂ) → P.Φ s → ℂ} (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ, IsPeriodDatum A z σ (Matrix.diagonal (t σ)) 1)
    (h_single : ∀ i, (Pi.single i 1 : P.Φ s → L) ∈ lieLattice A z)
    {μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (hμ : ∀ emb τ, μ_emb emb τ = Real.log (Complex.normSq (t emb.toRingHom τ)))
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (h_height : (H P.vacuumBottomCMType).height
        (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) = faltingsHeight A)
    (h_index : 2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : P.Φ s ↦
        (Pi.single i 1 : P.Φ s → L))).toAddSubgroup.relIndex
          (lieLattice A z).toAddSubgroup : ℝ) / finrank ℚ L = stageDiscrCorrection P s) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  rw [sum_avgOverComplexEmbs_eq_of_isPeriodDatum hsm hz ht h_per h_single hμ, h_height, h_index]

end ERH.MarkedCotangent
