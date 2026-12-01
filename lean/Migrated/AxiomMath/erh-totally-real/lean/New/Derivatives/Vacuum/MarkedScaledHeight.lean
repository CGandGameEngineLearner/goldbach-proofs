import New.Derivatives.Vacuum.MarkedScaledConjugation
import New.Derivatives.Vacuum.MarkedStageConjugation
import Lib.CM.Colmez.DegreeScaling

/-! # The determinant of the physical scaled CM tangent

A chart over the model field need not be dual to the chosen tangent vectors.
Its integral Lie lattice and the field norm of the change of frame give
the two finite terms in the height of the actual marked reciprocity table.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov Matrix
open ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.MarkedCotangent

variable {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
  {I : Type} [Fintype I] [DecidableEq I]
  {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] {U : A.left.Opens}

/-- Degree of the integral tangent lattice in the Euclidean metric of the
algebraic coordinates. A nonintegral chart can have nonzero degree. -/
def coordinateLatticeDegree (w : I → Γ(A.left,U)) : ℝ :=
  deg (HermFam.ofPeriods (fun _ : K →+* ℂ ↦ (1 : Matrix I I ℂ)) (by simp)
    (fun _ ↦ 1) (fun _ ↦ one_pos)) (lieLattice A w)

/-- If the coordinate axes are integral, their index computes the degree
of the chart lattice. -/
theorem coordinateLatticeDegree_of_single_mem {w : I → Γ(A.left,U)}
    {m : ℤ → Matrix I I (of K)} {d : ℕ} (sm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (genericBase K) U w m)
    (integral : ∀ i : I, (Pi.single i 1 : I → K) ∈ lieLattice A w) :
    coordinateLatticeDegree (A := A) w =
      Real.log ((Submodule.span (𝓞 K) (Set.range fun i : I ↦ (Pi.single i 1 : I → K))).toAddSubgroup.relIndex
        (lieLattice A w).toAddSubgroup : ℝ) / Module.finrank ℚ K := by
  have h := faltingsHeightInChart_eq_of_single_mem A w (fun _ ↦ 1) (by simp)
    (fun _ ↦ 1) (fun _ ↦ one_pos) (lieLattice_fg sm hw) integral
  simpa [faltingsHeightInChart,coordinateLatticeDegree,neg_div] using congrArg Neg.neg h

omit [NumberField F] in
private theorem log_det_ratio (t : I → ℂ) (ht : ∀ i, t i ≠ 0)
    (B : GL I F) (e : F →ₐ[ℚ] ℂ) :
    Real.log (‖(diagonal t * (B.val.map e)⁻¹).det‖ ^ 2) + Real.log (‖e B.val.det‖ ^ 2) =
      ∑ i, Real.log (‖t i‖ ^ 2) := by
  have nz := (map_ne_zero e).mpr (((isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero)
  rw [det_mul,det_diagonal,det_nonsing_inv,show (B.val.map e).det = e B.val.det from (e.toRingHom.map_det B.val).symm,Ring.inverse_eq_inv,norm_mul,norm_inv,norm_prod,mul_pow,
    Real.log_mul,inv_pow,Real.log_inv,add_assoc,neg_add_cancel,add_zero]
  · rw [← Finset.prod_pow,Real.log_prod]
    exact fun i _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (ht i))
  · exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ norm_ne_zero_iff.mpr (ht i))
  · exact pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.mpr nz))

/-- Determinant height for the same scales that supply raw conjugation.
The algebraic matrix may be defined over a finite extension; its determinant
contributes its normalized absolute norm. -/
theorem sum_avg_of_scaledPeriodDatum {w : I → Γ(A.left,U)} {m : ℤ → Matrix I I (of K)}
    {d : ℕ} (sm : SmoothOfRelativeDimension d A.hom) (hw : IsLieChart A (genericBase K) U w m)
    (le : K ≤ F) (B : GL I F) (t : (F →ₐ[ℚ] ℂ) → I → ℂ) (nt : ∀ ρ i, t ρ i ≠ 0)
    (per : ∀ ρ : F →ₐ[ℚ] ℂ, IsPeriodDatum A w (ρ.comp (IntermediateField.inclusion le)).toRingHom
      (diagonal (t ρ) * (B.val.map ρ)⁻¹) 1) :
    ∑ i : I, avgOverComplexEmbs F (fun ρ ↦ Real.log (‖t ρ i‖ ^ 2)) =
      2 * faltingsHeight A + 2 * coordinateLatticeDegree (A := A) w +
      (2 / Module.finrank ℚ F) * Real.log |(Algebra.norm ℚ B.val.det : ℝ)| := by
  let inc := IntermediateField.inclusion le
  let lift (η : K →+* ℂ) := ((liftToEmbedding K.val.toRingHom η).toRingHom.comp F.val.toRingHom).toRatAlgHom
  have res (η : K →+* ℂ) : ((lift η).comp inc).toRingHom = η :=
    liftToEmbedding_comp K.val.toRingHom η
  let W (ρ : F →ₐ[ℚ] ℂ) := diagonal (t ρ) * (B.val.map ρ)⁻¹
  have detW (ρ : F →ₐ[ℚ] ℂ) : (W ρ).det ≠ 0 := by
    dsimp only [W]
    rw [det_mul,det_diagonal,det_nonsing_inv,show (B.val.map ρ).det = ρ B.val.det from (ρ.toRingHom.map_det B.val).symm,Ring.inverse_eq_inv]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nt ρ i)
      (inv_ne_zero ((map_ne_zero ρ).mpr (((isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero)))
  let J (η : K →+* ℂ) := W (lift η)
  have actual (η : K →+* ℂ) : IsPeriodDatum A w η (J η) 1 := by
    have h := per (lift η)
    rwa [res] at h
  let c (η : K →+* ℂ) := ‖(J η).det‖ ^ 2
  have pos (η : K →+* ℂ) : 0 < c η := pow_pos (norm_pos_iff.mpr (detW _)) 2
  have degEq := deg_ofPeriods_of_det_mul (P := fun _ ↦ (1 : Matrix I I ℂ)) (P' := J)
    (by simp) (fun η ↦ detW _) (κ := fun _ ↦ 1) (κ' := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ one_pos)
    c pos (fun η ↦ by simp [c, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def])
    (lieLattice_fg sm hw) (card_eq_of_isFrame_lieLattice_of_smooth sm hw)
  have height := faltingsHeight_eq_of_fintype sm hw
    (show IsFaltingsHeight A w _ from ⟨J,fun η ↦ detW _,fun _ ↦ 1,fun _ ↦ one_pos,actual,rfl⟩)
  have avgK : avgOverComplexEmbs K (fun η ↦ Real.log (c η.toRingHom)) =
      2 * faltingsHeight A + 2 * coordinateLatticeDegree (A := A) w := by
    rw [height]
    unfold faltingsHeightInChart
    rw [degEq]
    unfold avgOverComplexEmbs coordinateLatticeDegree
    rw [show (∑ η : K →ₐ[ℚ] ℂ, Real.log (c η.toRingHom)) = ∑ η : K →+* ℂ, Real.log (c η) from
      (RingHom.equivRatAlgHom K ℂ).symm.sum_comp (fun η ↦ Real.log (c η))]
    ring
  have pt (ρ : F →ₐ[ℚ] ℂ) : Real.log (c (ρ.comp inc).toRingHom) + Real.log (‖ρ B.val.det‖ ^ 2) =
      ∑ i, Real.log (‖t ρ i‖ ^ 2) := by
    let η := (ρ.comp inc).toRingHom
    have eqn := isPeriodDatum_det_eq A w (detW ρ) (per ρ) (actual η)
    have norms : ‖(W ρ).det‖ ^ 2 = c η := by
      simpa [c, norm_mul, ← sq] using congrArg norm eqn
    rw [← show ‖(W ρ).det‖ ^ 2 = c (ρ.comp inc).toRingHom from norms]
    exact log_det_ratio _ (nt ρ) B ρ
  have avg := congrArg (avgOverComplexEmbs F) (funext pt)
  change avgOverComplexEmbs F ((fun ρ ↦ Real.log (c (ρ.comp inc).toRingHom)) + fun ρ ↦ Real.log (‖ρ B.val.det‖ ^ 2)) =
    avgOverComplexEmbsOf F (fun ρ ↦ ∑ i, Real.log (‖t ρ i‖ ^ 2)) at avg
  rw [avgOverComplexEmbs_add,avgOverComplexEmbsOf_sum] at avg
  rw [avgOverComplexEmbs_comap le (fun η ↦ Real.log (c η.toRingHom)),avgK,
    avgOverComplexEmbs_log_sq_norm_eq (((isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero)] at avg
  exact avg.symm

end ERH.MarkedCotangent
