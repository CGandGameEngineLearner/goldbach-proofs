module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.SumLeData2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}

theorem projEqDist (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius (proj 𝒦 z) ^ 2 = radius z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [integrableOnEqIoi, (projIdentity h hc z).2.1]
  ring

theorem projBound (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) : radius (proj 𝒦 z) ≤ radius z :=
  (sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [projEqDist h hc]; exact sub_le_self _ (sq_nonneg _))

omit [IsCompleteCAT0 X] in
theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem spanLeCard (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  simpa [radius] using distBound x y 0 0

theorem powLeProj (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * radius g ^ 2 - κ * radius g ≤ conePairing u g) : ϱ ^ 2 * radius g ^ 2 - 2 * κ * ϱ * radius g ≤ radius (proj 𝒦 u) ^ 2 := by
  have up : conePairing u g ≤ radius (proj 𝒦 u) * radius g :=
    ((projIdentity h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (matrixLeMul _ _))
  rcases (valueNonneg g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * radius g - κ ≤ radius (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * radius g := by positivity
  rcases le_total (ϱ * radius g) κ with hle | hle
  · nlinarith [sq_nonneg (radius (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type}

theorem matrixIdentity_7 (W : GaussianGeometry K) : totalRank (W.M.Sub Unit) = 1 := W.mass

theorem distIdentity_7 (x : W.M.F) : dist x.shiftByNegFirstMoment x = |x.firstMoment| := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.distIdentity_14 (matrixIdentity_7 W), abs_neg]

theorem distBound_34 (Z : MixedSampleSpace → Γ) (x y : W.M.F) : dist (projFixedByStabilizer Z x) (projFixedByStabilizer Z y) ≤ dist x y := by
  simpa [projFixedByStabilizer] using (lipschitzWithProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul x y

theorem submoduleMatrix_11 (Z : MixedSampleSpace → Γ) (x : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z x) := (projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 x).1

theorem valueEqZero_100 (Z : MixedSampleSpace → Γ) {x : W.M.F} (hx : x.firstMoment = 0) : (projFixedByStabilizer Z x).firstMoment = 0 := by
  have fix : IsFixedByStabilizer Z (projFixedByStabilizer Z x).shiftByNegFirstMoment := fun g hg => by
    rw [L2Filtration.shiftByNegFirstMoment, W.arithmeticActionLeftMulMatrix, W.natAbsIdentity_3, ← W.arithmeticActionLeftMulMatrix, submoduleMatrix_11 Z x g hg]
  have isOpenMemTarget : dist x (projFixedByStabilizer Z x).shiftByNegFirstMoment ≤ dist x (projFixedByStabilizer Z x) := by
    rw [dist_comm, dist_comm x]
    exact (distBound_2 (matrixIdentity_7 W) _ hx).1
  have e : (projFixedByStabilizer Z x).shiftByNegFirstMoment = projFixedByStabilizer Z x := pEqProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) fix isOpenMemTarget
  rw [← e, L2Filtration.valueEqZero_13 (matrixIdentity_7 W)]

theorem distBound_16 {A : ArithmeticGaussianGeometry} (u : A.M.F) : radius (polynomialIff u) ≤ |u.firstMoment| := by
  obtain ⟨inv, self, -⟩ := projIdentity (X := A.M.F) isClosedInProof_2.1 isClosedInProof_2.2 u
  change conePairing u (polynomialIff u) = radius (polynomialIff u) ^ 2 at self
  have isMaximalIffAlgebraMap : conePairing u.shiftByNegFirstMoment (polynomialIff u) ≤ 0 := matrixCondition_2 (L2Filtration.valueEqZero_13 (matrixIdentity_7 _) u) _ inv
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.matrixIdentity_33, self] at isMaximalIffAlgebraMap
  have mean : u.firstMoment * (polynomialIff u).firstMoment ≤ |u.firstMoment| * radius (polynomialIff u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (L2Filtration.sqEqSqValueNonnegLe (matrixIdentity_7 _) _) (abs_nonneg _)
  rcases (valueNonneg (polynomialIff u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
