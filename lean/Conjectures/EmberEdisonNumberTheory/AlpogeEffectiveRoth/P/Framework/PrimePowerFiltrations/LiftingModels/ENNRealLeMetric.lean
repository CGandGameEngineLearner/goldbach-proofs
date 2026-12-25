module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.FinrankIdentityEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.RangeRenamingOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace IsDenseAtTopTheory
theorem topInProof_9 {B : FamElimInrDepNilData} {x : W.M.F} (hx : B.subringInProof_3 x) : RadialMetricAction.IdealIndRenameBindData (B.existsCharZeroIsAlgClosed W) (B.top W) x :=
  RadialMetricAction.IdealIndRenameBindData.symm ((B.topInProof.sEqStep x).1 (FamElimInrDepNilData.topInProof_3 hx))

omit [W.IsDense] in
theorem spanRangeEqZero (B : FamElimInrDepNilData) : B.existsCharZeroIsAlgClosed W ⊞₂ B.top W = 0 := (boxMidIdentityEq _ _).trans B.topInProof

theorem topElimEq {B : FamElimInrDepNilData} {x x' : W.M.F} (hx : B.subringInProof_3 x) (hx' : B.subringInProof_3 x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.existsCharZeroIsAlgClosed W) ⊞₂ (x ⊞₂ B.existsCharZeroIsAlgClosed W) = B.existsCharZeroIsAlgClosed W := by
  have topInProof := spanRangeEqZero (W := W) B
  rw [← IdealIndRenameBindData.elimInProof topInProof (IdealIndRenameBindData.box topInProof (topInProof_9 hx') (matrixIdentitySmul topInProof)) (topInProof_9 hx), boxMidIdentityEq _ x,
    ← IdealIndRenameBindData.elimInProof topInProof (topInProof_9 hx) (topInProof_9 hx'), e, B.topInProof, xIdentity]

variable (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) (g : stableGLModPow p j) (i : ℕ)
include h hG

theorem atTopTop : ∀ᶠ n in atTop, L2Filtration.PairingsCancelOnSteps ((matrixZModSubgroupZMod evenEmbedding g i).top W) ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) (coordBoxSum G n) := by
  filter_upwards [rangeRenamingEqSubmoduleZMod h hG g i] with n hn
  have topInProof := (matrixZModSubgroupZMod evenEmbedding g i).topInProof (W := W)
  rw [hn, topInProof.sEqStep]
  exact IdealIndRenameBindData.box topInProof (topInProof_9 (subringInProof_62 (matrixConditionSubmoduleZMod h hG (zModNeZero g i)).2)).symm
    ((topInProof.sEqStep _).1 (FamElimInrDepNilData.lamInProof_4 (eraseInProof h hG g i _)))

theorem matrixIdentity_461 : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = -(j * windowMass η) ∧
    ∀ x, (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 x → conePairing (coordBoxSum G n) (x ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = conePairing (coordBoxSum G n) x - j * windowMass η := by
  filter_upwards [atTopTop h hG g i, matrixEqMul_20 h hG (zModNeZero g i)] with n hn e
  have par := ((matrixZModSubgroupZMod evenEmbedding g i).topInProof.sEqStep _).1 hn
  have e' : conePairing (coordBoxSum G n) ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = -(j * windowMass η) := by
    rw [(submoduleZModFinrankIdentity_2 g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (topInProof_9 hx) (RadialMetricAction.IdealIndRenameBindData.symm par), e', sub_eq_add_neg]⟩

theorem matrixEqZero_39 : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (offWindowHighDigits D η l j (evenForm (column g i))) = 0 :=
  (submoduleZModEqMatrix h hG g i).2.mono fun _ hn => by rw [← onePointEqRangeRenaming h hG, (hn _ bot_le).1]

theorem submoduleZModEqTop : lowDigitExtension G (evenForm (column g i)) ⊞₂ offWindowHighDigits D η l j (evenForm (column g i)) = (matrixZModSubgroupZMod evenEmbedding g i).top W := by
  rw [(submoduleZModFinrankIdentity_2 g i).top, hG.indIndepEq h (submoduleZModFinrankIdentity_6 g i)]

theorem matrixEqMul_27 : conePairing (G.up (j + 1) (evenForm (column g i))) (offWindowHighDigits D η l j (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) =
    -(j * windowMass η) := by
  have par := topInProof_9 (subringInProof_62 (matrixConditionSubmoduleZMod h hG (zModNeZero g i)).2)
  rw [IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (topInProof_9 (subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG (zModNeZero g i)).2)) par, matrixIdentity,
    (hG.matrixIdentity_57 h (submoduleZModFinrankIdentity_6 g i)).2.1]
  rw [RadialMetricAction.IdealIndRenameBindData, (submoduleZModFinrankIdentity_2 g i).top, matrixIdentity _ (entropyFiltration W _),
    (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 _ (submoduleZModFinrankIdentity_6 g i)] at par
  linarith
end IsDenseAtTopTheory

namespace LiftingModel
variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
open IsDenseAtTopTheory
include h hG

theorem topEqFinrankIdentity (g : stableGLModPow p j) (i : ℕ) : O.embed ((matrixZModSubgroupZMod evenEmbedding g i).top W) =
    (O.G' (column g i) ⊞₂ O.Z.F 1 (reduceModP (column g i))) ⊞₂ O.embed (offWindowHighDigits D η l j (evenForm (column g i))) := by
  have ha := zModNeZero g i
  rw [← O.xLeExp h hG ha, ← submoduleZModEqTop h hG]
  refine (O.T.distIdentity_27 ?_).2
  filter_upwards [matrixEqMul_20 h hG ha, matrixEqMul_7 h hG ha, matrixEqZero_39 h hG g i] with n e₁ e₂ e₃
  rw [submoduleZModEqTop h hG, (submoduleZModFinrankIdentity_2 g i).top, e₁, e₂, e₃, add_zero]

theorem submoduleZModIdentity_18 (g : stableGLModPow p j) (i : ℕ) : O.embed ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) =
    O.embed (offWindowHighDigits D η l j (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) ⊞₂ O.embed (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) := by
  have ha := zModNeZero g i
  have hf := subringInProof_62 (matrixConditionSubmoduleZMod_2 h hG ha).2
  have hC := subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG ha).2
  have e := topElimEq hf hC (submoduleZModEqTop h hG g i)
  refine (congrArg _ e.symm).trans (O.T.distIdentity_27 ?_).2
  filter_upwards [matrixIdentity_461 h hG g i, matrixEqMul_7 h hG ha, matrixEqZero_39 h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem submoduleZModEqFinsupp_2 (i : ℕ) : O.embed (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.lowRange 1 i := by
  have ha := zModNeZero (1 : stableGLModPow p j) i
  have hf := matrixConditionSubmoduleZMod_2 h hG ha
  have hC := matrixConditionSubmoduleZMod_3 h hG ha
  obtain ⟨-, hN, hon, -⟩ := aevalIdentity_5 ⟨hf.1, subringInProof_62 hf.2⟩ ⟨hC.1, subringInProof_62 hC.2⟩ (submoduleZModEqTop h hG 1 i)
  have hDLeG := matrixEqMul_27 h hG 1 i
  have eVImpl : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) =
      -(j * windowMass η) := by
    filter_upwards [matrixIdentity_461 h hG 1 i, matrixEqZero_39 h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (subringInProof_62 hC.2), e₂, zero_sub]
  have logInProof_5 : hyperplaneFiltration D η l G (Finsupp.lapply i) =
      G.up (j + 1) (evenForm (column 1 i)) ⊞₂ (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) := finsuppSingleEqSubmoduleZMod h hG i
  generalize offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W = v at *
  obtain ⟨iso, add⟩ := O.T.distIdentity_27 (u := G.up (j + 1) (evenForm (column 1 i))) (u' := v) (by
    filter_upwards [matrixEqZero_35 h hG (finsuppLapply_2 i), matrixEqMul_8 h hG ha, eVImpl] with n e₁ e₂ e₃
    rw [← logInProof_5, e₁, e₂, e₃, add_neg_cancel])
  have topInProof := O.finrankIdentityLowRange_2 h hG 1 i
  have h₁ : conePairing (O.embed v) (O.G' (column 1 i)) = -(j * windowMass η) := by
    rw [matrixIdentity, conePairing, O.matrixIdentityEq_2, O.matrixIdentityEq_2, iso]
    exact hDLeG
  have h₂ : j * windowMass η ≤ conePairing (O.embed v) (O.lowRange 1 i) := O.rLeMatrix_2 h hG 1 i (eVImpl.mono fun n hn => by
    rw [hn, matrixIdentity, matrixEqZero_8 hN hon (eraseInProof h hG 1 i _), zero_sub, neg_neg])
  have par : RadialMetricAction.IdealIndRenameBindData (O.G' (column 1 i)) (O.lowRange 1 i) (O.embed v) := le_antisymm (topInProof.matrixNonpos _) (by linarith)
  rw [O.H_one_eq_embed _ (finsuppLapply_2 i), logInProof_5, add, boxMidIdentityEq _ (O.T.embed.mapFiltration v)]
  exact (IdealIndRenameBindData.equivEqZero topInProof par).symm

include hγ
theorem matrixIdentity_7 (i i' : ℕ) :
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := zModNeZero (1 : stableGLModPow p j) i
  have hd : (Finsupp.single i' 1 : FpSpace p) ≠ 0 := by simp
  have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
  have supportIdentity := (submoduleZModEqMatrix h hG 1 i).2
  have iooCarrier : conePairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (reduceModP (column (1 : stableGLModPow p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [finrankLeTotalDegree, zModEqFinsupp]
    split_ifs with e
    · simp [e, O.Z.matrixEqIntegral hγ one hd]
    · exact O.Z.matrixEqZero_7 hγ one (linearIndependentZMod_2 (Ne.symm e))
  have logInProof_5 : conePairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.matrixEqIntegral_2 hγ one (finsuppLapply_2 i) (by simp [e])]
      simp
    · rw [O.Z.matrixEqZero_13 hγ one (finsuppLapply_2 i) hd (by simp [e]), neg_zero]
  have hDLeG := ((O.succCondition_2 h hG ha).coneAckMembershipNe hγ).1 _ hd
  have hLapply := (O.finrankIdentityEqZero_2 h hG hγ 1 i hd).2
  have toKInProof := O.matrixNonneg_8 h hG hγ (subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG ha).2) (supportIdentity.mono fun _ hn BsImpl hB => (hn BsImpl hB).1) hd
  have pf := O.matrixNonneg_8 h hG hγ ((subringIsClosed _).1.box _ (subringInProof_62 (matrixConditionSubmoduleZMod_2 h hG ha).2) _ (FamElimInrDepNilData.subringTop _).2)
    (supportIdentity.mono fun _ hn BsImpl hB => (hn BsImpl hB).2) hd
  have le := (O.T.atTopLow (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).topInProof (atTopTop h hG 1 i)).1.matrixNonpos (O.Z.F γ (Finsupp.single i' 1))
  have top := O.topEqFinrankIdentity h hG 1 i
  have neg := O.submoduleZModIdentity_18 h hG 1 i
  rw [O.submoduleZModEqFinsupp_2 h hG] at neg
  rw [matrixIdentity] at hDLeG hLapply
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := matrixBound z (O.G' (column 1 i)) (O.Z.F 1 (reduceModP (column (1 : stableGLModPow p j) i)))
  have t₂ := (matrixBound z _ _).trans_eq (congrArg (conePairing z) top.symm)
  have n₁ := matrixBound z (O.Z.H 1 (Finsupp.lapply i)) (O.lowRange 1 i)
  have n₂ := (matrixBound z _ _).trans_eq (congrArg (conePairing z) neg.symm)
  rw [matrixIdentity _ z, matrixIdentity _ z]
  constructor <;> linarith

theorem eNNRealLeMetric (g : stableGLModPow p j) (i i' : ℕ) :
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding g i).top W)) (O.Z.F γ (reduceModP (column g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W)) (O.Z.F γ (reduceModP (column g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have detEqFromCols : matrixZModSubgroupZMod evenEmbedding g i = (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).move (stableGLToRenaming _ evenEmbedding g) := by simp [matrixZModSubgroupZMod, FamElimInrDepNilData.move]
  obtain ⟨top, neg⟩ := FamElimInrDepNilData.moveEqTop (W := W) (stableGLToRenaming _ evenEmbedding g) (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i)
  have act := O.actEqMove h hG hγ g (zModNeZero 1 i')
  rw [finrankLeTotalDegree, zModEqFinsupp] at act
  rw [detEqFromCols, top, neg, ← subgroupZModEqMatrixZMod, ← subgroupZModEqMatrixZMod, embed, embed, ← O.T.stepEq, ← O.T.stepEq, ← act, matrixIdentity_111, matrixIdentity_111]
  exact O.matrixIdentity_7 h hG hγ i i'
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
