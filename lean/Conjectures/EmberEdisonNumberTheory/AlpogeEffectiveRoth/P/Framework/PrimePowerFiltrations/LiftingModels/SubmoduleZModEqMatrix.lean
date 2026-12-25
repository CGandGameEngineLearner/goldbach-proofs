module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.RangeRenamingGtRange

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j d : ℕ}

namespace SupportSingleSubsetIsDenseTheory
theorem submoduleSize_6 [W.IsDense] {I : Finset MixedAlphabetIndex} {y : W.M.F} (hy : RenamingDisjointCondition I y) :
    RadialMetricAction.IdealIndRenameBindData (negCoordinateFiltration W I) (entropyFiltration W (submoduleSize I)) y := RadialMetricAction.IdealIndRenameBindData.symm (((submoduleSize_3 I).sEqStep y).1 hy.comapBound)
theorem spanRangeEqZero (I : Finset MixedAlphabetIndex) : negCoordinateFiltration W I ⊞₂ entropyFiltration W (submoduleSize I) = 0 := (boxMidIdentityEq _ _).trans (submoduleSize_3 I)
theorem elimSubmoduleSizeEq [W.IsDense] {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I y) :
    x ⊞₂ (y ⊞₂ negCoordinateFiltration W I) = x ⊞₂ y ⊞₂ negCoordinateFiltration W I := (RadialMetricAction.IdealIndRenameBindData.elimInProof (spanRangeEqZero I) (submoduleSize_6 hx) (submoduleSize_6 hy)).symm
theorem spanIdentity_99 {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) : (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W =
    boxSum ((Finset.range d).erase i) (fun i' => entropyFiltration W (evenForm (column g i'))) ⊞₂ negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d) := by
  have names : imageInjective (p ^ (j + 1)) evenEmbedding {i} ∪ imageInjective (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i) =
      coordIndices (p ^ (j + 1)) evenEmbedding d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), coordIndices]
  rw [← matrixZModEqSpan, ← (submoduleSizeIdentity_7 (renamingMatrixZMod evenEmbedding (logHeightLeLog p j) hg)).2, ← isometrySmulLipschitzWithEq, ← names,
    ← unionIdentity (disjointImageInjective (by simp)), imageInjective, Finset.image_singleton, FamElimInrDepNilData.existsCharZeroIsAlgClosed, matrixZModSubgroupZMod]

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {g : stableGLModPow p j}
include h hG
theorem detMemS {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : IsPolarToInvariants (offWindowHighDigits D η l j L) ∧ IsFixedByStabilizer L (offWindowHighDigits D η l j L) :=
  ⟨(hG.subalgebraMatrixMatrix h).isCentered L hL, (hG.subalgebraMatrixMatrix h).eqv.aevalEqU hL⟩
theorem topMatrixCondition {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : SubmoduleTopMatrixConditionFixData L (lowDigitExtension G L) (offWindowHighDigits D η l j L) :=
  ⟨(hG.eqvReflInd h).isCentered L hL, (detMemS h hG hL).1, hG.indIndepEq h hL ▸ matrixCondition hL.1, (hG.eqvReflInd h).eqv.aevalEqU hL,
    (detMemS h hG hL).2⟩
theorem matrixConditionGtSubmoduleZMod_2 (g : stableGLModPow p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (column g i).support ⊆ t) :
    IsPolarToInvariants (boxSum s fun i => offWindowHighDigits D η l j (evenForm (column g i))) ∧
      IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum s fun i => offWindowHighDigits D η l j (evenForm (column g i))) :=
  ⟨(matrixConditionEqMatrix_2 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g s) fun i _ => (topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i)).symm).1,
    (submoduleMatrixIsClosed _).1.spanInProof fun i hi =>
      (detMemS h hG (submoduleZModFinrankIdentity_3 g i)).2.mono (submoduleSize_2 (dependsOnImageInjective evenEmbedding (ht i hi)))⟩
theorem spanIdentity_93 (hg : stableGL.ActsBelow g d) : Vf G d = boxSum (Finset.range d) fun i => lowDigitExtension G (evenForm (column g i)) :=
  (onePointIdentity_3 h hG (rangeInProof_15 hg)).trans (spanIdentity fun _ hi => ite_eq_left hi)
theorem spanEqSubmoduleSize (hg : stableGL.ActsBelow g d) : Vf G d ⊞₂ boxSum (Finset.range d) (fun i => offWindowHighDigits D η l j (evenForm (column g i))) =
    entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
  rw [spanIdentity_93 h hG hg, submoduleSizeEqSpan evenEmbedding hg, (matrixConditionEqMatrix_2 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g _)
    fun i _ => topMatrixCondition h hG (submoduleZModFinrankIdentity_3 g i)).2.2]
  exact spanIdentity fun i _ => hG.indIndepEq h (submoduleZModFinrankIdentity_3 g i)
theorem rangeImageOnePoint {BsImpl : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d) :
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) (subspaceFiltration G BsImpl d) := (matrixNonneg_2 h hG hB).2.1.renamingZIdentity (dependsOnSubmoduleSize _)
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG
theorem supportSubsetRange {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) : L2Filtration.IsOpposite (Vf G d) (hyperplaneCorrection D η l g d) ∧ IsPolarToInvariants (hyperplaneCorrection D η l g d) ∧
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) (hyperplaneCorrection D η l g d) ∧
    (∀ BsImpl d', BsImpl ≤ coordSubspace p d → d ≤ d' → L2Filtration.PairingsCancelOnSteps (Vf G d) (hyperplaneCorrection D η l g d) (subspaceFiltration G BsImpl d')) ∧
    ∀ a : VectorModPow p j, reduceModP a ≠ 0 → a.support ⊆ Finset.range d →
      L2Filtration.PairingsCancelOnSteps (Vf G d) (hyperplaneCorrection D η l g d) (G.up (j + 1) (evenForm a)) := by
  obtain ⟨cN, cF⟩ := matrixConditionGtSubmoduleZMod_2 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : IsPolarToInvariants (Vf G d) ∧ (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)).subringInProof_3 (Vf G d) :=
    ⟨(matrixNonneg_2 h hG le_rfl).1, subringIff_3.2 (rangeImageOnePoint h hG le_rfl)⟩
  obtain ⟨topInProof, topInProof_2, on, comapBound⟩ := aevalIdentity_5 hV ⟨cN, subringIff_3.2 (cF.renamingZIdentity (dependsOnSubmoduleSize _))⟩ (spanEqSubmoduleSize h hG hg)
  rw [oneSmulSubringEq] at topInProof topInProof_2 on comapBound
  have read := hG.matrixGtIndicatorBase h j.le_succ
  refine ⟨topInProof, topInProof_2, subringIff_3.1 on, fun BsImpl d' hB hd => ?_, fun a ha sumBound => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (comapBound _ (subringIff_3.2 (rangeImageOnePoint h hG hB))).2 ?_
      rw [topEqSubmoduleSize_2, matrixIdentity_212 h hG hB]
      exact le_add_of_nonneg_right ((matrixNonneg_2 h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have signIdentity : RenamingDisjointCondition (imageInjective (p ^ (j + 1)) evenEmbedding {d'}) (G.up (j + 1) (evenForm (basisVec d'))) :=
        (read.1.eqv.aevalEqU (submoduleZModFinrankIdentity_3 1 d')).renamingZIdentity (dependsOnImageInjective evenEmbedding Finsupp.support_single_subset)
      have off : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)).subalgebraMvPolynomial W (G.up (j + 1) (evenForm (basisVec d'))) := by
        rw [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul, inv_one, one_smul]
        exact signIdentity.existsMvPolynomialAeval (disjointImageInjective (by simpa using hd))
      rw [onePointIdentity_6 h hG (hB.trans (finsuppSupportedMonoLe hd))]
      exact (topInProof.sEqStep _).2 (RadialMetricAction.IdealIndRenameBindData.box topInProof ((topInProof.sEqStep _).1 ih)
        ((topInProof.sEqStep _).1 (matrixIdentity_58 topInProof hV ⟨topInProof_2, on⟩ off).1))
  · refine (comapBound _ (subringIff_3.2 ((read.1.eqv.aevalEqU (submoduleZMod_15 ha)).renamingZIdentity (dependsOnRangeImage evenEmbedding sumBound)))).2 ?_
    rw [topEqSubmoduleSize_2, matrixIdentity, matrixEqMul_36 h hG ha sumBound, matrixIdentity, Vf, matrixEqMul_3 h hG le_rfl ha sumBound]
    exact le_add_of_nonneg_right (matrixNonneg read.1 read.2.1 (submoduleZMod_15 ha) ⟨_, cF⟩)

theorem SupportSingleSubsetIsDenseTheory.submoduleMatrixEqRangeImage {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) c ∧
      lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W = (Vf G d ⊞₂ c) ⊞₂ negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d) := by
  have u := submoduleZModFinrankIdentity_3 g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, IsFixedByStabilizer (evenForm (column g i')) y → IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) y :=
    fun i' hi' y hy => hy.mono (submoduleSize_2 (dependsOnRangeImage evenEmbedding (hg.2 i' (Finset.mem_range.1 hi'))))
  have hRangeIdentity_9 : ∀ i', SubmoduleTopMatrixConditionFixData (evenForm (column g i')) (lowDigitExtension G (evenForm (column g i'))) (if i' = i then 0 else offWindowHighDigits D η l j (evenForm (column g i'))) := by
    intro i'
    split_ifs
    exacts [matrixConditionSubmodule (topMatrixCondition h hG (u i')).topInProof_2 (topMatrixCondition h hG (u i')).fix, topMatrixCondition h hG (u i')]
  have prod := (matrixConditionEqMatrix_2 (Z := fun i => evenForm (column g i)) (linearIndependentZMod g (Finset.range d)) fun i' _ => hRangeIdentity_9 i').2.2
  have flat := flatMem (Z := fun i => evenForm (column g i)) (linearIndependentZMod g (Finset.range d)) fun i' _ =>
    ⟨(hRangeIdentity_9 i').box, (submoduleMatrixIsClosed _).1.box _ (hRangeIdentity_9 i').fix _ (hRangeIdentity_9 i').fix'⟩
  have sumMemSubmodule_2 : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) (boxSum ((Finset.range d).erase i) fun i' => entropyFiltration W (evenForm (column g i'))) :=
    (submoduleMatrixIsClosed _).1.spanInProof fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (submoduleMatrix_3 (u i').1)
  refine ⟨boxSum (Finset.range d) fun i' => if i' = i then 0 else offWindowHighDigits D η l j (evenForm (column g i')),
    (submoduleMatrixIsClosed _).1.spanInProof fun i' hi' => fixed i' hi' _ (hRangeIdentity_9 i').fix', ?_⟩
  rw [spanIdentity_99 hg hi, elimSubmoduleSizeEq ((fixed i mem _ (hRangeIdentity_9 i).fix).renamingZIdentity (dependsOnSubmoduleSize _))
    (sumMemSubmodule_2.renamingZIdentity (dependsOnSubmoduleSize _)), spanIdentity_93 h hG hg, prod, flat.erase mem, ite_eq_left rfl, boxEqTop]
  refine congrArg (fun y => lowDigitExtension G (evenForm (column g i)) ⊞₂ y ⊞₂ negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) (spanIdentity fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.indIndepEq h (u i')]

theorem submoduleZModEqMatrix (g : stableGLModPow p j) (i : ℕ) :
    L2Filtration.IsOpposite (offWindowHighDigits D η l j (evenForm (column g i))) (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) ∧
    ∀ᶠ d in atTop, ∀ BsImpl ≤ coordSubspace p d, conePairing (subspaceFiltration G BsImpl d) (offWindowHighDigits D η l j (evenForm (column g i))) = 0 ∧
      conePairing (subspaceFiltration G BsImpl d) (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = 0 := by
  have u := submoduleZModFinrankIdentity_3 g i
  have hRangeIdentity_9 := topMatrixCondition h hG u
  have is := submoduleZModFinrankIdentity_2 g i
  have topInProof := (aevalIdentity_5 ⟨hRangeIdentity_9.matrixCondition_13, hRangeIdentity_9.fix'.on is.ge⟩ ⟨hRangeIdentity_9.topInProof_2, hRangeIdentity_9.fix.on is.ge⟩
    (by rw [boxMidIdentityEq, hG.indIndepEq h u, is.top])).1
  refine ⟨topInProof, ?_⟩
  filter_upwards [stableGL.atTopSubgroup g, eventually_gt_atTop i] with d hg hi BsImpl hB
  obtain ⟨c, hc, e⟩ := submoduleMatrixEqRangeImage h hG hg hi
  have pos := (matrixNonneg_2 h hG hB).2.2
  have par := submoduleSize_6 (rangeImageOnePoint h hG hB)
  have h₁ := pos _ (hRangeIdentity_9.fix'.impMono u.1)
  have h₂ := topInProof.matrixNonpos (subspaceFiltration G BsImpl d)
  have h₃ := matrixBound (subspaceFiltration G BsImpl d) (Vf G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := RadialMetricAction.IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (submoduleSize_6 ((isClosedInProof _).1.box _ (rangeImageOnePoint h hG le_rfl) _
    (hc.renamingZIdentity (dependsOnSubmoduleSize _)))) par
  rw [RadialMetricAction.IdealIndRenameBindData, matrixIdentity_212 h hG hB] at par
  rw [← Vf, ← e] at h₅
  constructor <;> linarith

end ArithmeticProofFramework.ResidueGeometry
