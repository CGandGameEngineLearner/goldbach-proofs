module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.KerFormValues

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
namespace DupNamespaceIsDenseTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι : ℕ ↪ ℕ}

theorem LowStepFtopData.mono {s t : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) (hst : s ⊆ t) : LowStepFtopData t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem atTopRange {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : ∀ᶠ n in atTop, LowStepFtopData (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => finsuppEqZero.2
theorem LowStepFtopData.cofiniteEqAtTopEventuallyCofinite {s : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) (h₀ : φ ≠ 0) : IsNonzeroFinitelySupported p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem finsuppSingleEqOfNe (l : ℕ) : LowStepFtopData {l} (coordFunctional p l) := fun m hm => by
  simp [coordFunctional, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def rangeSInf (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (φ : FpDual p) : W.M.F :=
  formsInProof_2 W ι (Finset.range (sInf {n | LowStepFtopData (Finset.range n) φ})) φ
theorem rangeSInfIdentity [W.IsDense] {s : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) : rangeSInf W ι φ = formsInProof_2 W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact formsIdentity (Nat.sInf_mem (s := {n | LowStepFtopData (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem rangeSInfIdentity_5 [W.IsDense] (l : ℕ) : rangeSInf W ι (coordFunctional p l) = negCoordinateFiltration W (cardLeMul p ι {l}) := by
  rw [rangeSInfIdentity (finsuppSingleEqOfNe l), formsInProof_2, formsIdentity_2 (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    leAntisymmSetoidBoundEq (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, valueEqZero_20, xIdentity]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem submoduleSizeIdentity_13 (l : ℕ) : entropyFiltration W (linearForm p ι (e p l)) = entropyFiltration W (submoduleSize (cardLeMul p ι {l})) := by
  rw [e, finsuppEqCoord]
  exact leAntisymmSetoidBoundEq (fun _ _ h => (submoduleSizeIffCoord ι).1 h l (by simp)) fun _ _ h => (submoduleSizeIffCoord ι).2 (by simpa using h)

def supportEqAlgebraMap (ι : ℕ ↪ ℕ) : eventuallyFixingGL p →* mixedRenamingGroup :=
  (stableGLToRenaming p ι).comp (Subgroup.inclusion (show eventuallyFixingGL p ≤ stableGL (ZMod p) from fun _ h => h))
theorem locIdentity_11 (g : eventuallyFixingGL p) (d : FpSpace p) : moveVar (supportEqAlgebraMap ι g) (linearForm p ι d) = linearForm p ι (g.1 d) :=
  matrixZModIdentity_2 ι logHeightLeLog ⟨g.1, g.2⟩ d
def arithmeticActionImpl (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) : Action (eventuallyFixingGL p) W.M where
  hom := (W.act.comapSubmodule (supportEqAlgebraMap ι)).hom
  one := (W.act.comapSubmodule (supportEqAlgebraMap ι)).one
  mul := (W.act.comapSubmodule (supportEqAlgebraMap ι)).mul
  rank_hom_app g := W.rank_act (supportEqAlgebraMap ι g)
theorem arithmeticActionIdentity_80 (g : eventuallyFixingGL p) (y : W.M.F) : (arithmeticActionImpl W ι).smul g y = supportEqAlgebraMap ι g • y := rfl

theorem sumSingleMapFinsuppSum {g : stableGL (ZMod p)} {n : ℕ} (hg : stableGL.ActsBelow g n) {d : FpSpace p} (hd : IsSupportedBelow p n d) : IsSupportedBelow p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem rangeSInfIdentity_4 [W.IsDense] (g : eventuallyFixingGL p) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    supportEqAlgebraMap ι g • rangeSInf W ι φ = rangeSInf W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((atTopRange hφ).and
    ((stableGL.atTopSubgroup ⟨g.1, g.2⟩).and (stableGL.atTopSubgroup ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : LowStepFtopData (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := finsuppEqZero.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (finsuppEqZero.1 hn l hl)
  rw [rangeSInfIdentity hn, rangeSInfIdentity hn', formsEqLoc, formsInProof_2,
    oneSmulEq (g := supportEqAlgebraMap ι g) (I := cardLeMul p ι (Finset.range n)) (renamingMatrixZMod ι logHeightLeLog hg)]
  have val : ∀ ω d, moveVar (supportEqAlgebraMap ι g) (formsImpl ι (hyp (Finset.range n) φ)) ω d = linearForm p ι (g.1 d) ω :=
    fun ω d => congrFun (locIdentity_11 g d.1) ω
  refine congrArg (· ⊞₂ _) (leAntisymmSetoidBoundEq (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, sumSingleMapFinsuppSum hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, sumSingleMapFinsuppSum hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem rangeSInfIdentity_3 {c : ZMod p} (hc : c ≠ 0) (φ : FpDual p) : rangeSInf W ι (c • φ) = rangeSInf W ι φ := by
  have existsComputableEffectiveCase : ∀ s, LowStepFtopData s (c • φ) ↔ LowStepFtopData s φ := fun s => by simp [LowStepFtopData, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [rangeSInf, existsComputableEffectiveCase]
  rw [formsInProof_2, ker, formsInProof_2]

theorem linearIndependentUniqueIffLinear {d : FpSpace p} (hd : d ≠ 0) : IsUniformLocal (linearForm p ι d) :=
  (iffCardSubmoduleIndep.1 (signIdentityEquivFinGt ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem finTwoArrowEquivLinearIndependent {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    IsUniformLocal (pairVariables (linearForm p ι d) (linearForm p ι d')) :=
  (signIdentityEquivFinGt ι _ h).comp (uniqueApplySymmApply (finTwoArrowEquiv _))
theorem linearIndependentZMod_3 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem mulIdentity_214 {c : ZMod p} (hc : c ≠ 0) (E : MixedSampleSpace → ZMod p) : entropyFiltration W (fun ω => c * E ω) = entropyFiltration W E :=
  leAntisymmSetoidBoundEq (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem addIdentity_276 {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    entropyFiltration W (linearForm p ι (d + d')) ⊞₂ entropyFiltration W (linearForm p ι d') = entropyFiltration W (linearForm p ι d) ⊞₂ entropyFiltration W (linearForm p ι d') := by
  rw [formEqSym]
  exact submoduleInProof_68 _ _ (finTwoArrowEquivLinearIndependent h)

variable [W.IsDense]
theorem rangeSInfIdentity_6 {φ : FpDual p} (hφ : LowStepFtopData {0, 1} φ) {d : FpSpace p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    rangeSInf W ι φ = entropyFiltration W (linearForm p ι d) ⊞₂ negCoordinateFiltration W (cardLeMul p ι {0, 1}) := by
  rw [rangeSInfIdentity hφ, formsInProof_2, formsIdentity_2 hd]
  rintro d' ⟨sub, ker⟩
  have finsuppEqAdd : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [finsuppEqAdd] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem rangeSInfIdentity_2 : rangeSInf W ι (coordFunctional p 0 + coordFunctional p 1) ⊞₂ rangeSInf W ι (coordFunctional p 1) =
    rangeSInf W ι (coordFunctional p 0) ⊞₂ rangeSInf W ι (coordFunctional p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : LowStepFtopData {0, 1} (coordFunctional p 0) := (finsuppSingleEqOfNe 0).mono (by simp)
  have w₁ : LowStepFtopData {0, 1} (coordFunctional p 1) := (finsuppSingleEqOfNe 1).mono (by simp)
  have w₂ : LowStepFtopData {0, 1} (coordFunctional p 0 + coordFunctional p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have topInProof := submoduleSize_3 (W := W) (cardLeMul p ι {0, 1})
  have valueEqZero_32 := (boxMidIdentityEq _ _).trans topInProof
  have par : ∀ {d : FpSpace p}, d.support ⊆ {0, 1} → RadialMetricAction.IdealIndRenameBindData _ _ (entropyFiltration W (linearForm p ι d)) := fun hd =>
    IdealIndRenameBindData.symm ((topInProof.sEqStep _).1 (locRenamingZIdentity hd).comapBound)
  have valuationDistinct_2 : ∀ {d d' : FpSpace p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (entropyFiltration W (linearForm p ι d) ⊞₂ negCoordinateFiltration W (cardLeMul p ι {0, 1})) ⊞₂ (entropyFiltration W (linearForm p ι d') ⊞₂ negCoordinateFiltration W (cardLeMul p ι {0, 1})) =
      entropyFiltration W (linearForm p ι d) ⊞₂ entropyFiltration W (linearForm p ι d') ⊞₂ negCoordinateFiltration W (cardLeMul p ι {0, 1}) ⊞₂ negCoordinateFiltration W (cardLeMul p ι {0, 1}) :=
    fun hd hd' => by
      rw [← IdealIndRenameBindData.elimInProof valueEqZero_32 (IdealIndRenameBindData.box valueEqZero_32 (par hd) (matrixIdentitySmul valueEqZero_32)) (par hd'), boxMidIdentityEq _ (entropyFiltration W _),
        ← IdealIndRenameBindData.elimInProof valueEqZero_32 (par hd') (par hd), boxMidIdentityEq (entropyFiltration W _) (entropyFiltration W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [rangeSInfIdentity_6 w₂ ⟨s₂, by simp [e, coordFunctional]⟩, rangeSInfIdentity_6 w₁ ⟨s₀, by simp [e, coordFunctional]⟩,
    rangeSInfIdentity_6 w₀ ⟨s₁, by simp [e, coordFunctional]⟩, valuationDistinct_2 s₂ s₀, valuationDistinct_2 s₁ s₀, addIdentity_276 indep, ← neg_one_smul (ZMod p) (e p 1),
    mulEqMvPolynomial, mulIdentity_214 (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, coordFunctional] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, coordFunctional] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, coordFunctional] using h)]
      module⟩

def rootIff_2 (W : ResidueGaussianGeometry p) [W.IsDense] (ι : ℕ ↪ ℕ) : PointHyperplaneModel (arithmeticActionImpl W ι) where
  F d := entropyFiltration W (linearForm p ι d)
  H := rangeSInf W ι
  smul_F g d _ := by rw [arithmeticActionIdentity_80, locIdentity _ (locInProof_8 d), locIdentity_11]
  smul_H g _ hφ := rangeSInfIdentity_4 g hφ
  F_smul c d hc := by rw [mulEqMvPolynomial, mulIdentity_214 hc]
  H_smul _ φ hc := rangeSInfIdentity_3 hc φ
  mean := (matrixCondition (locInProof_8 _)).eNNRealLeBall
  antipodal := by
    rw [submoduleSizeIdentity_13, rangeSInfIdentity_5]
    exact submoduleSize_3 _
  conePairing_F_F_eq_zero := (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 (finTwoArrowEquivLinearIndependent linearIndependentZMod_3)).2.2).2
  conePairing_F_H_eq_zero := by
    rw [rangeSInfIdentity_5]
    exact matrixEqZero_6 (disjointInProof_4 ι (by simp)) (matrixCondition (locInProof_8 _))
      (locRenamingZIdentity Finsupp.support_single_subset) (leTopMatrixCondition _)
  conePairing_H_H_eq_zero := by
    rw [rangeSInfIdentity_5, rangeSInfIdentity_5]
    exact matrixEqZero_6 (disjointInProof_4 ι (by simp)) (matrixCondition_11 _) (leTopMatrixCondition _) (leTopMatrixCondition _)
  box_F_add_self_left := addIdentity_276 linearIndependentZMod_3
  box_H_add_self_left := rangeSInfIdentity_2
end DupNamespaceIsDenseTheory

end ArithmeticProofFramework.ResidueGeometry
