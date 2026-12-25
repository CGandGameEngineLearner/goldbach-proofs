module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.IccSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.DistBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

structure AppSubMatrixAppData (M N : FiniteMassSubmoduleSystem.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  appIdentity_3 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  evalBoundInProof : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → FiniteMassSubmoduleSystem.rank (app ι A) - FiniteMassSubmoduleSystem.rank (app ι B) ≤ FiniteMassSubmoduleSystem.rank A - FiniteMassSubmoduleSystem.rank B
  appEqBot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem AppSubMatrixAppData.appBound_4 (π : AppSubMatrixAppData M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.comap t) ≤ (π.app κ B).comap t :=
  SubmoduleSystem.Sub.comapSubmoduleIff.1 ((π.kroneckerMapApplyOneApplyEq t _).ge.trans ((π.app κ).mono (SubmoduleSystem.Sub.comapSubmoduleLeB t B)))
private theorem AppSubMatrixAppData.appIdentity_7 (π : AppSubMatrixAppData M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.appIdentity_3 (π.appEqBot ι)
private theorem AppSubMatrixAppData.appBound_2 (π : AppSubMatrixAppData M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (piSubspace A) ≤ piSubspace A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.appBound_4 _ _).trans (SubmoduleSystem.Sub.monotoneSetoid _ (h j)))
private theorem AppSubMatrixAppData.appBound_6 (π : AppSubMatrixAppData M N) {k : ℕ} {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.saturatedHullFamily e e') ≤ D'.saturatedHullFamily e e' := by
  have gam : ∀ e, π.app _ (D.sections e) ≤ D'.sections e := fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.kroneckerMapApplyOneApplyEq _ _).trans_le ?_)
    rw [hg, hR]
    exact SubmoduleSystem.Sub.monoIdentity _ (π.appBound_2 fun j => hz v _)
  have hAppIdentity_5 : ∀ e e', π.app _ (D.generatedSections e e') ≤ D'.generatedSections e e' := fun e e' =>
    (π.appIdentity_7 _).trans_le (iSup_mono fun i => (π.kroneckerMapApplyOneApplyEq _ _).trans_le (SubmoduleSystem.Sub.monoIdentity _ (gam e)))
  have hCardLeR : D'.sumR = D.sumR := by rw [Data.sumR, Data.sumR, hR]
  have hl : D'.vanishingPoly = D.vanishingPoly := by rw [Data.vanishingPoly, Data.vanishingPoly, hg, hR]
  rw [Data.saturatedHullFamily, Data.saturatedHullFamily, hCardLeR, hl]
  exact (π.appBound_4 _ _).trans (SubmoduleSystem.Sub.monotoneSetoid _ (hAppIdentity_5 _ _))
private theorem filterLePow [Infinite K] {k : ℕ} (D : Data M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p := by
  refine ⟨{ D with R := R, int := fun v => (D.int v).mono (hR v) }, rfl, rfl, rfl, fun p => ?_⟩
  simpa using natAbsIdentity_4 D { D with R := R, int := fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
theorem AppSubMatrixAppData.appLeStep [Infinite K] (π : AppSubMatrixAppData M N) {k : ℕ} (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.saturatedFiltration.fiber p).step a) ≤ (D'.saturatedFiltration.fiber p).step a := by
  obtain ⟨E, AevalCondition_6, SubmoduleSubalgebraMonoConditionData, hMatrix_22, hAevalConditionLeSupLeft⟩ := filterLePow D (R := D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E', hLeSupRight, hLeSupRight_4, hLeSupRight_3, hLeSupRight_2⟩ := filterLePow D' (R := D.R ⊔ D'.R) fun v => le_sup_right
  have hR : E'.R = E.R := hLeSupRight_3.trans hMatrix_22.symm
  have idx : E'.sectionCoeffCountAt a = E.sectionCoeffCountAt a := by rw [Data.sectionCoeffCountAt, Data.sectionCoeffCountAt, Data.sumR, Data.sumR, hR]
  rw [← hAevalConditionLeSupLeft, ← hLeSupRight_2, Data.stepIdentity_4, Data.stepIdentity_4, idx, Data.isSaturatedIdentity _ _ hp, Data.isSaturatedIdentity _ _ hp, π.kroneckerMapApplyOneApplyEq]
  exact SubmoduleSystem.Sub.monoIdentity _ (π.appBound_6 (by rw [AevalCondition_6, hLeSupRight, hg]) hR (by rwa [SubmoduleSubalgebraMonoConditionData, hLeSupRight_4]) _ _)

abbrev sNeMass (A B : M.Sub Unit) (h : B ≤ A) : FiniteMassSubmoduleSystem.{0} K := M.toCompleteMeasuredSubmoduleSystem.sNeMass A B h (FiniteMassSubmoduleSystem.relDistinct _ _)
private theorem submoduleSystemSubGt_3 (ι : Type) [Fintype ι] (A : M.Sub Unit) : (piSubspace fun _ : ι => A) = A.pow ι :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans SubmoduleSystem.Sub.aevalMemSubmodule_3.symm
private theorem submoduleSystemIff_6 {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ SubmoduleSystem.submoduleInProof_129 A B (FiniteMassSubmoduleSystem.subInProof_31 h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ piSubspace fun _ => A) ⊔ piSubspace fun _ => B).1 := by
  rw [submoduleSystemSubGt_3, submoduleSystemSubGt_3, ← MapRelIffMapInfTheory.symmApplyEqSubEq (h := h), MapRelIffMapInfTheory.maximalIdealIff_2]
  rfl
theorem subgroupEquivEqApp (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (sNeMass A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ SubmoduleSystem.submoduleInProof_129 A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ piSubspace fun _ => A) ⊔ piSubspace fun _ => B).1 :=
  ⟨FiniteMassSubmoduleSystem.subInProof_31 h, fun _ _ => submoduleSystemIff_6 h⟩
def finrankBound (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (sNeMass A B h).Sub ι :=
  (subgroupEquivEqApp A B h).choose ι
theorem isLocalRingIffValuation_2 (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : finrankBound A B h ι = FiniteMassSubmoduleSystem.subInProof_31 h ι :=
  OrderHom.ext _ _ (funext fun S => CompleteMeasuredSubmoduleSystem.injectiveGtCommute (SubmoduleSystem.Sub.ext fun x =>
    ((subgroupEquivEqApp A B h).choose_spec ι S x).trans (submoduleSystemIff_6 h S x).symm))
theorem finrankBoundIdentity (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (finrankBound A B h ι S) =
    FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => A) - FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => B) := by
  rw [isLocalRingIffValuation_2, submoduleSystemSubGt_3, submoduleSystemSubGt_3]
  exact FiniteMassSubmoduleSystem.subIdentity_21 h S
theorem surjectiveFinrankBound (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (finrankBound A B h ι) := by
  rw [isLocalRingIffValuation_2]
  exact FiniteMassSubmoduleSystem.surjectiveInProof_9 h
theorem finrankBoundGt_5 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsL2Filtration fun a => finrankBound A B h Unit (x.step a) := by
  rw [isLocalRingIffValuation_2]
  exact (FiniteMassSubmoduleSystem.topIdentityBotIdentity h x).stepInProof_4
def constantCoeffMemRange (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (sNeMass A B h).F := (finrankBoundGt_5 A B h x).toL2Filtration
theorem stepSubEq (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : constantCoeffMemRange A B h x = FiniteMassSubmoduleSystem.topIdentityBotIdentity h x :=
  L2Filtration.ext (funext fun a => congrArg (fun r => r (x.step a)) (isLocalRingIffValuation_2 A B h Unit))
theorem matrixIdentity_347 (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (constantCoeffMemRange A B h x).firstMoment = conePairing (L2Filtration.ofLatticeElement A) x - conePairing (L2Filtration.ofLatticeElement B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [stepSubEq, ← L2Filtration.finrankBoundEqMatrix]
  exact (congrArg L2Filtration.firstMoment (MapRelIffMapInfTheory.iccSubIdentity x)).trans (L2Filtration.measurableSndEq _ _ _ _)
theorem distBound_96 (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (constantCoeffMemRange A B h x) (constantCoeffMemRange A B h y) ≤ dist x y := by
  rw [stepSubEq, stepSubEq]
  exact ((FiniteMassSubmoduleSystem.lipschitzWithInProof_7 h).dist_le_mul x y).trans_eq (by simp)
theorem appEqFinrankBound (B : M.Sub Unit) :
    ∃ π : AppSubMatrixAppData M (sNeMass ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = finrankBound ⊤ B le_top ι := by
  refine ⟨{
    app := FiniteMassSubmoduleSystem.subInProof_31 le_top
    appIdentity_3 S T := FiniteMassSubmoduleSystem.injectiveSubAboveIdentityEq le_top (le_top.trans SubmoduleSystem.Sub.subEqTop_3.ge)
    kroneckerMapApplyOneApplyEq t S := FiniteMassSubmoduleSystem.leAntisymmSubIdentityEq le_top t (le_top.trans SubmoduleSystem.Sub.subEqTop_3.ge)
    evalBoundInProof {ι} _ S T l := ?_
    appEqBot := FiniteMassSubmoduleSystem.botIdentity_5 le_top }, fun ι _ => (isLocalRingIffValuation_2 ⊤ B le_top ι).symm⟩
  have mono : FiniteMassSubmoduleSystem.rank (M := M) (T ⊓ B.pow ι) ≤ FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ B.pow ι) :=
    FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (FiniteMassSubmoduleSystem.subIdentity_21 le_top S) (FiniteMassSubmoduleSystem.subIdentity_21 le_top T)).trans_le ?_
  rw [SubmoduleSystem.Sub.subEqTop_3, inf_top_eq, inf_top_eq]
  linarith
theorem subIdentity_56 (A : M.Sub Unit) : ∃ π : AppSubMatrixAppData (sNeMass A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (finrankBound A ⊥ bot_le ι S) = S ⊓ piSubspace fun _ => A := by
  have above : ∀ ι [Fintype ι] (S : M.Sub ι), MapRelIffMapInfTheory.aevalEqZero_3 (FiniteMassSubmoduleSystem.subInProof_31 (bot_le : ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [MapRelIffMapInfTheory.symmApplyEqSubEq, SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq]
  have len : ∀ ι [Fintype ι] (T : (M.relDistinctSubmoduleSystem ⊥ A bot_le).Sub ι), FiniteMassSubmoduleSystem.rank (MapRelIffMapInfTheory.aevalEqZero_3 T) = FiniteMassSubmoduleSystem.rank T := fun ι _ T => by
    obtain ⟨S, rfl⟩ := FiniteMassSubmoduleSystem.surjectiveInProof_9 bot_le T
    rw [above, FiniteMassSubmoduleSystem.subIdentity_21, SubmoduleSystem.Sub.subEqBot_8, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, sub_zero]
  refine ⟨{
    app ι _ := ⟨MapRelIffMapInfTheory.aevalEqZero_3 (h := bot_le), fun _ _ => MapRelIffMapInfTheory.valuationLeOne_8.2⟩
    appIdentity_3 := MapRelIffMapInfTheory.aboveIdentity
    kroneckerMapApplyOneApplyEq t S := (MapRelIffMapInfTheory.subIdentity_7 t S).trans (by rw [SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq]; rfl)
    evalBoundInProof {ι} _ S T _ := (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    appEqBot ι _ := ?_ }, fun ι _ S => ?_⟩
  · exact (congrArg MapRelIffMapInfTheory.aevalEqZero_3 (FiniteMassSubmoduleSystem.botIdentity_5 bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [isLocalRingIffValuation_2, submoduleSystemSubGt_3]
    exact above ι S
private theorem distIdentity_135 (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (constantCoeffMemRange A B h.out x) (constantCoeffMemRange A B h.out y) = dist (L2Filtration.finrankBound B A x) (L2Filtration.finrankBound B A y) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [stepSubEq, stepSubEq, L2Filtration.dist_sq_eq_integral_sq_sub (L2Filtration.finrankBound B A x), ← FiniteMassSubmoduleSystem.haveIBound h.out]
  exact L2Filtration.dist_sq_eq_integral_sq_sub _ _
theorem subLeDist_21 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteMassSubmoduleSystem.rank O ≤ δ →
    dist x y ≤ dist (constantCoeffMemRange ⊤ O le_top x) (constantCoeffMemRange ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := IocSubsetIoiSelfVolumeRealIocOfLeTheory.distBound_110 x y hε
  exact ⟨δ, hδ, fun O hO => (h O hO).trans_eq (by rw [← distIdentity_135])⟩
theorem stepApplyIteEq (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : constantCoeffMemRange A B h (c • x) = c • constantCoeffMemRange A B h x := by
  rw [stepSubEq, stepSubEq]
  refine L2Filtration.ext (funext fun a => ?_)
  change FiniteMassSubmoduleSystem.subInProof_31 h Unit ((c • x).step a) = (c • FiniteMassSubmoduleSystem.topIdentityBotIdentity h x).step a
  simp only [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.zModEqCone, L2Filtration.constEqBot, apply_ite (FiniteMassSubmoduleSystem.subInProof_31 h Unit), FiniteMassSubmoduleSystem.topIdentity_6,
    FiniteMassSubmoduleSystem.botIdentity_5, FiniteMassSubmoduleSystem.stepIdentity_53]
theorem subLeDist_22 (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteMassSubmoduleSystem.rank O ≤ δ →
    dist (constantCoeffMemRange ⊤ O le_top (x ⊞₂ y)) (constantCoeffMemRange ⊤ O le_top x ⊞₂ constantCoeffMemRange ⊤ O le_top y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := subLeDist_21 x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (IocSubsetIoiSelfVolumeRealIocOfLeTheory.distBound_111 (distBound_96 ⊤ O le_top) (stepApplyIteEq ⊤ O le_top) x y).trans ?_
  have isOpenMemTarget := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at isOpenMemTarget
  have short := sub_nonneg.2 (distBound_96 ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]

def FilterDistCondition {I : Type} (𝒰 : Ultrafilter I) {M : I → FiniteMassSubmoduleSystem.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε
def StepIciData {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K} (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end BinaryForms
end ArithmeticProofFramework
