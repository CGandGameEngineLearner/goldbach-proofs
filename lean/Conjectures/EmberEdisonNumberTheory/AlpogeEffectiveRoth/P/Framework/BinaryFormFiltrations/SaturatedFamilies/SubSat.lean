module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.OtherEqOfForallGeIff
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

theorem nodeLabEq {D : Data M k} {D' : Data M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hR0Impl : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.sections n = D.sections n := by
  have node : ∀ v, freeAlgebraLePow (D'.g (e v)) (lab D' (e v)) n = freeAlgebraLePow (D.g v) (lab D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : lab D' (e v) = lab D v := funext fun j => by
      rw [lab, lab, hz, L2Filtration.natAbsEqStep, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, hgMatrixEq_2 (D.det v) (D'.det _) hc (monotoneLab D v)]
  have free : ∀ w ∉ Set.range e, freeAlgebraLePow (D'.g w) (lab D' w) n = ⊤ := fun w hw =>
    topIdentity_24 (D'.det w) (fun j => by rw [lab, h0 w hw, hR0Impl w hw]; exact L2Filtration.constEqTop_2 (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem matrixIdentity_813 {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.sections n = (D.sections n).map (symPowMatrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [ValCastSuccValSuccTheory.matrixEqComapSubmodule_2, Data.sections, Data.sections, FiniteMassSubmoduleSystem.comap_iInfImpl]
  refine iInf_congr fun v => ?_
  rw [← ValCastSuccValSuccTheory.matrixEqComapSubmodule_2, Sub.hIdentity, hg, hz, hR, matrixIdentity_16]

theorem appIdentity_35 {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.saturatedHullFamily e e' = φ.app _ (D.saturatedHullFamily e e') := by
  have gam : ∀ n, D'.sections n = φ.app _ (D.sections n) := fun n => by
    rw [Data.sections, Data.sections, hφ.appIdentity_17]
    refine iInf_congr fun v => ?_
    rw [φ.app_map, hg, hR, piSubspace, piSubspace, hφ.appIdentity_17]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.app_comap _ _).symm)
  have hAppIdentity_5 : ∀ n n', D'.generatedSections n n' = φ.app _ (D.generatedSections n n') := fun n n' => by
    rw [Data.generatedSections, Data.generatedSections, hφ.appIdentity_7]
    exact iSup_congr fun i => by rw [φ.app_map, gam]
  have range : D'.sumR = D.sumR := by rw [Data.sumR, hR, Data.sumR]
  have dEqMul : D'.vanishingPoly = D.vanishingPoly := by rw [Data.vanishingPoly, hg, hR, Data.vanishingPoly]
  rw [Data.saturatedHullFamily, Data.saturatedHullFamily, φ.app_comap, ← hAppIdentity_5, range, dEqMul]

theorem labLe {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D'.z v).step a) (n : ℕ) : (D.sections n).subInProof_3 f ≤ D'.sections n := by
  refine iffSub_2.2 fun x hx => arithmeticActionIff_2.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := arithmeticActionIff_2.1 hx v
  refine ⟨fun j => f.1 (y j), (iffEquivIdentity _ _).2 fun j => ?_, by rw [hg, arithmeticActionIdentity_32]⟩
  rw [lab, hR]
  exact hz v _ ⟨_, (iffEquivIdentity _ _).1 hy j, rfl⟩

def subSat (f : M.toSubmoduleSystem.subalgebraEnd) (𝔟 : SaturatedFamily M) : SaturatedFamily M :=
  ⟨fun e => (𝔟.b e).subInProof_18 f, fun α β e h => Sub.ext fun x => by
    rw [submoduleSystemIffArithmeticAction, iffIffSub_2, iffIffSub_2, ← 𝔟.sat α β e h, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_32]⟩

theorem iSupMonoTransLeLe {f : M.toSubmoduleSystem.subalgebraEnd} {𝔟 limInProof_3 : SaturatedFamily M} (h : ∀ e, (𝔟.b e).subInProof_3 f ≤ limInProof_3.b e) (p : K × K) :
    (𝔟.fiber p).subInProof_3 f ≤ limInProof_3.fiber p := by
  rw [SaturatedFamily.fiber, FiniteMassSubmoduleSystem.subIdentity_11]
  exact iSup_mono fun e => (subtypeSubmoduleEq f _ _).trans_le (Sub.monoIdentity _ (h e))

theorem algebraMapIff_31 (γ : GL (Fin 2) K) {𝔟 limInProof_3 : SaturatedFamily M} : 𝔟.algebraMapInProof_7 γ ≤ limInProof_3 ↔ 𝔟 ≤ limInProof_3.algebraMapInProof_7 γ⁻¹ :=
  forall_congr' fun e => comapSubmoduleIff.trans (by
    change _ ↔ _ ≤ (limInProof_3.b e).map _
    rw [ValCastSuccValSuccTheory.matrixEqComapSubmodule_2, inv_inv])

variable [Infinite K]

theorem stepIdentity_39 {D : Data M k} {D' : Data M k'} {q : ℤ} (hG : ∀ n, D'.sections n = D.sections n)
    (hR : (D'.sumR : ℤ) = D.sumR + q) (a : ℝ) : D'.saturatedFiltration.step (a + q) = D.saturatedFiltration.step a := by
  have idx : D'.sectionCoeffCountAt (a + q) = D.sectionCoeffCountAt a := by
    rw [Data.sectionCoeffCountAt, Data.sectionCoeffCountAt, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.saturatedHull (D'.sectionCoeffCountAt (a + q)) = D.saturatedHull (D.sectionCoeffCountAt a)
  rw [idx, eqOfForallGeIffEq (hG _)]

theorem algebraMapIdentity_98 {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.saturatedHull e = (D.saturatedHull e).algebraMapInProof_7 γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [algebraMapIff_31, iffLeRfl, iffLeRfl, matrixIdentity_813 γ hg hz hR, comapSubmoduleIff]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [ValCastSuccValSuccTheory.matrixEqComapSubmodule_2, inv_inv]

theorem lLeSubSatLe {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.saturatedHullFamily e e').subInProof_3 f ≤ D'.saturatedHullFamily e e' :=
  (galoisConnectionSub f).l_le (D.isSaturatedBound (𝔟 := subSat f (D'.saturatedHull e))
    ((galoisConnectionSub f).le_u ((labLe hg hR hz e).trans (D'.leRflMonotoneLe le_rfl))) e')

theorem stepBoundInProof_27 {f : M.toSubmoduleSystem.subalgebraEnd} {D D' : Data M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.saturatedFiltration.step a).b e).subInProof_3 f ≤ (D'.saturatedFiltration.step a).b e := by
  obtain ⟨R, h, h'⟩ := existsMaxInt D D'
  rw [← dataEqStep D R h, ← dataEqStep D' R h']
  exact lLeSubSatLe (D := dataInProof_4 D R h) (D' := dataInProof_4 D' R h') hg rfl hz _ e

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
