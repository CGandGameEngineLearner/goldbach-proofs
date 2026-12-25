module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ClosedAppSubAppDataTriv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.FinrankLeMinpoly
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.UnivLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.HzBox

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
open RadialMetricAction FiniteMassSubmoduleSystem SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def ReadCondition_2 (a b : M.F) (e : M.toSubmoduleSystem.subalgebraEnd) : Prop := e * e = e ∧ ∀ U, L2Filtration.PairingsCancelAt a b U → U.subInProof_3 e ≤ U

def SubalgebraEndTopIntIdemData (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, ReadCondition_2 a b e → S.subInProof_3 e ≤ S

theorem subInProof_142 : SubalgebraEndTopIntIdemData a b (⊥ : M.Sub ι) := fun e _ => (subEqBot_5 e).le

theorem SubalgebraEndTopIntIdemData.submoduleEqTop {S T : M.Sub ι} (hS : SubalgebraEndTopIntIdemData a b S) (hT : SubalgebraEndTopIntIdemData a b T) : SubalgebraEndTopIntIdemData a b (S ⊔ T) := fun e he =>
  (lSupEq e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem scalarColumnImage_2 (v : ι → K) {U : M.Sub Unit} (hU : L2Filtration.PairingsCancelAt a b U) : SubalgebraEndTopIntIdemData a b (U.columnImage v) := fun e he =>
  (subtypeSubmoduleEq e _ U).trans_le (monoIdentity _ (he.2 U hU))

theorem topEqStep_3 (h : L2Filtration.IsOpposite a b) (t : ℝ) : ∃ e, ReadCondition_2 a b e ∧ subInProof_3 e ⊤ = a.step t := by
  have comm : L2Filtration.TopComapBoundConstData (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.constSmul, h.constSmulConst⟩⟩
  obtain ⟨C, cell, comapBound⟩ := comm.cellIff
  obtain ⟨e, -, inter, -, image, intermediateFieldAlgebraicNumbers⟩ := submoduleSystemLeS C
  have measurableGtENNReal : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (intermediateFieldAlgebraicNumbers U).1 (comapBound U fun _ => hU) _ measurableGtENNReal⟩, (image _ measurableGtENNReal).trans (cell () t).1⟩
  rw [← inter _ _ measurableGtENNReal measurableGtENNReal, Set.inter_self]

theorem memImageEq {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toSubmoduleSystem.subalgebraEnd} (he : e * e = e)
    (image : subInProof_3 e ⊤ = c') {S T : M.Sub ι} (hS : S.subInProof_3 e ≤ S) (hT : T.subInProof_3 e ≤ T) :
    subInProof_31 h ι S ⊓ subInProof_31 h ι T = subInProof_31 h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [aevalMemSubmodule_3, ← image, subIff_15 he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have negLeNegTransLt : subInProof_31 h ι T ≤ subInProof_31 h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (iffSupLeIffAndIffLeft h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ negLeNegTransLt).trans ?_) ((subInProof_31 h ι).mono.map_inf_le S T)
  rw [← leInfSubmoduleSystemEq h le_sup_right, iffSupLeIffAndIffLeft]
  rintro x ⟨⟨hxS, hxTImpl⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 hxTImpl
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have statement_eq_proof_type : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (iffSub_2.1 hS _ hxS), ?_⟩,
    sub_mem hxc (spanBound_2 h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [statement_eq_proof_type]
  exact sub_mem ht (iffSub_2.1 hT _ ht)

theorem mulOneAIdentityEq (h : L2Filtration.IsOpposite a b) (C : M.SubAntiAntitoneCastSuccLeSuccData) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : SubalgebraEndTopIntIdemData a b S) (hT : SubalgebraEndTopIntIdemData a b T) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) = rank (S ⊓ T) := by
  have hReadConditionIdentity : ∀ j, ∃ e, ReadCondition_2 a b e ∧ subInProof_3 e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (aIdentity_4 U).le⟩, aIdentity_4 ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (botIdentity U).trans_le bot_le⟩, botIdentity ⊤⟩
    · exact topEqStep_3 h t
  rw [← C.valueNonnegPolynomialLe.rank_app ι (S ⊓ T), ← inf_idem (C.valueNonnegPolynomialLe.app ι (S ⊓ T))]
  refine (C.mulOneAIdentityEq S T).trans (Eq.trans ?_ (C.mulOneAIdentityEq _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := hReadConditionIdentity j.succ
  rw [inf_idem, memImageEq _ he.1 image (hS e he) (hT e he)]

theorem existsSub_8 (a : M.F) : ∃ (N : FiniteMassSubmoduleSystem.{0} K) (d : LaxHom M N) (a' : N.F), TopComapBoundLowIdentityCastSuccLe d a a' ∧
    ∀ b, L2Filtration.IsOpposite a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), SubalgebraEndTopIntIdemData a b S → SubalgebraEndTopIntIdemData a b T →
      d.app ι (S ⊔ T) = d.app ι S ⊔ d.app ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, grImpl, -⟩ := ultrafilterLeAtTop M a (ClosedAppSubAppData.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', grImpl, fun b h ι _ S T hS hT => ?_⟩
  set d := U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe
  have meet : rank (d.app ι S ⊓ d.app ι T) = rank (S ⊓ T) := by
    rw [U.idealInclusionIdentity_8, U.idealInclusionIdentity_8, ← U.idealInclusionIdentity_2, U.idealInclusionIdentity_3]
    exact (congrArg _ (funext fun i => mulOneAIdentityEq h (C i) (hC i) hS hT)).trans (tendstoGtEqC _)
  refine (RealValuedLattice.aEqB_3 ((d.app ι).mono.le_map_sup S T) ?_).symm
  have := rank_sup_add_rank_inf (d.app ι S) (d.app ι T)
  rw [subCardEq, subCardEq, d.rank_app]
  rw [meet, d.rank_app, d.rank_app] at this
  linarith [rank_sup_add_rank_inf S T]

theorem scalarColumnImageNeIff {v : ι → K} (hvImpl : v ≠ 0) (U : M.Sub Unit) : rank (M := M) (U.columnImage v) = rank U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hvImpl
  refine subInfBotEq (comapSubmoduleEqBot (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem scalarColumnImageIdentity_11 (d : LaxHom M N) (v : ι → K) (U : M.Sub Unit) : d.app ι (U.columnImage v) = (d.app Unit U).columnImage v := by
  refine (RealValuedLattice.aEqB_3 (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | hvImpl
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, matrixEqBot, matrixEqBot, d.subEqBot_9]
  · exact ((d.rank_app ι _).trans ((scalarColumnImageNeIff hvImpl U).trans ((d.rank_app Unit U).symm.trans (scalarColumnImageNeIff hvImpl _).symm))).le

section Sum
variable {d : LaxHom M N} (sup : ∀ S T : M.Sub ι, SubalgebraEndTopIntIdemData a b S → SubalgebraEndTopIntIdemData a b T → d.app ι (S ⊔ T) = d.app ι S ⊔ d.app ι T)
include sup

theorem scalarColumnImageIdentity_12 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, L2Filtration.PairingsCancelAt a b (U i)) :
    SubalgebraEndTopIntIdemData a b (⨆ i, (U i).columnImage (v i) : M.Sub ι) ∧
      d.app ι (⨆ i, (U i).columnImage (v i)) = ⨆ i, ((d.app Unit (U i)).columnImage (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨subInProof_142, d.subEqBot_9⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(scalarColumnImage_2 _ (hU i)).submoduleEqTop ih.1, by rw [sup _ _ (scalarColumnImage_2 _ (hU i)) ih.1, ih.2, scalarColumnImageIdentity_11]⟩
end Sum

section submoduleCompletion
variable {d : LaxHom M N} {a' : N.F} (grImpl : TopComapBoundLowIdentityCastSuccLe d a a') (h : L2Filtration.IsOpposite a b)
include grImpl h

theorem topDistIdentityEq : d.mapFiltration b = a' := by
  have topInProof : L2Filtration.IsOpposite (d.mapFiltration a) (d.mapFiltration b) :=
    d.supComm h (L2Filtration.distIdentity_50 _ _ _ ((matrixIdentity _ _).trans ((grImpl.lowIdentity b).trans (matrixIdentity _ _))))
  exact grImpl.topInProof.equivEqZero (grImpl.comapBound b) grImpl.topInProof.constSmulConst (Eq.trans topInProof.symm (Eq.symm grImpl.topInProof.symm))

theorem topMatrixIdentityEq {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps a b y) : d.mapFiltration (y ⊞₂ b) = d.mapFiltration y ⊞₂ a' := by
  rw [d.continuousContinuousEq, topDistIdentityEq grImpl h]
  rw [topDistIdentityEq grImpl h, grImpl.topInProof.matrixIdentity_61 (grImpl.comapBound y), grImpl.lowIdentity, h.matrixIdentity_61 hy]
end submoduleCompletion

theorem submoduleSystemSub_7 {a b b' : M.F} (h : L2Filtration.IsOpposite a b) (h' : L2Filtration.IsOpposite a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b' (x i))
    (hy : ∀ k, L2Filtration.PairingsCancelOnSteps a b (y k) ∧ L2Filtration.PairingsCancelOnSteps a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    rank (M := M) ((⨆ i, columnImage (v i) ((x i).step (α i))) ⊔ (⨆ k, columnImage (v' k) ((y k ⊞₂ b).step (β k)))) =
    rank (M := M) ((⨆ i, columnImage (v i) ((x i).step (α i))) ⊔ (⨆ k, columnImage (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', grImpl, sup⟩ := existsSub_8 a
  have read : ∀ c, L2Filtration.IsOpposite a c → (∀ i, L2Filtration.PairingsCancelOnSteps a c (x i)) → (∀ k, L2Filtration.PairingsCancelOnSteps a c (y k)) →
      rank (M := M) ((⨆ i, columnImage (v i) ((x i).step (α i))) ⊔ (⨆ k, columnImage (v' k) ((y k ⊞₂ c).step (β k)))) =
      rank (M := N) ((⨆ i, columnImage (v i) ((d.mapFiltration (x i)).step (α i))) ⊔
        (⨆ k, columnImage (v' k) ((d.mapFiltration (y k) ⊞₂ a').step (β k)))) := fun c hc cardBound_4 grpOverEqSpan => by
    obtain ⟨hAddIdentity_51, e₁⟩ := scalarColumnImageIdentity_12 (sup c hc ρ) v fun i => cardBound_4 i (α i)
    obtain ⟨hSupStep, e₂⟩ := scalarColumnImageIdentity_12 (sup c hc ρ) v' fun k => hc.stepInProof (grpOverEqSpan k) hc.constSmulConst (β k)
    rw [← d.rank_app, sup c hc ρ _ _ hAddIdentity_51 hSupStep, e₁, e₂]
    simp only [← d.stepEqApp, topMatrixIdentityEq grImpl hc (grpOverEqSpan _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
