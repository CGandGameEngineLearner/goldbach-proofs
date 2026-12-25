module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section leIffLe_2
variable {b a : M.Sub Unit} {h : b ≤ a}

def aevalEqZero_3 (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : M.Sub ι := (up ι).symm (CompleteMeasuredSubmoduleSystem.lift T)

theorem liftIdentity_13 (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : up ι (aevalEqZero_3 T) = CompleteMeasuredSubmoduleSystem.lift T := (up ι).apply_symm_apply _
theorem valuationLeOne_8 {S T : (M.relDistinctSubmoduleSystem b a h).Sub ι} : aevalEqZero_3 S ≤ aevalEqZero_3 T ↔ S ≤ T := (up ι).symm.le_iff_le.trans CompleteMeasuredSubmoduleSystem.liftIff
theorem injectiveSub : Function.Injective (aevalEqZero_3 : (M.relDistinctSubmoduleSystem b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (valuationLeOne_8.1 e.le) (valuationLeOne_8.1 e.ge)
theorem symmApplyEqSubEq (S : M.Sub ι) : aevalEqZero_3 (subInProof_31 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (orderIsoMapSupEq h S)
theorem aboveIdentity_2 (S T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 (S ⊓ T) = aevalEqZero_3 S ⊓ aevalEqZero_3 T :=
  (congrArg (up ι).symm (CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank S T)).trans ((up ι).symm.map_inf _ _)
theorem aboveIdentity (S T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 (S ⊔ T) = aevalEqZero_3 S ⊔ aevalEqZero_3 T :=
  (congrArg (up ι).symm (CompleteMeasuredSubmoduleSystem.liftIdentity_3 S T)).trans ((up ι).symm.map_sup _ _)
theorem subIdentity_7 (t : Matrix κ ι R) (S : (M.relDistinctSubmoduleSystem b a h).Sub ι) :
    aevalEqZero_3 (S.map t : (M.relDistinctSubmoduleSystem b a h).Sub κ) = (aevalEqZero_3 S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.liftIdentity t S).trans <| by rw [OrderIso.map_sup, mapMatrixIdentity_4, powLeAdd_3, liftIdentity_13]
theorem maximalIdealIff_2 {T : (M.relDistinctSubmoduleSystem b a h).Sub ι} {x} : x ∈ (aevalEqZero_3 T).1 ↔ (fun p => x p.1) ∈ (CompleteMeasuredSubmoduleSystem.lift T).1 :=
  iffSub_4
theorem leIffLeLiftIdentityLe_2 (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : b.pow ι ≤ aevalEqZero_3 T :=
  (up ι).le_iff_le.1 (by rw [powLeAdd_3, liftIdentity_13]; exact subIdentityBotLeLe T)
theorem leIffLeLiftIdentityLe (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [powLeAdd_3, liftIdentity_13]; exact leTopSubIdentityLe T)
theorem sIdentity_46 {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) : aevalEqZero_3 (subInProof_31 h ι S) = S := by
  rw [symmApplyEqSubEq, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem tIdentity_5 (T : (M.relDistinctSubmoduleSystem b a h).Sub ι) : subInProof_31 h ι (aevalEqZero_3 T) = T :=
  injectiveSub (sIdentity_46 (leIffLeLiftIdentityLe_2 T) (leIffLeLiftIdentityLe T))

theorem sIdentityEq_5 (c : Set.Icc b a) : aevalEqZero_3 (subInProof_31 h Unit c.1) = c.1 :=
  sIdentity_46 ((nIdentity b).le.trans c.2.1) (c.2.2.trans (nIdentity a).ge)

theorem iffSubtypeCoeLeCoe {c d : Set.Icc b a} : subInProof_31 h Unit c.1 ≤ subInProof_31 h Unit d.1 ↔ c ≤ d := by
  rw [← valuationLeOne_8, sIdentityEq_5, sIdentityEq_5, Subtype.coe_le_coe]

def iccSub (h : b ≤ a) : Set.Icc b a ≃o (M.relDistinctSubmoduleSystem b a h).Sub Unit where
  toFun c := subInProof_31 h Unit c.1
  invFun T := ⟨aevalEqZero_3 T, (nIdentity b).ge.trans (leIffLeLiftIdentityLe_2 T), (leIffLeLiftIdentityLe T).trans (nIdentity a).le⟩
  left_inv c := Subtype.ext (sIdentityEq_5 c)
  right_inv := tIdentity_5
  map_rel_iff' := iffSubtypeCoeLeCoe

theorem iccSubIdentity_2 [Fact (b ≤ a)] (c : Set.Icc b a) : val (iccSub h c) = val c := by
  refine (subIdentity_21 h c.1).trans ?_
  rw [nIdentity, nIdentity, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem iccSubIdentity_3 [Fact (b ≤ a)] (S : M.Sub Unit) : iccSub h (L2Filtration.isLocalRingResidueField b a S) = subInProof_31 h Unit S := by
  refine injectiveSub ((symmApplyEqSubEq (S ⊓ a ⊔ b)).trans ?_)
  rw [symmApplyEqSubEq, nIdentity, nIdentity, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem iccSubIdentity [Fact (b ≤ a)] (x : M.F) : topIdentityBotIdentity h x =
    L2Filtration.mapRankPreserving ⟨iccSub h, (iccSub h).monotone⟩ iccSubIdentity_2 (iccSub h).map_top (L2Filtration.finrankBound b a x) :=
  L2Filtration.ext (funext fun c => (iccSubIdentity_3 (x.step c)).symm)
end leIffLe_2

end ArithmeticProofFramework.MapRelIffMapInfTheory
