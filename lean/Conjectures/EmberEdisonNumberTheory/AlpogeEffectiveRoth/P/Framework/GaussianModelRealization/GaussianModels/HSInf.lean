module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.LowSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.Closed

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubmoduleSystem.Sub.singleIdentityIff {M : SubmoduleSystem.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submoduleSystemIff (submoduleSystemIffArithmeticAction.trans ?_)
  rw [arithmeticActionIdentity_10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact submoduleSystemIff

namespace SubmoduleSystem.ClosedImpl
variable {M : SubmoduleSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleSystem.ClosedImpl 𝒲)
include c
theorem coneInProof_10 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem comapLinearMap {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [powEqENNReal]
  exact Finset.inf_induction (c.coneInProof_10 ι) c.inf fun _ _ => c.comap _ _ h
end SubmoduleSystem.ClosedImpl

namespace FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16)
include h c c'
theorem supLeInfLeInfRightEq {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSub_16 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (aEqB_4 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := rank_sup_add_rank_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.matrixSub_11 c c' hS hU, h.matrixSub_11 c c' hS' hU,
    h.matrixSub_11 c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.matrixSub_11 c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (rank_sup_add_rank_inf S S')]
  exact le_of_eq (by ring)
theorem leInfMonoIdentityEq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSub_16 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (aEqB_4 (le_inf (monoIdentity t inf_le_left) ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t U)))
    ?_).symm
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.matrixSub_11 c c' hS hU,
    h.matrixSub_11 c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, rank_eq_rank_map_add_rank_inf_ker t S] at h₁
  rw [h.matrixSub_11 c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem comapSubmoduleEqSub_5 (t : Matrix κ ι R) (B : M.Sub κ) : rank (M := M) (B.comap t) =
    rank (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (rank (⊤ : M.Sub ι) - rank (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [rank_eq_rank_map_add_rank_inf_ker t (B.comap t), comapSubmoduleEqSub, inf_eq_right.2 (monotoneSetoid t bot_le), rank_eq_rank_map_add_rank_inf_ker t ⊤, top_inf_eq]
  ring

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

def subInProof_113 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.grImpl.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.framePre S}
def subInProof_118 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.grImpl.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.subInProof_32 ι S}

variable {C}
theorem stepMembership_3 (c : SubmoduleSystem.ClosedImpl 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.oneLeValuation j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.comapLinearMap (hC _))) _ (c.comapLinearMap (hC _))

theorem submoduleSystemClosed_2 (c : SubmoduleSystem.ClosedImpl 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : SubmoduleSystem.ClosedImpl (C.subInProof_113 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.framePreEqBot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (stepMembership_3 c hC j (hS j)) _ (stepMembership_3 c hC j (hS' j)), C.framePreIdentity S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (stepMembership_3 c hC j (hS j)) _ (stepMembership_3 c hC j (hS' j)), C.framePreIdentity_5 S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.comapLinearMap (hC _))), C.framePreIdentity_6 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (stepMembership_3 c hC j (hS j)), C.framePreIdentity_8 t S⟩

theorem singleIdentityIdentity_8 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.oneLeValuation j S).rectProd (C.oneLeValuation j T) = (C.oneLeValuation j S).rectProd T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := singleIdentityIff.1 hx
    choose y hy z hz e using fun i => addIff_3.1 (h₂ i)
    refine addIff_3.2 ⟨fun p => y p.1 p.2, singleIdentityIff.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.lowBound_4 j S (aevalMemSubmodule_3.2 fun i => aevalMemSubmodule_3.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := singleIdentityIff.1 hx
    exact singleIdentityIff.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.oneLeValuation j T)
      ⟨h₂ i, aevalMemSubmodule_3.2 fun k => aevalMemSubmodule_3.1 (C.supLeInfLeRightLe j S (h₁ k)) i⟩⟩
  · exact singleIdentityIff.2 ⟨fun k => C.lowBound_4 j S (aevalMemSubmodule_3.2 fun i => aevalMemSubmodule_3.1 hx (i, k)),
      fun i => C.lowBound_4 j T (aevalMemSubmodule_3.2 fun k => aevalMemSubmodule_3.1 hx (i, k))⟩

theorem singleIdentityEqLow (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.oneLeValuation j S).rectProd T ⊓ C.low (ι × κ) j = (C.low ι j).rectProd T := aEqB fun x => by
  simp only [iffIff, singleIdentityIff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => aevalMemSubmodule_3.2 fun i => aevalMemSubmodule_3.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.lowBound_4 j S (h₁ k), h₂⟩, aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (h₁ p.2) p.1⟩⟩

theorem framePreIdentity_12 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.framePre S).rectProd (C.subInProof_32 κ T) = C.framePre fun j => (C.oneLeValuation j (S j)).rectProd T := C.gIdentity_6 fun x => by
  have e : ∀ j, C.oneLeValuation j ((C.oneLeValuation j (S j)).rectProd T) = (C.oneLeValuation j (S j)).rectProd (C.oneLeValuation j T) := fun j => by
    rw [singleIdentityIdentity_8, oneLeValuation, inf_eq_left.2]
    exact fun y hy => aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (C.supLeInfLeRightLe j _ ((singleIdentityIff.1 hy).1 p.2)) p.1
  rw [framePreIdentity_2, singleIdentityIff, framePreIffMul]
  simp only [e, singleIdentityIff, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.framePreIffMul (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.framePreIffMul (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indepInProof_18 : C.grImpl.Indep (C.subInProof_113 𝒲) (C.subInProof_118 matrixSub_16) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [framePreIdentity_12, framePreLow, framePreLow, botLe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellEqFIff, singleIdentityEqLow, inf_eq_left.2, h _ (stepMembership_3 c hC j (hS j)) _ hT, h _ (c.comapLinearMap (hC _)) _ hT,
    sub_mul]
  exact fun y hy => aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (C.supLeInfLeRightLe j _ ((singleIdentityIff.1 hy).1 p.2)) p.1

include c'
theorem indepHSEq {S S' : M.Sub ι} (hS : S ∈ matrixSub_16 ι) (hS' : S' ∈ matrixSub_16 ι) :
    C.subInProof_32 ι (S ⊔ S') = C.subInProof_32 ι S ⊔ C.subInProof_32 ι S' := by
  rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_2, framePreIdentity_5, ← framePreIdentity_7]
  congr 1
  funext j
  rw [oneLeValuation, oneLeValuation, oneLeValuation, Indep.supLeInfLeInfRightEq h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem monotoneMapInfLeEq_2 {S S' : M.Sub ι} (hS : S ∈ matrixSub_16 ι) (hS' : S' ∈ matrixSub_16 ι) :
    C.subInProof_32 ι (S ⊓ S') = C.subInProof_32 ι S ⊓ C.subInProof_32 ι S' := by
  refine aEqB_4 ((C.subInProof_32 ι).monotone.map_inf_le S S') ?_
  have h₁ := rank_sup_add_rank_inf (C.subInProof_32 ι S) (C.subInProof_32 ι S')
  rw [← indepHSEq h c c' hC hS hS', botLe, botLe, botLe, ← rank_sup_add_rank_inf S S'] at h₁
  rw [botLe]
  linarith
theorem indepInfAssocEq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ matrixSub_16 ι) :
    C.subInProof_32 κ (S.map t) = (C.subInProof_32 ι S).map t := by
  rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_6]
  refine C.framePreIdentity_9 fun j => ?_
  rw [← Indep.leInfMonoIdentityEq h.symm c' c t hS (hC _), oneLeValuation, oneLeValuation, inf_assoc, inf_idem]
theorem comapSubmoduleIdentity_84 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ matrixSub_16 κ) :
    C.subInProof_32 ι (S.comap t) = (C.subInProof_32 κ S).comap t := by
  refine aEqB_4 (C.mapLeCellBound.le_comap t S) ?_
  rw [comapSubmoduleEqSub_5, botLe, comapSubmoduleEqSub_5, ← topIdentity_26, ← indepInfAssocEq h c c' hC t (c'.coneInProof_10 ι),
    ← monotoneMapInfLeEq_2 h c c' hC (c'.map t _ (c'.coneInProof_10 ι)) hS, botLe, botLe, botLe]

theorem submoduleSystemClosed : SubmoduleSystem.ClosedImpl (C.subInProof_118 matrixSub_16) where
  bot ι _ := ⟨⊥, c'.bot ι, C.botIdentity_25.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (monotoneMapInfLeEq_2 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (indepHSEq h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (indepInfAssocEq h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (comapSubmoduleIdentity_84 h c c' hC t hS).symm⟩

theorem lowInfLeInfLeftLe (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ matrixSub_16 Unit) :
    C.oneLeValuation j U ⊓ C.oneLeValuation j V ≤ C.oneLeValuation j (U ⊓ V) := by
  have h₁ : C.oneLeValuation j U ⊓ C.oneLeValuation j V ≤ C.oneLeValuation j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.oneLeValuation j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.lowBound_4 j U)]
  have h₂ := h.supLeInfLeInfRightEq c c' (c.inf _ hU _ (c.comapLinearMap (ι := Unit) (hC j.castSucc)))
    (c.comapLinearMap (ι := Unit) (hC j.succ)) hV
  rw [nIdentity V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [oneLeValuation, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end SubAntiAntitoneCastSuccLeSuccData
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
