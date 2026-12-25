module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace KroneckerWordTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem iffAndCongrSwap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submoduleSystemIff (submoduleSystemIffArithmeticAction.trans (submoduleSystemIff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (arithmeticActionIdentity_10 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem singleIdentityBound_3 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.rectProd T ≤ S'.rectProd T' :=
  fun _ hx => iffAndCongrSwap.2 ⟨fun k => h ((iffAndCongrSwap.1 hx).1 k), fun i => h' ((iffAndCongrSwap.1 hx).2 i)⟩

theorem singleIdentityIdentity_13 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').rectProd T = S.rectProd T ⊓ S'.rectProd T := aEqB fun x => by
  simp only [iffAndCongrSwap, iffIff, forall_and]
  tauto

theorem subEqBot_14 (T : M.Sub κ) : (⊥ : M.Sub ι).rectProd T = ⊥ := bot_unique fun _ hx =>
  subIff_3.2 (funext fun p => congrFun (subIff_3.1 ((iffAndCongrSwap.1 hx).1 p.2)) p.1)

theorem singleIdentityIdentity_9 (S : M.Sub ι) (T : M.Sub κ) : T.rectProd S = (S.rectProd T).comap (selImpl K (Equiv.prodComm ι κ)) :=
  aEqB fun x => by
    rw [comapSubmoduleIff_2, iffAndCongrSwap, iffAndCongrSwap]
    exact and_comm

theorem singleIdentityIff_2 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.rectProd S ≤ B.comap (selImpl K (Equiv.prodComm ι κ)) ↔ S.rectProd T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (singleIdentityIdentity_9 S T).trans_le (monotoneSetoid _ h)⟩
  exact comapSubmoduleIff_2 (x := fun p => x p.swap).1 (h (iffAndCongrSwap.2 (iffAndCongrSwap.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem arithmeticActionIdentity_86 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem arithmeticActionIdentity_113 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [arithmeticActionEqSum, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem matrixBound_47 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.rectProd T).map (t ⊗ₖ t') ≤ (S.map t).rectProd (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iffAndCongrSwap.1 hx
  refine iffAndCongrSwap.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (arithmeticActionIdentity_86 t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (arithmeticActionIdentity_113 t t' x i').symm⟩

theorem comapSubmoduleLeSingleIdentity (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.comap t).rectProd (T.comap t') ≤ (S.rectProd T).comap (t ⊗ₖ t') :=
  comapSubmoduleIff.1 ((matrixBound_47 _ _ t t').trans (singleIdentityBound_3 (comapSubmoduleIff.2 le_rfl) (comapSubmoduleIff.2 le_rfl)))

theorem comapSubmoduleIdentity_35 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.rectProd T ⊓ comap (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ comap t ⊥).rectProd T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      arithmeticAction M.W t fun i => x (i, k) := fun x k => by
    simp [arithmeticActionIdentity_86, Matrix.one_apply]
  refine aEqB fun x => ?_
  simp only [iffIff, iffAndCongrSwap, submoduleSystemIffArithmeticAction, subIff_3, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def SubSubmoduleSystemCondition (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleSystem.GeneratedBy 𝒰 ι S → SubmoduleSystem.GeneratedBy 𝒰' κ T →
    rank (M := M) (S.rectProd T) = rank S * rank T

namespace SubSubmoduleSystemCondition
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : SubSubmoduleSystemCondition 𝒰 𝒰')
include h

theorem symm : SubSubmoduleSystemCondition 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [singleIdentityIdentity_9, comapSubmoduleSel, h S T hS hT, mul_comm]

theorem singleIdentityIdentity_7 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.rectProd T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).rectProd T := by
  refine aEqB_4 ((matrixBound_47 S T t 1).trans_eq (by rw [SubmoduleSystem.Sub.matrixEqS])) (le_of_eq ?_)
  have fueterPolyaConjectureStatement := rank_eq_rank_map_add_rank_inf_ker (t ⊗ₖ (1 : Matrix κ κ K)) (S.rectProd T)
  rw [comapSubmoduleIdentity_35, h _ _ hS hT, h _ _ (hS.inf ((SubmoduleSystem.GeneratedBy.bot _).comap t)) hT, rank_eq_rank_map_add_rank_inf_ker t S] at fueterPolyaConjectureStatement
  rw [h _ _ (hS.map t) hT]
  linarith

theorem singleIdentityIdentity_6 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.rectProd T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.rectProd (T.map t) := by
  refine le_antisymm ((matrixBound_47 S T 1 t).trans_eq (by rw [SubmoduleSystem.Sub.matrixEqS])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.singleIdentityIdentity_7 hT hS t).ge
    (iffAndCongrSwap (x := fun p => y p.swap).2 (iffAndCongrSwap.1 hy).symm)
  refine ⟨fun p => x p.swap, iffAndCongrSwap.2 (iffAndCongrSwap.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem singleIdentityIdentity_4 {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.rectProd T).map (t ⊗ₖ t') = (S.map t).rectProd (T.map t') := by
  classical
  rw [← h.singleIdentityIdentity_6 (hS.map t) hT, ← h.singleIdentityIdentity_7 hS hT, hIdentity, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem singleIdentityIdentity_12 {S S' : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) (hS' : SubmoduleSystem.GeneratedBy 𝒰 ι S')
    (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T) : (S ⊔ S').rectProd T = S.rectProd T ⊔ S'.rectProd T := by
  refine (aEqB_4 (sup_le (singleIdentityBound_3 le_sup_left le_rfl) (singleIdentityBound_3 le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have submoduleInProof_82 := rank_sup_add_rank_inf (M := M) (S.rectProd T) (S'.rectProd T)
  rw [← singleIdentityIdentity_13, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at submoduleInProof_82
  rw [h _ _ (hS.sup hS') hT]
  linear_combination rank T * rank_sup_add_rank_inf S S' - submoduleInProof_82

theorem submoduleSystemLeSingleIdentity_2 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (S j))
    (hT : SubmoduleSystem.GeneratedBy 𝒰' κ T) : SubmoduleSystem.Sub.rectProd (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).rectProd T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (subEqBot_14 T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.singleIdentityIdentity_12 (hS j) (SubmoduleSystem.GeneratedBy.subringMemSup s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem submoduleSystemLeB {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (S j)) (hT : ∀ j, SubmoduleSystem.GeneratedBy 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).rectProd (T j') ≤ B) : SubmoduleSystem.Sub.rectProd (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : SubmoduleSystem.GeneratedBy 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ SubmoduleSystem.GeneratedBy.subringMemSup _ fun j _ => hT j
  refine (h.submoduleSystemLeSingleIdentity_2 hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact singleIdentityIff_2.1 ((h.symm.submoduleSystemLeSingleIdentity_2 hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => singleIdentityIff_2.2 (hB j j')))
end SubSubmoduleSystemCondition

end KroneckerWordTheory
end BinaryForms
end ArithmeticProofFramework
