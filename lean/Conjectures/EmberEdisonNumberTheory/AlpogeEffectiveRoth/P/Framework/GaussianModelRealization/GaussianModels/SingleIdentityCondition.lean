module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KernelsElementsTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : SubmoduleSystem.{u} R}

theorem iffAndCongrSwap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submoduleSystemIff (submoduleSystemIffArithmeticAction.trans ?_)
  rw [arithmeticActionIdentity_10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact submoduleSystemIff

theorem comapSubmoduleIdentity_47 (S : M.Sub ι) (T : M.Sub κ) : T.rectProd S = (S.rectProd T).comap (selImpl R (Equiv.prodComm ι κ)) :=
  aEqB fun _ => iffAndCongrSwap.trans <| and_comm.trans <| Iff.symm <| comapSubmoduleIff_2.trans iffAndCongrSwap

theorem subEqBot_14 (T : M.Sub κ) : (⊥ : M.Sub ι).rectProd T = ⊥ :=
  bot_unique fun _ hx => subIff_3.2 <| funext fun p => congrFun (subIff_3.1 ((iffAndCongrSwap.1 hx).1 p.2)) p.1

open Classical in
def matrixInProof_653 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem arithmeticActionIdentity_98 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction M.W (matrixInProof_653 κ t) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  rw [arithmeticActionEqSum, arithmeticActionEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [matrixInProof_653, hk.symm]) (by simp)]
  simp [matrixInProof_653]

theorem matrixIdentity_685 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixInProof_653 κ t)).map (matrixInProof_653 κ s) = X.map (matrixInProof_653 κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      arithmeticAction M.W (matrixInProof_653 κ s) (arithmeticAction M.W (matrixInProof_653 κ t) x) = arithmeticAction M.W (matrixInProof_653 κ (s * t)) x := fun x => by
    funext p
    simp only [arithmeticActionIdentity_98, arithmeticActionIdentity]
  refine aEqB fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem matrixBound_47 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.rectProd T).map (matrixInProof_653 κ t) ≤ (S.map t).rectProd T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iffAndCongrSwap.1 hx
  simp only [iffAndCongrSwap, arithmeticActionIdentity_98]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => arithmeticAction M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [arithmeticActionEqSum]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem comapSubmoduleIdentity_35 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.rectProd T ⊓ comap (matrixInProof_653 κ t) ⊥ = (S ⊓ comap t ⊥).rectProd T :=
  aEqB fun x => by
    simp only [iffIff, iffAndCongrSwap, submoduleSystemIffArithmeticAction, subIff_3, funext_iff, arithmeticActionIdentity_98, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem matrixEqComapSubmodule_4 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← comapSubmoduleIdentity_2, comapEqV, hIdentity]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have statement_eq_proof_type : ∀ x ∈ (n ⊓ comap k ⊥).1,
      arithmeticAction M.W (Matrix.fromRows k p) x = arithmeticAction M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [arithmeticActionEqElim, arithmeticActionEqElim, arithmeticActionEqZero, subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx.2)]
  exact aEqB fun y => exists_congr fun x => and_congr_right fun hx => by rw [statement_eq_proof_type x hx]

theorem comapSubmoduleIdentity_62 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ comap k ⊥ ⊓ comap p ⊥ = n ⊓ comap (Matrix.fromRows k p) ⊥ :=
  aEqB fun x => by
    simp only [iffIff, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionEqElim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem comapSubmodule_12 [DecidableEq ι'] :
    comap (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => subIff_3.2 <| funext fun i => by
    simpa [arithmeticActionEqElim] using congrFun (subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx)) (.inr i)

end Elements

section absSubNonpos
variable {M : FiniteMassSubmoduleSystem.{u} R}

theorem singleIdentity_32 (S : M.Sub ι) (T : M.Sub κ) : rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [comapSubmoduleIdentity_47, comapSubmoduleSel]

def SingleIdentityCondition (T : M.Sub κ) (S : M.Sub ι) : Prop := rank (M := M) (S.rectProd T) = rank S * rank T

theorem matrixComapSubmodule_2 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (S.rectProd T) =
      rank (M := M) ((S.rectProd T).map (matrixInProof_653 κ t)) + rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [← comapSubmoduleIdentity_35, ← rank_eq_rank_map_add_rank_inf_ker]

theorem comapSubmoduleAddLeAddLeft (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (S.rectProd T) ≤ rank (M := M) ((S.map t).rectProd T) + rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [matrixComapSubmodule_2 t]
  exact add_le_add_left (strictMono_rank.monotone (matrixBound_47 t S T)) _

variable {T : M.Sub κ}

theorem matrixInProof_512 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : SingleIdentityCondition T S) (hK : SingleIdentityCondition T (S ⊓ comap t ⊥)) :
    rank (M := M) ((S.rectProd T).map (matrixInProof_653 κ t)) = rank (M := M) (S.map t) * rank T := by
  have e := matrixComapSubmodule_2 t S T
  rw [hS, hK, rank_eq_rank_map_add_rank_inf_ker t S] at e
  linarith

theorem matrixMonotone (t : Matrix ι' ι R) {S : M.Sub ι} (hS : SingleIdentityCondition T S) (hK : SingleIdentityCondition T (S ⊓ comap t ⊥)) :
    rank (M := M) (S.map t) * rank T ≤ rank (M := M) ((S.map t).rectProd T) :=
  (matrixInProof_512 t hS hK).ge.trans (strictMono_rank.monotone (matrixBound_47 t S T))

theorem comapSubmoduleImage (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : SingleIdentityCondition T n)
    (hK : SingleIdentityCondition T (n ⊓ comap (π * q) ⊥)) (hq : SingleIdentityCondition T (n.map q)) :
    rank (M := M) ((n.map q ⊓ comap π ⊥).rectProd T) ≤ rank (M := M) (n.map q ⊓ comap π ⊥) * rank T := by
  have image : rank (M := M) (n.map (π * q)) * rank T ≤ rank (M := M) (((n.map q).rectProd T).map (matrixInProof_653 κ π)) := by
    rw [← matrixInProof_512 _ hn hK, ← matrixIdentity_685]
    exact strictMono_rank.monotone (SubmoduleSystem.Sub.monoIdentity _ (matrixBound_47 q n T))
  have e := matrixComapSubmodule_2 π (n.map q) T
  rw [hq, rank_eq_rank_map_add_rank_inf_ker π (n.map q), SubmoduleSystem.Sub.hIdentity] at e
  linarith

theorem comapSubmodule_8 {n : M.Sub ι}
    (submoduleInProof_155 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), SingleIdentityCondition T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), SingleIdentityCondition T (n ⊓ comap t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : SingleIdentityCondition T ((n ⊓ comap k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (matrixMonotone p (kernels k) (by rw [comapSubmoduleIdentity_62]; exact kernels _))
  have hn : SingleIdentityCondition T n := by simpa using submoduleInProof_155 (1 : Matrix ι ι R)
  have upper := comapSubmoduleImage (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (submoduleInProof_155 _)
  rw [matrixEqComapSubmodule_4, subInfBotEq comapSubmodule_12] at upper
  have lower := comapSubmoduleAddLeAddLeft (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ comap k ⊥).map p) T
  rw [comapSubmodule_12, inf_bot_eq, subEqBot_14, FiniteMassSubmoduleSystem.rank_bot, add_zero] at lower
  exact lower.trans upper

end absSubNonpos

end ArithmeticProofFramework.FlatRealization.KernelsElementsTheory
