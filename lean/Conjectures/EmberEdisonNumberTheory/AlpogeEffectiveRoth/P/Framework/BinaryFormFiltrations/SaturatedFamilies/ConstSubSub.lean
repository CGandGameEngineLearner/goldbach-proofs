module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def matrixInProof_389 (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => matrixInProof_66 (g i.1) (q i.1) e i.2 j

abbrev subInProof_132 (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := subInProof_55 (fun v => Sigma.mk v) Λ

theorem sumIdentity_140 (Λ : ∀ v, M.Sub (Fin (q v))) : rank (subInProof_132 q Λ) = ∑ v, rank (Λ v) :=
  sumIdentity_34 Function.bijective_id Λ

theorem comapSubmoduleIdentity_36 (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (subInProof_132 q Λ).comap (matrixInProof_389 g q e) = ⨅ v, (Λ v).comap (matrixInProof_66 (g v) (q v) e) :=
  aEqB fun _ => (submoduleSystemIffArithmeticAction.trans (iffApp _)).trans (Iff.symm iffKeyInf)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem matrixBound_164 (e : ℕ) : (𝔟.b e).map (matrixInProof_389 g q e) ≤ subInProof_132 q fun v => 𝔟.supportMemIdeal (g v) (q v) :=
  iffAppLe _ fun v => (comapSubmoduleIdentity_19 (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g v) e)).map (trunc K (q v) e)) e)

theorem satMkEqZero : FamDegNatDegreeTruncData 𝔟.b (∏ v, rowPolynomial (g v) 0 ^ q v) (∑ v, q v) :=
  FamDegNatDegreeTruncData.inlMemInr _ fun v => (FamDegNatDegreeTruncData.natDegreeNeEval 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem prodNeZero : ∏ v, rowPolynomial (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (fun p : K[X] => p.coeff 1) h
    have h₁ := congrArg (fun p : K[X] => p.coeff 0) h
    simp only [rowPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include matrixInProof_15

theorem comapSubmoduleMatrix_2 (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap (matrixInProof_389 g q _)) - rank (𝔟.b e) =
      rank (M := M) ((𝔟.b (e + ∑ v, q v)).map (matrixInProof_389 g q _) ⊓ T) := by
  have hsatImpl := satMkEqZero 𝔟 q hg
  have hkerImpl : SubmoduleSystem.Sub.comap (matrixInProof_389 g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (matrixInProof_160 g hg matrixInProof_15 q e).2
  have htop : (T.comap (matrixInProof_389 g q (e + ∑ v, q v))).comap (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (comapSubmoduleIff.1 (hkerImpl.ge.trans (monotoneSetoid _ bot_le)))
  rw [comapSubmoduleInfCommEq (submoduleSystemSub_5 (prodNeZero q hg) e _ hsatImpl.deg) hkerImpl, comapSubmoduleIdentity_2, comapSubmoduleIdentity_3, htop,
    inf_top_eq, hsatImpl.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendstoGt_5 (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (matrixInProof_66 (g v) (q v) _)) -
      rank (𝔟.b e)) atTop (𝓝 (∑ v, rank (M := M) (𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v))) := by
  set T := subInProof_132 q fun v => 𝔟.supportMemIdeal (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (matrixInProof_389 g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => matrixBound_164 𝔟 q hg _
  have hlim : Tendsto (fun e => rank (I e)) atTop (𝓝 (rank T)) := by
    have h := tendstoGtAtTop_23 𝔟 (∑ v, q v)
    simp only [hT, sumIdentity_140, mulIdentity_17 _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using comapSubmoduleMatrix_2 𝔟 q hg matrixInProof_15 e ⊤
  simp only [← comapSubmoduleIdentity_36, comapSubmoduleMatrix_2 𝔟 q hg matrixInProof_15]
  rw [← sumIdentity_140, show (subInProof_132 q fun v => 𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v) = T ⊓ subInProof_132 q Λ from
    (iffIffForallAndGt _ _ _).symm]
  have hlowImpl : Tendsto (fun e => rank (M := M) (T ⊓ subInProof_132 q Λ) - (rank T - rank (I e))) atTop
      (𝓝 (rank (M := M) (T ⊓ subInProof_132 q Λ))) := by
    simpa using (hlim.const_sub (rank T)).const_sub (rank (M := M) (T ⊓ subInProof_132 q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlowImpl tendsto_const_nhds (fun e => ?_) fun e =>
    powLePowLeftSuccLeSuccLe (inf_le_inf_right _ (hle e))
  have h := RealValuedLattice.subLeAdd (L := M.Sub _) (subInProof_132 q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
