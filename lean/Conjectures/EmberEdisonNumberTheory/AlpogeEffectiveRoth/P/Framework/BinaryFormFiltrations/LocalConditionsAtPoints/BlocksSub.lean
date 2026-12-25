module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def subInProof_50 (A : M.Sub ι) : ℝ := rank (⊤ : M.Sub ι) - rank A

theorem subLeSubLeftMonotoneLe {A B : M.Sub ι} (h : A ≤ B) : subInProof_50 B ≤ subInProof_50 A := sub_le_sub_left (strictMono_rank.monotone h) _

theorem comapSubmoduleSub_2 (t : Matrix κ ι K) (B : M.Sub κ) :
    subInProof_50 (M := M) (B.comap t) = subInProof_50 B - subInProof_50 (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t (⊤ : M.Sub ι)
  have h₂ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (B.comap t)
  have h₃ := rank_sup_add_rank_inf (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [comapSubmoduleEqSub, inf_eq_right.2 (monotoneSetoid t bot_le)] at h₂
  simp only [subInProof_50]
  linarith

theorem comapSubmoduleSubmoduleSystem {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (gEqInl : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    subInProof_50 B' - subInProof_50 (M := M) (B'.comap t') ≤ subInProof_50 B - subInProof_50 (M := M) (B.comap t) := by
  have h₁ := comapSubmoduleSub_2 (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : subInProof_50 (M := M) (comap J (map t' ⊤ ⊔ B')) ≤ subInProof_50 (M := M) (map t ⊤ ⊔ B) :=
    subLeSubLeftMonotoneLe (comapSubmoduleIff.1 (by rw [SubmoduleSystem.Sub.subDirectSumSubmodules]; exact sup_le_sup ht hB))
  rw [gEqInl, top_sup_eq, subInProof_50.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [comapSubmoduleSub_2, comapSubmoduleSub_2 t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sumIdentity_135 (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    subInProof_50 (ComapEqTruncTheory.subInProof_55 f A) = ∑ j, subInProof_50 (A j) := by
  have top : ComapEqTruncTheory.subInProof_55 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (ComapEqTruncTheory.iffApp f).2 fun _ => xMemSub _
  simp only [subInProof_50, Finset.sum_sub_distrib]
  rw [← top, ComapEqTruncTheory.sumIdentity_34 hf, ComapEqTruncTheory.sumIdentity_34 hf]

theorem submoduleSystemSub_28 (A : J → M.Sub ι) : subInProof_50 (M := M) (SubmoduleSystem.Sub.pi A) = ∑ j, subInProof_50 (A j) := by
  have e : SubmoduleSystem.Sub.pi A = ComapEqTruncTheory.subInProof_55 (fun j i => (i, j)) A :=
    aEqB fun _ => submoduleSystemIff.trans (ComapEqTruncTheory.iffApp _).symm
  rw [e]
  exact sumIdentity_135 ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem sumBound_66 {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, subInProof_50 (B x v) - subInProof_50 (⨅ v, B x v)) ≤ ∑ l, subInProof_50 (E l) - subInProof_50 (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have hBlocks (F : ι × L → M.W) (φ : X × V) :
      (fun j => arithmeticAction M.W 𝒥 F (j, φ)) = arithmeticAction M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, arithmeticActionEqSum, Fintype.sum_prod_type]
  have key := comapSubmoduleSubmoduleSystem (M := M) (t := selImpl K (Prod.fst : ι × L → ι))
    (t' := selImpl K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := SubmoduleSystem.Sub.pi E)
    (B' := SubmoduleSystem.Sub.pi fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : comap (selImpl K (Prod.fst : ι × L → ι)) (SubmoduleSystem.Sub.pi E) = (⨅ l, E l : M.Sub ι) :=
      aEqB fun F => comapSubmoduleIff_2.trans (submoduleSystemIff.trans (ComapEqTruncTheory.iffKeyInf (x := F)).symm)
    have e' : comap (selImpl K fun k : τ × X × V => (k.1, k.2.1)) (SubmoduleSystem.Sub.pi fun φ : X × V => B φ.1 φ.2) =
        SubmoduleSystem.Sub.pi fun x => (⨅ v, B x v : M.Sub τ) := aEqB fun _ => by
      simp only [comapSubmoduleIff_2, submoduleSystemIff, ComapEqTruncTheory.iffKeyInf, Prod.forall]
      rfl
    rwa [e, e', submoduleSystemSub_28, submoduleSystemSub_28, submoduleSystemSub_28, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine subEqTop_5 (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine selIff.2 ⟨fun k => arithmeticAction M.W (J k.2) F k.1, xMemSub _, funext fun k => ?_⟩
    rw [arithmeticActionIdentity_7]
    exact (congrFun (hBlocks (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact submoduleSystemIff.2 fun φ => hBlocks F φ ▸ hB φ.1 φ.2 ⟨_, submoduleSystemIff.1 hF _, rfl⟩

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
