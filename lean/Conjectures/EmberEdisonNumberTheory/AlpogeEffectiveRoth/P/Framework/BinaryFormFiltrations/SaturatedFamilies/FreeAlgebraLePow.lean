module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.LtNegOfLtNegSub

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def subInProof (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := piSubspace fun i : Fin n => s (N - i)

theorem primeLePow {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (subInProof s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).analyticAtIdentity := iffEquivIdentity _ x

theorem supportMonomialLe {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    subInProof s n N ≤ subInProof s' n N' := subTopUniqueLe fun i => h i

theorem addBound_64 {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : subInProof s n (N + 1) ≤ subInProof s n N :=
  supportMonomialLe fun _ => hs (by omega)

theorem mulIdentity_300 (z : M.F) (R : ℕ) : mulEqPrime z R = subInProof (mulEqDiagonal z) (2 * R) R := by
  simp only [mulEqPrime, subInProof, mulEqDiagonal, Int.cast_sub, Int.cast_natCast]

theorem arithmeticActionCons {n : ℕ} (x : Fin n → M.W) :
    arithmeticAction M.W (polyMulMatrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [arithmeticActionEqSum, polyMulMatrix]
  · simp [arithmeticActionEqSum, polyMulMatrix, coeff_X_pow, Fin.val_inj]

theorem arithmeticActionEqCastLE {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    arithmeticAction M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  arithmeticActionIdentity_10 (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem arithmeticActionIdentity_23 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : arithmeticAction M.W (coordImpl K e j) x () = x j :=
  congrFun (arithmeticActionIdentity_10 (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def freeAlgebraLePow (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.supportMemIdeal g n ⊓ subInProof s n N

theorem infLeRightLe : freeAlgebraLePow 𝔟 s g n N ≤ subInProof s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem addIff_23 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.supportMemIdeal g (n + 1)).1 ↔ x ∈ (𝔟.supportMemIdeal g n).1 := by
  rw [← arithmeticActionCons, ← submoduleSystemIffArithmeticAction, 𝔟.comapSubmoduleIdentity_12 hg]

theorem addEqPow_7 (h : s (N + 1) = ⊥) :
    freeAlgebraLePow 𝔟 s g (n + 1) (N + 1) = (freeAlgebraLePow 𝔟 s g n N).map (polyMulMatrix (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, subIff_11] using primeLePow.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(addIff_23 𝔟 hg).1 (e.symm ▸ hy.1), primeLePow.2 fun i => ?_⟩, (arithmeticActionCons _).trans e⟩
    rw [← idx]
    exact primeLePow.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [arithmeticActionCons]
    refine ⟨(addIff_23 𝔟 hg).2 hx.1, primeLePow.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact primeLePow.1 hx.2 i

theorem truncIdentity_10 (h : s (N - n) = ⊤) :
    (freeAlgebraLePow 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = freeAlgebraLePow 𝔟 s g n N := by
  have e : subInProof s (n + 1) N = (subInProof s n N).comap (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [submoduleSystemIffArithmeticAction, arithmeticActionEqCastLE n.le_succ, primeLePow, primeLePow, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, wMemSub, and_true]
    rfl
  rw [freeAlgebraLePow, e, comapSubmoduleIdentity_2, 𝔟.truncIdentity hg n.le_succ, freeAlgebraLePow]

theorem addIdentity_572 (h : s (N + 1) = ⊥) : FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) (N + 1)) = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g n N) := by
  rw [addEqPow_7 𝔟 s hg h, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (polyMulMatrix (X ^ 1) n (n + 1)) (freeAlgebraLePow 𝔟 s g n N),
    submoduleSystemSub_5 (by simp) n 1 (by simp), inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem addIdentity_617 (h : s (N - n) = ⊤) : FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) N) = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g n N) + 𝔟.rank := by
  have ker : Sub.comap (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ subInProof s (n + 1) N := fun x hx => by
    rw [submoduleSystemIffArithmeticAction, arithmeticActionEqCastLE n.le_succ, subIff_3] at hx
    refine primeLePow.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, wMemSub]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K n (n + 1)) (freeAlgebraLePow 𝔟 s g (n + 1) N)
  have h₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K n (n + 1)) (𝔟.supportMemIdeal g (n + 1))
  rw [truncIdentity_10 𝔟 s hg h, freeAlgebraLePow, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.truncIdentity hg n.le_succ, 𝔟.mulIdentity_17 hg, 𝔟.mulIdentity_17 hg] at h₂
  push_cast at h₂
  rw [freeAlgebraLePow]
  linarith

theorem addIdentity_153 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) N) - FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) (N + 1)) = 𝔟.rank := by
  rw [addIdentity_572 𝔟 s hg h₀, addIdentity_617 𝔟 s hg h₁, add_sub_cancel_left]

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
