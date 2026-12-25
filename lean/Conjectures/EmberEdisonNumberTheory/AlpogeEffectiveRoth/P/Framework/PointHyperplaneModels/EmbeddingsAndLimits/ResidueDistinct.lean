module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
open RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem submoduleSystemIff_7 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ SubmoduleSystem.submoduleInProof_129 A B (finrankBound A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (subgroupEquivEqApp A B h).choose_spec Unit S x
  rwa [uIdentity, uIdentity] at this
theorem finrankBoundIdentity_12 (S : M.Sub Unit) : finrankBound A B h Unit (S ⊓ A) = finrankBound A B h Unit S := by
  refine le_antisymm ((finrankBound A B h Unit).mono inf_le_left) (submoduleSystemIff_4.1 fun x hx => ?_)
  rwa [submoduleSystemIff_7, inf_assoc, inf_idem, ← submoduleSystemIff_7 A B h]
theorem finrankBoundEqTop_2 : finrankBound A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surjectiveFinrankBound A B h Unit ⊤
  exact top_unique (hS ▸ (finrankBound A B h Unit).mono le_top)
theorem finrankBoundEqBot : finrankBound A B h Unit ⊥ = ⊥ :=
  CompleteRankLattice.aEqBot (by rw [FiniteMassSubmoduleSystem.subCardEq, finrankBoundIdentity, bot_inf_eq, bot_inf_eq, sub_self])
theorem stepEqFinrankBound (x : M.F) (a : ℝ) : (constantCoeffMemRange A B h x).step a = finrankBound A B h Unit (x.step a) := rfl
theorem lowInProof_6 {x : M.F} {R : ℝ} (hx : x.LowStepFtopData R) : (constantCoeffMemRange A B h x).LowStepFtopData R :=
  ⟨fun a ha => by rw [stepEqFinrankBound, hx.low a ha, finrankBoundEqTop_2], fun a ha => by rw [stepEqFinrankBound, hx.high a ha, finrankBoundEqBot]⟩

end Res

section Chain
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

theorem submoduleSystemIffCastSucc (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ SubmoduleSystem.submoduleInProof_129 _ _ (C.subInProof_32 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.submoduleSystemIff_2 Unit).choose_spec.2.2 S x).trans ?_
  simp only [SubmoduleSystem.Sub.nIdentity]

def residueDistinct (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem arithmeticActionIdentity_133 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    arithmeticAction M.W (residueDistinct K j) y q = if q.2 = j then y () else 0 := by
  simp [arithmeticActionEqSum, residueDistinct, ite_smul]

theorem castSuccIffApp : ∃ ρ : ∀ j : Fin C.n, AppSubMatrixAppData (sNeMass (C.c j.castSucc) ⊥ bot_le) C.grImpl, ∀ S H,
    C.subInProof_32 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (finrankBound (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (residueDistinct K j) ≤ SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun k => ?_
    simp only [arithmeticActionIdentity_133]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => submoduleSystemIff_3 bot_le C.submoduleSystemBound (residueDistinct K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (submoduleSystemIff_4.1 fun x hx => ?_) h,
    fun h => submoduleSystemIff_4.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [submoduleSystemIff_7, sup_bot_eq] at hy
    refine (submoduleSystemIffCastSucc C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => arithmeticAction M.W (residueDistinct K j) (fun u => y ((), u)) ((), k), ?_, _, SubmoduleSystem.Sub.submoduleSystemIff.1 hx k, ?_⟩
    · simp only [arithmeticActionIdentity_133]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((submoduleSystemIffCastSucc C S x).1 hx j)
    have sum : x = ∑ j, fun q => arithmeticAction M.W (residueDistinct K j) (a j + b j) q.2 := by
      funext q
      simp [arithmeticActionIdentity_133, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => submoduleSystemIff_4.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (submoduleSystemIff_7 _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun k => ?_
    simp only [Pi.sub_apply, arithmeticActionIdentity_133]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end ArithmeticProofFramework.BinaryForms
