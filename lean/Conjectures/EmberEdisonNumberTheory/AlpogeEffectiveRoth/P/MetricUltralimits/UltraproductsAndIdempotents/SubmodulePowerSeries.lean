module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
open FiniteMassSubmoduleSystem SubmoduleSystem Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure OrthonormalCondition (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), OrthonormalCondition b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvImpl => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvImpl⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem arithmeticActionIdentity_27 (t : Matrix κ ι K) (v : ι → K) (w : W) : arithmeticAction W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [arithmeticActionEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem arithmeticActionEqSum_5 (t : Matrix κ ι K) (y : ι → W) : arithmeticAction W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [arithmeticActionEqSum]

theorem arithmeticActionIdentity_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arithmeticAction W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [arithmeticActionEqSum, mulVec, dotProduct]
end Action

variable {M : FiniteMassSubmoduleSystem.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev submodulePowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSubmoduleSystem.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSubmoduleSystem.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem subSmulMemMem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSubmoduleSystem.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.aevalMemSubmodule_3.2 fun i => U.1.smul_mem (v i) hw

theorem OrthonormalCondition.leAntisymmSubmoduleEq (h : OrthonormalCondition b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submodulePowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticActionEqSum_5]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.aevalMemSubmodule_3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvImpl, w, hw, rfl⟩
    exact ⟨_, subSmulMemMem (s *ᵥ v) hw, by rw [arithmeticActionIdentity_27, h.fix v hvImpl]⟩

theorem OrthonormalCondition.subEqMul_2 (h : OrthonormalCondition b t s) (U : M.Sub Unit) : FiniteMassSubmoduleSystem.rank ((U.pow (Fin r)).map t : M.Sub ι) = r * FiniteMassSubmoduleSystem.rank U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arithmeticAction M.toSubmoduleSystem.W t y = 0 := hy
    have := congrArg (arithmeticAction M.toSubmoduleSystem.W s) e
    rwa [arithmeticActionIdentity_4, h.left_inv, arithmeticActionEqEval, map_zero] at this
  have := rank_eq_rank_map_add_rank_inf_ker t (U.pow (Fin r))
  rw [ker, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero, subEqCard_2, Fintype.card_fin] at this
  exact this.symm

theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSubmoduleSystem.W} :
    x ∈ submodulePowerSeries b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSubmoduleSystem.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmoduleEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arithmeticActionSumMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [arithmeticActionIdentity_85, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arithmeticAction _ s x, Sub.arithmeticActionSumMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := arithmeticActionIdentity_85 l t (arithmeticAction _ s x)
    rw [arithmeticActionIdentity_85 l s, h.fix _ (hl l)] at e
    exact congrFun e i

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
