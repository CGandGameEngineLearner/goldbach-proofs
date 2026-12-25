module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.FinrankLeMinpoly

@[expose] public section

namespace IntegralBoundCenCondition
open Finset MulUnusedSectionVarsTheory hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable [Val]

def LocPosCondition : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → zMod k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → zMod k), ∃ (pos : ℕ → J → zMod k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end IntegralBoundCenCondition
