module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.Rename
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.NofunBefore
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.Single

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

theorem mulLeCard_12 : ∃ c, ∀ (J subalgebraInProof_15 Kv : Type) [Fintype J] [Fintype subalgebraInProof_15] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option subalgebraInProof_15 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : subalgebraInProof_15 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      submoduleInProof_14 (c * q ^ 2 * card J * (card subalgebraInProof_15 + card Kv + 1)) fun x : Bool × J × Option subalgebraInProof_15 ⊕ J ⊕ Bool × J × Kv → F =>
        adjoinEqTop ((∀ a, x (.inr (.inl a)) = adjoinEqTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = existsMatrixFull (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := mulLeCard_7

theorem existsLogInjective_2 : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (zMod T × Fin B × Fin π → Fin b → F) → zMod T × Fin B × Fin π → zMod T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, normedFieldEqNorm (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → normedFieldEqNorm (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (zMod T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → submoduleInProof_3,
        subalgebraInProof_7 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : zMod T × Fin B × Fin π | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : zMod T × Fin B × Fin π, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := mulLeCard_12
  PlaceImpl.existsLogInjective h

theorem inrGt_7 {T' l T : ℕ} (ε : zMod T' × zMod l ≃+ zMod T) (Q : Type) [Fintype Q] (S : zMod l → Prop) :
    ArgCondition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zMod T → zMod l × Q ⊕ Q × {j // S j} → F =>
      adjoinEqTop (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := inrGt_5 ε Q S

end
end ArithmeticProofFramework.DyadicCycleBound
