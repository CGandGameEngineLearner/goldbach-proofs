module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.IsAlgebraicIntermediateField
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InrInlCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.BitCol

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

theorem inlStrictBound_2 (J submoduleSubmonoidEnd Kg : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg] (σ η : ℕ) (hJImpl : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Fin η → F,
      submoduleInProof_4 (10 ^ 12 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 5) col ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
        (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, inlGt, h⟩ := GalIsDedekindDomainTheory.inlStrictBound (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kg := Kg) hJImpl η
  ⟨col, GalIsDedekindDomainTheory.submoduleInProof_198 inlGt (GalIsDedekindDomainTheory.powBoundInProof_345 hη), h⟩

theorem cardInProof_61 (T η : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (hJImpl : card J ≤ 2 ^ (2 * η)) :
    SubmoduleCardCondition_4 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card submoduleSubmonoidEnd + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card submoduleSubmonoidEnd + η + 1)) (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Q × Bool × zMod η) (J := Fin 3 × zMod η) (submoduleSubmonoidEnd := Fin η) (Kv := Kv)) :=
  MinInfDistCondition.cardSubmodule_4 inlStrictBound_2 T η Q J submoduleSubmonoidEnd Kv hJImpl

theorem cardInProof_55 (T N : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJImpl : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card submoduleSubmonoidEnd + T) ^ 8 ≤ 2 ^ T) :
    SubmoduleCardCondition_4 (100 * N * (card Kv + (card submoduleSubmonoidEnd + T) ^ 12)) (N * (card submoduleSubmonoidEnd + T) ^ 10) (100 * N * (card Kv + card submoduleSubmonoidEnd + T))
      (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Fin 3) (J := Fin (16 * N)) (submoduleSubmonoidEnd := Fin T) (Kv := Kv)) :=
  MinInfDistCondition.cardInProof_54 inlStrictBound_2 T N J submoduleSubmonoidEnd Kv hT hJImpl h1 h2

end
end ArithmeticProofFramework.DyadicCycleBound
