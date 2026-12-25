module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.LoadState

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

private lemma addLePow_50 {x d r c t : ℕ} {Ψ Φ toExtInProof : ℝ} (hr : 0 < r) (hx : x ≤ toExtInProof) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * toExtInProof ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * toExtInProof ^ 2 := by gcongr

lemma addGtCard_3 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), GaussianRealDistCondition 𝒜 c nR N (valuationLtOne_3 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → GaussianRealDistCondition 𝒜 c' nR (N + 6 * B) (valuationLtOne_3 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, hCardEqSqrt, ref, state, powLePowIffRightOneLtTwo, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (valuationLtOne_3 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) lab V ref (injectiveInProof_17 _)
    (fun k _ o => (powLePowIffRightOneLtTwo k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl hCardEqSqrt le_rfl le_rfl le_rfl
  · simpa using expLeY (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [Bd.valuationInProof_2] using sq ω hω

lemma existsCardComm (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, OrderReductionHypothesesSubmodule hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := addGtCard_3 D hr c
  obtain ⟨t, h1, h6Impl, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommState_2, comm⟩, state, contDiffAtIdentity⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, hCommState_2.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.addStrictBound_2 h1) (contDiffAtIdentity.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have hCardIdentity_74 : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [hCardIdentity_74]
  exact addLePow_50 hr hCommState contDiffAtIdentity hd

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
