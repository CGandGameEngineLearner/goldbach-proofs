import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BadRootMass
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMeasure
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingRanked
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingFinOp
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingOps
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingDuhamel

/-
Bridge-window dynamics convergence (Ch. 23, section 7):
- Measure-theoretic realization eqLaw l (β l) of start l, with exact Palm/Mecke
  identities connecting J_+, J_- and their second moments to unforcedLaw1/2 and forcedLaw1/2.
- Deterministic O(1/V) comparison of finite uniform-root operators K_±^fin to K_± on State.
- One-step L¹(eqLaw) convergence of J_+ → K_+ and J_- → K_- for bounded d1-Lipschitz observables.
- Exact de-uniformization identity eff x = ideal x on State, plus d1-Lipschitz bound and
  measurable McShane extension to invoke Conjectures.EdgePublic.FerroCoolingRankedLaw (q = 2).
- Unfolded finite-n Duhamel induction and tail summation yielding start (act) → ∫ ideal(P θ) ∂ν.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical

/-- Main theorem in FerroBridge vocabulary, matching Conjectures.EdgePublic.FerroCoolingBridgeWindow. -/
theorem main_bridge_window
    (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (har : Ar β)
    (α : ℝ) (hα : 0 < α)
    (Θ : Type) [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1 - (1 - t i) ^ 2))
    (hPord : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (T : ℝ) (hT : 0 < T)
    (F : (ℝ → Y) → ℝ) (hFb : ∀ p, |F p| ≤ 1)
    (hFJ : ∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
      (∀ t ∈ Set.Icc (0 : ℝ) T, |φ t - t| ≤ u ∧ ∀ i, |p t i - q (φ t) i| ≤ u) →
      |F p - F q| ≤ u) :
    Tendsto (fun j => start β j (act β α T F j))
      atTop (nhds (∫ θ, ideal α T F (P θ) ∂ν)) := by
  have hF : JL T F := ⟨hFb, hFJ⟩
  have hTV : TVDecoupling β :=
    ⟨unforced_tv_decoupling_m1 β hβ har, unforced_tv_decoupling_m2 β hβ har,
     forced_tv_decoupling_m1 β hβ har, forced_tv_decoupling_m2 β hβ har⟩
  have hinit : Tendsto (fun j => av0 j (β j) (fun σ => ideal α T F (ranks j σ)))
      atTop (nhds (∫ θ, ideal α T F (P θ) ∂ν)) :=
    ideal_initial_limit β hβ har α T hT F hF ν U P hU hP hU01 hUlaw hPord ranks_state
  have hL1 : Tendsto (fun j => ∫ w, |act β α T F j w - ideal α T F (rank j w)| ∂eqLaw j (β j))
      atTop (nhds 0) :=
    act_tendsto_ideal_L1 hβ har hTV hα hT hF
  have hdiff_zero : Tendsto
      (fun j => start β j (act β α T F j) - av0 j (β j) (fun σ => ideal α T F (ranks j σ)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun j => ∫ w, |act β α T F j w - ideal α T F (rank j w)|
      ∂eqLaw j (β j)) (fun j => ?_) hL1
    have : IsProbabilityMeasure _ := eqLaw_prob j (hβ j)
    rw [start_eq_integral_eqLaw β j (hβ j) (act β α T F j)
        (act_meas (hβ j) hα hT hF) ⟨1, act_bdd (hβ j) hα hT hFb⟩,
      ← integral_eqLaw_perm j (hβ j) (fun σ => ideal α T F (ranks j σ))]
    have hrk : (fun w : Z j => ideal α T F (ranks j (perm j w))) =
        fun w => ideal α T F (rank j w) := funext fun w => by rw [rank_eq_ranks]
    rw [hrk]
    have hi1 : Integrable (act β α T F j) (eqLaw j (β j)) :=
      intBdd _ (act_meas (hβ j) hα hT hF) (act_bdd (hβ j) hα hT hFb)
    have hi2 : Integrable (fun w : Z j => ideal α T F (rank j w)) (eqLaw j (β j)) :=
      intBdd _ (by rw [← hrk]; exact permAnyMeas (fun σ => ideal α T F (ranks j σ)))
        (fun w => ideal_bound α hT hF (rank_state j w))
    rw [← integral_sub hi1 hi2]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])
  have hrew : (fun j => start β j (act β α T F j)) =
      fun j => (start β j (act β α T F j) - av0 j (β j) (fun σ => ideal α T F (ranks j σ))) +
        av0 j (β j) (fun σ => ideal α T F (ranks j σ)) := funext fun j => by ring
  rw [hrew]
  simpa only [zero_add] using hdiff_zero.add hinit

end FerroBridge
