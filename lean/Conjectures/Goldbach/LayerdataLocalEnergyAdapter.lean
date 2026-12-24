import Conjectures.Goldbach.LayerdataLocalEnergyAdapter.LocalizedEnergy
import Conjectures.Goldbach.LayerdataLocalEnergyAdapter.Round35LayerBudgetCore


/-!
Round 42: a thin, explicit adapter from the Round 14 finite localized-energy
inequality to the official LayerData positive-part sum.  The compensation and
weight functions remain parameters.  No strictWeightLayer or correctedWeightLayer
average is assumed, so this file does not hide the main analytic target in an
equivalent hypothesis.
-/
namespace MobiusRound42Round14LayerDataAdapter20261222

open scoped BigOperators
open MobiusFrozenLayer20261215
open MobiusWeightedFiberReduction
open MobiusArbitraryLayerPositivePart
open MobiusRound34LayerDataBridge20261220
open MobiusRound35LayerBudgetCore20261220

noncomputable def badSet
    (N : ℕ) (δ : ℝ) (comp : ℕ → ℝ) : Finset ℕ :=
  (MobiusFrozenLayer20261215.stripF N).filter
    (fun s => δ < MobiusWeightedFiberReduction.signedLayer N s - comp s)

noncomputable def zeroThresholdBadSet
    (N : ℕ) (comp : ℕ → ℝ) : Finset ℕ :=
  (MobiusFrozenLayer20261215.stripF N).filter
    (fun s => comp s < MobiusWeightedFiberReduction.signedLayer N s)

noncomputable def goodSet
    (N : ℕ) (δ : ℝ) (comp : ℕ → ℝ) : Finset ℕ :=
  (MobiusFrozenLayer20261215.stripF N).filter
    (fun s =>
      s ∉ MobiusRound42Round14LayerDataAdapter20261222.badSet N δ comp)

set_option maxHeartbeats 1000000 in
/--
The general Round 14 adapter.  The official LayerData positive-part sum is
bounded by the total nonnegative compensation, the good-layer threshold term,
and the explicit bad-layer energy square root.
-/
theorem layerData_positive_sum_le_compensation_plus_localized_energy
    (N : ℕ) (δ : ℝ) (comp weight : ℕ → ℝ)
    (hδ : 0 ≤ δ)
    (hcomp : ∀ s, s ∈ MobiusFrozenLayer20261215.stripF N → 0 ≤ comp s)
    (hweight : ∀ s, s ∈ MobiusFrozenLayer20261215.stripF N → 0 < weight s) :
    (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
      MobiusArbitraryLayerPositivePart.posPart
        (MobiusArbitraryLayerPositivePart.contribution
          (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) ≤
      (∑ s ∈ MobiusFrozenLayer20261215.stripF N, comp s) +
        (δ *
            ((MobiusRound42Round14LayerDataAdapter20261222.goodSet N δ comp).card : ℝ) +
        Real.sqrt
          ((∑ s ∈ MobiusRound42Round14LayerDataAdapter20261222.badSet N δ comp,
              1 / weight s) *
            (∑ s ∈ MobiusRound42Round14LayerDataAdapter20261222.badSet N δ comp,
              weight s *
                (max (MobiusWeightedFiberReduction.signedLayer N s) 0) ^ 2))) := by
  classical
  let F : Finset ℕ := MobiusFrozenLayer20261215.stripF N
  let B : Finset ℕ := MobiusRound42Round14LayerDataAdapter20261222.badSet N δ comp
  have hBsub : B ⊆ F := by
    intro s hs
    exact (Finset.mem_filter.mp hs).1
  have hbad : ∀ s, s ∈ B →
      δ < MobiusWeightedFiberReduction.signedLayer N s - comp s := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  have hgood : ∀ s, s ∈ F → s ∉ B →
      MobiusWeightedFiberReduction.signedLayer N s - comp s ≤ δ := by
    intro s hs hnot
    apply le_of_not_gt
    intro hgt
    apply hnot
    exact Finset.mem_filter.mpr ⟨hs, hgt⟩
  have hlocal :=
    MobiusRound14LocalizedEnergy.compensated_positive_sum_le_localized_energy
      F B
      (fun s => MobiusWeightedFiberReduction.signedLayer N s)
      comp weight δ hBsub hbad hgood hweight hcomp hδ
  have hpoint : ∀ s, s ∈ F →
      max 0 (MobiusWeightedFiberReduction.signedLayer N s) ≤
        comp s + max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0 := by
    intro s hs
    have hc := hcomp s hs
    have hsub : MobiusWeightedFiberReduction.signedLayer N s - comp s ≤
        max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0 :=
      le_max_left _ _
    have hnonneg : 0 ≤ max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0 :=
      le_max_right _ _
    apply max_le
    · exact add_nonneg hc hnonneg
    · linarith
  have hsum_bridge :
      (∑ s ∈ F,
        MobiusArbitraryLayerPositivePart.posPart
          (MobiusArbitraryLayerPositivePart.contribution
            (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) =
        ∑ s ∈ F, max 0 (MobiusWeightedFiberReduction.signedLayer N s) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [MobiusRound34LayerDataBridge20261220.positive_part_layerDataOf_eq_official_layer_loss N s hs]
    change max 0 (MobiusFrozenLayer20261215.layerSignedSum N s) =
      max 0 (MobiusWeightedFiberReduction.signedLayer N s)
    rw [← MobiusRound35LayerBudgetCore20261220.signedLayer_eq_layerSignedSum N s]
  have hsum_point :
      (∑ s ∈ F, max 0 (MobiusWeightedFiberReduction.signedLayer N s)) ≤
        ∑ s ∈ F, (comp s +
          max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0) := by
    exact Finset.sum_le_sum (fun s hs => hpoint s hs)
  rw [hsum_bridge]
  calc
    (∑ s ∈ F, max 0 (MobiusWeightedFiberReduction.signedLayer N s)) ≤
        ∑ s ∈ F, (comp s +
          max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0) := hsum_point
    _ = (∑ s ∈ F, comp s) +
        (∑ s ∈ F, max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0) := by
          simp [Finset.sum_add_distrib]
    _ ≤ (∑ s ∈ F, comp s) +
        (δ * ((F.filter (fun s => s ∉ B)).card : ℝ) +
          Real.sqrt
            ((∑ s ∈ B, 1 / weight s) *
              (∑ s ∈ B, weight s *
                (max (MobiusWeightedFiberReduction.signedLayer N s) 0) ^ 2))) :=
          (add_le_add (le_refl (∑ s ∈ F, comp s)) hlocal)
    _ = (∑ s ∈ F, comp s) +
        (δ * ((MobiusRound42Round14LayerDataAdapter20261222.goodSet N δ comp).card : ℝ) +
        Real.sqrt
          ((∑ s ∈ B, 1 / weight s) *
            (∑ s ∈ B, weight s *
              (max (MobiusWeightedFiberReduction.signedLayer N s) 0) ^ 2))) := by
          rfl

set_option maxHeartbeats 1000000 in
/--
The zero-threshold specialization uses Round 14's second theorem, where the
exceptional set is exactly the compensation-deficit set.  It exposes the same
H_B and W_B terms without adding a hidden analytic estimate.
-/
theorem layerData_positive_sum_le_compensation_plus_bad_energy
    (N : ℕ) (comp weight : ℕ → ℝ)
    (hcomp : ∀ s, s ∈ MobiusFrozenLayer20261215.stripF N → 0 ≤ comp s)
    (hweight : ∀ s, s ∈ MobiusFrozenLayer20261215.stripF N → 0 < weight s) :
    (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
      MobiusArbitraryLayerPositivePart.posPart
        (MobiusArbitraryLayerPositivePart.contribution
          (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) ≤
      (∑ s ∈ MobiusFrozenLayer20261215.stripF N, comp s) +
        Real.sqrt
          ((∑ s ∈ MobiusRound42Round14LayerDataAdapter20261222.zeroThresholdBadSet N comp,
              1 / weight s) *
            (∑ s ∈ MobiusRound42Round14LayerDataAdapter20261222.zeroThresholdBadSet N comp,
              weight s *
                (max (MobiusWeightedFiberReduction.signedLayer N s) 0) ^ 2)) := by
  classical
  let F : Finset ℕ := MobiusFrozenLayer20261215.stripF N
  let B : Finset ℕ := MobiusRound42Round14LayerDataAdapter20261222.zeroThresholdBadSet N comp
  have hlocal :=
    MobiusRound14LocalizedEnergy.compensated_positive_sum_le_bad_energy
      F
      (fun s => MobiusWeightedFiberReduction.signedLayer N s)
      comp weight hweight hcomp
  have hpoint : ∀ s, s ∈ F →
      max 0 (MobiusWeightedFiberReduction.signedLayer N s) ≤
        comp s + max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0 := by
    intro s hs
    have hc := hcomp s hs
    have hsub : MobiusWeightedFiberReduction.signedLayer N s - comp s ≤
        max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0 :=
      le_max_left _ _
    have hnonneg : 0 ≤ max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0 :=
      le_max_right _ _
    apply max_le
    · exact add_nonneg hc hnonneg
    · linarith
  have hsum_bridge :
      (∑ s ∈ F,
        MobiusArbitraryLayerPositivePart.posPart
          (MobiusArbitraryLayerPositivePart.contribution
            (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) =
        ∑ s ∈ F, max 0 (MobiusWeightedFiberReduction.signedLayer N s) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [MobiusRound34LayerDataBridge20261220.positive_part_layerDataOf_eq_official_layer_loss N s hs]
    change max 0 (MobiusFrozenLayer20261215.layerSignedSum N s) =
      max 0 (MobiusWeightedFiberReduction.signedLayer N s)
    rw [← MobiusRound35LayerBudgetCore20261220.signedLayer_eq_layerSignedSum N s]
  have hsum_point :
      (∑ s ∈ F, max 0 (MobiusWeightedFiberReduction.signedLayer N s)) ≤
        ∑ s ∈ F, (comp s +
          max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0) := by
    exact Finset.sum_le_sum (fun s hs => hpoint s hs)
  rw [hsum_bridge]
  calc
    (∑ s ∈ F, max 0 (MobiusWeightedFiberReduction.signedLayer N s)) ≤
        ∑ s ∈ F, (comp s +
          max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0) := hsum_point
    _ = (∑ s ∈ F, comp s) +
        (∑ s ∈ F, max (MobiusWeightedFiberReduction.signedLayer N s - comp s) 0) := by
          simp [Finset.sum_add_distrib]
    _ ≤ (∑ s ∈ F, comp s) +
        Real.sqrt
          ((∑ s ∈ B, 1 / weight s) *
            (∑ s ∈ B, weight s *
              (max (MobiusWeightedFiberReduction.signedLayer N s) 0) ^ 2)) :=
          (add_le_add (le_refl (∑ s ∈ F, comp s)) hlocal)
    _ = (∑ s ∈ F, comp s) +
        Real.sqrt
          ((∑ s ∈ MobiusRound42Round14LayerDataAdapter20261222.zeroThresholdBadSet N comp,
              1 / weight s) *
            (∑ s ∈ MobiusRound42Round14LayerDataAdapter20261222.zeroThresholdBadSet N comp,
              weight s *
                (max (MobiusWeightedFiberReduction.signedLayer N s) 0) ^ 2)) := by
          rfl


end MobiusRound42Round14LayerDataAdapter20261222


open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.LayerdataLocalEnergyAdapter :
    (∀ (N : ℕ) (δ : ℝ) (comp weight : ℕ → ℝ),
  let cI : ℕ → Finset ℕ := fun N => ((Finset.range N).filter Nat.Prime).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p)
  let sF : ℕ → Finset ℕ := fun N => (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)
  let lyr : ℕ → ℕ → Finset ℕ := fun N s => (cI N).filter (fun p => (N - p).minFac = s)
  let qc : ℕ → ℕ → ℕ → Finset ℕ := fun N s j => (lyr N s).filter (fun p => Squarefree (N - p) ∧ ArithmeticFunction.cardFactors ((N - p) / s) = j)
  let contrib : ℕ → ℕ → ℝ := fun N s => -(((qc N s 1).card : ℝ)) + ((qc N s 2).card : ℝ) - 27 * (((qc N s 3).card : ℝ) / 27) + (625 / 2 : ℝ) * (((qc N s 4).card : ℝ) * (2 / 625))
  let sl : ℕ → ℕ → ℝ := fun N s => -(∑ p ∈ lyr N s, (ArithmeticFunction.moebius (N - p) : ℝ))
  let bad : ℕ → ℝ → (ℕ → ℝ) → Finset ℕ := fun N δ comp => (sF N).filter (fun s => δ < sl N s - comp s)
  let good : ℕ → ℝ → (ℕ → ℝ) → Finset ℕ := fun N δ comp => (sF N).filter (fun s => s ∉ bad N δ comp)
  0 ≤ δ → (∀ s, s ∈ sF N → 0 ≤ comp s) → (∀ s, s ∈ sF N → 0 < weight s) →
  (∑ s ∈ sF N, max 0 (contrib N s)) ≤ (∑ s ∈ sF N, comp s) +
    (δ * ((good N δ comp).card : ℝ) +
      Real.sqrt ((∑ s ∈ bad N δ comp, 1 / weight s) *
        (∑ s ∈ bad N δ comp, weight s * (max (sl N s) 0) ^ 2)))) := by
  intro N δ comp weight
  dsimp only
  intro hδ hcomp hweight
  exact MobiusRound42Round14LayerDataAdapter20261222.layerData_positive_sum_le_compensation_plus_localized_energy N δ comp weight hδ hcomp hweight
