import Erdos963RealAffine

/-! The consecutive integer intervals of lengths seven and thirteen give
matching lower examples for the affine five- and six-point thresholds. -/

namespace Erdos963.OrderedAffine

private noncomputable def natReal : ℕ ↪ ℝ := ⟨fun i => (i : ℝ), Nat.cast_injective⟩

private def layerSize (D : Finset ℕ) (j : ℕ) : ℕ :=
  ((D.powersetCard j).image (fun B => ∑ b ∈ B, b)).card

private theorem layer_exact {D : Finset ℕ} (hd : RealAffineSet (D.map natReal)) (j : ℕ) :
    layerSize D j = (D.powersetCard j).card := by
  apply Finset.card_image_of_injOn
  intro U hU V hV heq
  obtain ⟨hu, huc⟩ := Finset.mem_powersetCard.mp hU
  obtain ⟨hv, hvc⟩ := Finset.mem_powersetCard.mp hV
  apply Finset.map_injective natReal
  apply hd _ (Finset.map_subset_map.mpr hu) _ (Finset.map_subset_map.mpr hv)
  · simpa using huc.trans hvc.symm
  · change (∑ u ∈ U, u) = ∑ v ∈ V, v at heq
    have hs := congrArg (fun z : ℕ => (z : ℝ)) heq
    change ((∑ u ∈ U, u : ℕ) : ℝ) = ((∑ v ∈ V, v : ℕ) : ℝ) at hs
    simpa [natReal] using hs

private def checkInterval (n k : ℕ) : Bool :=
  decide (∀ D ∈ (Finset.range n).powersetCard k,
    layerSize D 2 < k.choose 2 ∨ layerSize D 3 < k.choose 3)

set_option maxRecDepth 20000 in
private theorem seven_checked : checkInterval 7 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem thirteen_checked : checkInterval 13 6 = true := by decide +kernel

private theorem interval_obstruction (n k : ℕ) (hc : checkInterval n k = true) :
    ∃ A : Finset ℝ, A.card = n ∧ ∀ D ⊆ A, D.card = k → ¬ RealAffineSet D := by
  refine ⟨(Finset.range n).map natReal, by simp, ?_⟩
  intro D hD hk hAff
  obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.mp hD
  have hlen : T.card = k := by simpa using hk
  have hm := Finset.mem_powersetCard.mpr ⟨hT, hlen⟩
  have covered : ∀ D ∈ (Finset.range n).powersetCard k,
      layerSize D 2 < k.choose 2 ∨ layerSize D 3 < k.choose 3 := of_decide_eq_true hc
  have bad := covered T hm
  rw [layer_exact hAff 2, layer_exact hAff 3, Finset.card_powersetCard,
    Finset.card_powersetCard, hlen] at bad
  omega

theorem seven_reals_without_affine_five : ∃ A : Finset ℝ, A.card = 7 ∧
    ∀ D ⊆ A, D.card = 5 → ¬ RealAffineSet D := interval_obstruction 7 5 seven_checked

theorem thirteen_reals_without_affine_six : ∃ A : Finset ℝ, A.card = 13 ∧
    ∀ D ⊆ A, D.card = 6 → ¬ RealAffineSet D := interval_obstruction 13 6 thirteen_checked

#print axioms seven_reals_without_affine_five
#print axioms thirteen_reals_without_affine_six

end Erdos963.OrderedAffine
