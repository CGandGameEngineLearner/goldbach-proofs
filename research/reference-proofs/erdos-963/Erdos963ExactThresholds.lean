import Erdos963SharpThresholds

namespace Erdos963.OrderedAffine

/-- Every `n`-element real set has an affinely dissociated `k`-element subset. -/
def AffineForces (n k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = n → ∃ D ⊆ A, D.card = k ∧ RealAffineSet D

private theorem forces_mono {m n k : ℕ} (h : AffineForces m k) (hmn : m ≤ n) :
    AffineForces n k := by
  intro A ha
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq (ha ▸ hmn : m ≤ A.card)
  obtain ⟨D,hDB,hsize,hAff⟩ := h B hB
  exact ⟨D,hDB.trans hBA,hsize,hAff⟩

private theorem threshold_iff {m k : ℕ} (upper : AffineForces (m+1) k)
    (lower : ∃ A : Finset ℝ, A.card = m ∧ ∀ D ⊆ A, D.card = k → ¬ RealAffineSet D)
    (n : ℕ) : AffineForces n k ↔ m+1 ≤ n := by
  refine ⟨?_, forces_mono upper⟩
  intro h
  by_contra! small
  obtain ⟨A, ha, hno⟩ := lower
  obtain ⟨D, hD, hcard, hAff⟩ := forces_mono h (by omega : n ≤ m) A ha
  exact hno D hD hcard hAff

theorem affine_five_threshold (n : ℕ) : AffineForces n 5 ↔ 8 ≤ n :=
  threshold_iff eight_reals_affine_five_set seven_reals_without_affine_five n

theorem affine_six_threshold (n : ℕ) : AffineForces n 6 ↔ 14 ≤ n :=
  threshold_iff fourteen_reals_affine_six_set thirteen_reals_without_affine_six n

#print axioms affine_five_threshold
#print axioms affine_six_threshold

end Erdos963.OrderedAffine
