import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

/-!
Finite area aggregation for the seventeen-square frontier: seventeen pairwise disjoint
measurable regions of Lebesgue measure `1` inside the box `[0, s]²` force `17 ≤ s²`.
Method adapted from the fleet proof of `L-square-packing-cut-b7c2c04ad5525668bc23e1ed`
(measure of the disjoint union equals the sum of the measures, monotonicity against the box,
and `volume [0,s]² = s²`).
-/

namespace Conjectures.Cuts.Taskf4824f8a450d2d51ee5eb78b_aux

open MeasureTheory

/-- Lebesgue measure of the closed box `[0, s]²` in the plane. -/
lemma volume_box (s : ℝ) :
    volume (Set.Icc ((0 : ℝ), (0 : ℝ)) (s, s)) = ENNReal.ofReal s * ENNReal.ofReal s := by
  rw [← Set.Icc_prod_Icc, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  simp [Real.volume_Icc]

end Conjectures.Cuts.Taskf4824f8a450d2d51ee5eb78b_aux

theorem Conjectures.Cuts.Taskf4824f8a450d2d51ee5eb78b :
    ∀ (x1 : ℝ), (0 : ℝ) ≤ x1 → ∀ (x3 : Fin (17 : ℕ) → Set (ℝ × ℝ)), (∀ (x4 : Fin (17 : ℕ)), MeasurableSet (x3 x4)) → (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → Disjoint (x3 x5) (x3 x6)) → (∀ (x6 : Fin (17 : ℕ)), x3 x6 ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1)) → (∀ (x7 : Fin (17 : ℕ)), (MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) (x3 x7) = (1 : ENNReal)) → (17 : ℝ) ≤ x1 ^ (2 : ℕ) := by
  intro x1 hx1 x3 hmeas hdisj hsub hvol
  have hU : (⋃ i : Fin 17, x3 i) ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1) :=
    Set.iUnion_subset fun i => hsub i
  have hkey : (17 : ENNReal) ≤
      MeasureTheory.volume (Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1)) := by
    calc (17 : ENNReal) = ∑ i : Fin 17, MeasureTheory.volume (x3 i) := by simp [hvol]
      _ = ∑' i : Fin 17, MeasureTheory.volume (x3 i) := (tsum_fintype _).symm
      _ = MeasureTheory.volume (⋃ i : Fin 17, x3 i) :=
          (MeasureTheory.measure_iUnion (fun i j hij => hdisj i j hij) hmeas).symm
      _ ≤ MeasureTheory.volume (Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1)) :=
          MeasureTheory.measure_mono hU
  rw [Conjectures.Cuts.Taskf4824f8a450d2d51ee5eb78b_aux.volume_box,
    ← ENNReal.ofReal_mul hx1] at hkey
  have h1 : ENNReal.ofReal (17 : ℝ) ≤ ENNReal.ofReal (x1 * x1) := by
    have hc : (17 : ENNReal) = ENNReal.ofReal (17 : ℝ) := by norm_num
    rw [← hc]; exact hkey
  have hreal : (17 : ℝ) ≤ x1 * x1 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  linarith
