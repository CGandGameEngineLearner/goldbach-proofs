import Mathlib

/-!
Exact finite interface for arbitrary subsets of active layers.  This file proves
only finite algebra: it does not estimate any prime-supported layer sum.
-/

namespace MobiusArbitraryLayerPositivePart

noncomputable section

def posPart (x : ℝ) : ℝ := max 0 x

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

theorem subset_sum_le_positive_part {ι : Type*} [DecidableEq ι]
    (U E : Finset ι) (f : ι → ℝ) (hEU : E ⊆ U) :
    (∑ x ∈ E, f x) ≤ ∑ x ∈ U, posPart (f x) := by
  calc
    (∑ x ∈ E, f x) ≤ ∑ x ∈ E, posPart (f x) := by
      apply Finset.sum_le_sum
      intro x hx
      exact le_max_right 0 (f x)
    _ ≤ ∑ x ∈ U, posPart (f x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hEU (by
        intro x hxU hxNotE
        exact posPart_nonneg (f x))

theorem positive_part_eq_positive_filter {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ U.filter (fun x => 0 < f x), f x) =
      ∑ x ∈ U, posPart (f x) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : 0 < f x
  · simp [posPart, h, max_eq_right (le_of_lt h)]
  · have hf : f x ≤ 0 := le_of_not_gt h
    simp [posPart, h, max_eq_left hf]

theorem all_subset_sums_iff_positive_part {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (f : ι → ℝ) (B : ℝ) :
    (∀ E : Finset ι, E ⊆ U → (∑ x ∈ E, f x) ≤ B) ↔
      (∑ x ∈ U, posPart (f x)) ≤ B := by
  constructor
  · intro h
    let E := U.filter (fun x => 0 < f x)
    have hEU : E ⊆ U := Finset.filter_subset _ _
    have hE := h E hEU
    rw [← positive_part_eq_positive_filter U f]
    exact hE
  · intro h E hEU
    exact (subset_sum_le_positive_part U E f hEU).trans h

/-!
For the Mobius statistic, one layer contributes
  -A1_s + C2_s - 27 L3_s + (625/2) L4_s.
The next theorem is the exact arbitrary-E closure criterion, retaining the
central-prime restriction and every logarithmic weight inside these inputs.
-/

structure LayerData where
  A1 : ℝ
  C2 : ℝ
  L3 : ℝ
  L4 : ℝ

def contribution (x : LayerData) : ℝ :=
  -x.A1 + x.C2 - 27*x.L3 + (625/2 : ℝ)*x.L4

theorem arbitrary_layer_set_closure_iff {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (D : ι → LayerData) (B : ℝ) :
    (∀ E : Finset ι, E ⊆ U →
      (∑ s ∈ E, contribution (D s)) ≤ B) ↔
      (∑ s ∈ U, posPart (contribution (D s))) ≤ B :=
  all_subset_sums_iff_positive_part U (fun s => contribution (D s)) B

theorem retained_weighted_components (x : LayerData) :
    contribution x = (x.C2 - 27*x.L3) + ((625/2 : ℝ)*x.L4 - x.A1) := by
  simp [contribution]
  ring

/-! A count-envelope variant can be fed from separate per-layer pattern bounds. -/

def rho2 : ℝ := 1018081/960000
def rho4 : ℝ := 625/512

theorem contribution_le_count_envelope (A1 A2 A3 A4 C2 L3 L4 : ℝ)
    (hA1 : 0 ≤ A1) (hC2 : C2 ≤ rho2*A2)
    (hL3 : (81/125 : ℝ)*A3 ≤ 27*L3)
    (hL4 : (625/2 : ℝ)*L4 ≤ rho4*A4) :
    -A1+C2-27*L3+(625/2 : ℝ)*L4 ≤
      -A1+rho2*A2-(81/125 : ℝ)*A3+rho4*A4 := by
  unfold rho2 rho4 at *
  linarith

theorem positive_part_mono {x y : ℝ} (hxy : x ≤ y) :
    posPart x ≤ posPart y := by
  exact max_le_max le_rfl hxy

theorem count_positive_part_layer_bound {A1 A2 A3 A4 C2 L3 L4 : ℝ}
    (hA1 : 0 ≤ A1) (hC2 : C2 ≤ rho2*A2)
    (hL3 : (81/125 : ℝ)*A3 ≤ 27*L3)
    (hL4 : (625/2 : ℝ)*L4 ≤ rho4*A4) :
    posPart (-A1+C2-27*L3+(625/2 : ℝ)*L4) ≤
      posPart (-A1+rho2*A2-(81/125 : ℝ)*A3+rho4*A4) :=
  positive_part_mono (contribution_le_count_envelope A1 A2 A3 A4 C2 L3 L4
    hA1 hC2 hL3 hL4)

theorem fixed_margin_closure {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (D : ι → LayerData) (M theta eta : ℝ)
    (hBudget : (∑ s ∈ U, posPart (contribution (D s))) ≤ M/6-eta*theta) :
    ∀ E : Finset ι, E ⊆ U →
      (∑ s ∈ E, contribution (D s)) ≤ M/6-eta*theta := by
  intro E hEU
  exact (subset_sum_le_positive_part U E (fun s => contribution (D s)) hEU).trans hBudget


end
end MobiusArbitraryLayerPositivePart
