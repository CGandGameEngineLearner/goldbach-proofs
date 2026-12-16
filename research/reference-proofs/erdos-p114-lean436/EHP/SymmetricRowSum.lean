module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EHP

set_option maxHeartbeats 800000

/-- An elementary Schur bound for a symmetric nonnegative matrix.
The conclusion includes absolute summability of the quadratic form. -/
theorem symmetric_row_sum_bound {ι : Type*} (K : ι → ι → ℝ) (a : ι → ℝ) (T : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i)
    (hrow : ∀ i, Summable (K i)) (hT : ∀ i, (∑' j, K i j) ≤ T)
    (ha : ∀ i, 0 ≤ a i) (ha2 : Summable (fun i => (a i)^2)) :
    Summable (fun ij : ι × ι => K ij.1 ij.2*a ij.1*a ij.2) ∧
      (∑' ij : ι × ι, K ij.1 ij.2*a ij.1*a ij.2) ≤ T*(∑' i, (a i)^2) := by
  let A : ι × ι → ℝ := fun ij => (a ij.1)^2*K ij.1 ij.2
  have hA0 (ij : ι × ι) : 0 ≤ A ij := by
    change 0 ≤ (a ij.1)^2*K ij.1 ij.2
    exact mul_nonneg (sq_nonneg (a ij.1)) (hK ij.1 ij.2)
  have hrows (i : ι) : Summable (fun j => A (i,j)) := by
    change Summable (fun j => (a i)^2*K i j)
    exact (hrow i).mul_left ((a i)^2)
  have hrowBound (i : ι) : (∑' j, A (i,j)) ≤ T*(a i)^2 := by
    simp only [A, tsum_mul_left]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hT i) (sq_nonneg (a i))
  have houter : Summable (fun i => ∑' j, A (i,j)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => hA0 (i,j)))
      hrowBound (ha2.mul_left T)
  have hA : Summable A := (summable_prod_of_nonneg hA0).mpr ⟨hrows, houter⟩
  have hABound : (∑' ij, A ij) ≤ T*(∑' i, (a i)^2) := by
    rw [hA.tsum_prod]
    have hh := Summable.tsum_le_tsum hrowBound houter (ha2.mul_left T)
    simpa only [tsum_mul_left] using hh
  let B : ι × ι → ℝ := fun ij => A (ij.2,ij.1)
  have hB : Summable B := (Equiv.prodComm ι ι).summable_iff.mpr hA
  have hBsum : (∑' ij, B ij) = ∑' ij, A ij := (Equiv.prodComm ι ι).tsum_eq A
  let C : ι × ι → ℝ := fun ij => (A ij+B ij)/2
  have hC : Summable C := (hA.add hB).div_const 2
  have hbound (ij : ι × ι) : K ij.1 ij.2*a ij.1*a ij.2 ≤ C ij := by
    have hsq := mul_nonneg (hK ij.1 ij.2) (sq_nonneg (a ij.1-a ij.2))
    dsimp only [C, B, A]
    rw [← hKs ij.1 ij.2]
    nlinarith only [hsq]
  have hnonneg (ij : ι × ι) : 0 ≤ K ij.1 ij.2*a ij.1*a ij.2 := by
    exact mul_nonneg (mul_nonneg (hK _ _) (ha _)) (ha _)
  have hsum := Summable.of_nonneg_of_le hnonneg hbound hC
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' ij, C ij := Summable.tsum_le_tsum hbound hsum hC
    _ = ∑' ij, A ij := by
      simp only [C, tsum_div_const, hA.tsum_add hB, hBsum]
      ring
    _ ≤ _ := hABound

end EHP
