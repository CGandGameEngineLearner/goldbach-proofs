import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

/- SPDX-License-Identifier: Apache-2.0
Allowance estimate adapted from OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaAV/SF/Edge/Packing.lean.
See also the credits in ShaFiniteness.Edge.Packing. -/
theorem Conjectures.Bsd.ShaAvSfEdgeThermalAllowance : (Conjectures.Bsd.ShaAvSfRestV1.EdgeChi.SfEdgeThermalAllowance) := by
  have aux (δ θ B : ℝ) (hd : 0 < δ) (ht : 0 < θ) (he : θ = 1 - 2 * δ)
      (hh : 1 / 2 ≤ θ) (hB : 0 ≤ B) :
      B / (2 * θ) ≤ B / 2 + 2 * δ * B := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hd.le hB)
    rw [he] at h ⊢
    linear_combination 4 * h
  refine ⟨?_, aux, ?_, ?_⟩
  · intro P δ θ g N B hp hd ht he hh ht1 _ hg _ hN hB hB' hfin
    have b := mul_le_mul_of_nonneg_left hB' hd.le
    have n := mul_le_mul_of_nonneg_left hN hd.le
    have t := (mul_le_mul_of_nonneg_left hg ht.le).trans (mul_le_of_le_one_left hp.le ht1)
    linarith only [aux δ θ B hd ht he hh hB, b, n, t, hfin]
  · intro ι s hs f B h
    exact Finset.sup'_le hs f h
  · intro P δ hp hd
    calc
      δ + δ ≤ 1 / (2 * P ^ 6) + 1 / (2 * P ^ 6) := add_le_add hd hd
      _ = 1 / P ^ 6 := by field_simp <;> ring
