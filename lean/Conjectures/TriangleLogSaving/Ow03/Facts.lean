import Conjectures.TriangleLogSaving.Ow03.Goal

namespace OW03
open PairErasure Finset OV01 OV03 OW02

set_option maxRecDepth 8192 in
theorem small_base : Small base := by unfold Small; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem check_bounds : ∀ b ∈ range 42, ∀ i ∈ I, |valR b i| < 2^36 := by
  decide +kernel

theorem small_valR {b : ℕ} (hb : b < 42) : Small (valR b) :=
  check_bounds b (mem_range.mpr hb)

theorem orth_base (v : ℕ → ℝ) : ∑ i ∈ I, (base i : ℝ) * lin v i = 0 :=
  relation v (by decide : 171 ∈ checks)

theorem orth_valR {b : ℕ} {v : ℕ → ℝ} (hb : b < 42) (h : obs (w b) v = 0) :
    ∑ i ∈ I, (valR b i : ℝ) * lin v i = 0 := by
  have g := pairing (fix_sub (fix_mem (mem_range.mpr hb))) v
  refine (sum_congr rfl ?_).trans (g.trans ?_)
  · intro i hi
    rw [valR,response_eq b hi]
  · rw [show obs (OU02.winner b) v = 0 from h,mul_zero]

end OW03
