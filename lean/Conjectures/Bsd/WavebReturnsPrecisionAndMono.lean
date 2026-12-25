import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1

theorem Conjectures.Bsd.WavebReturnsPrecisionAndMono : (Conjectures.Bsd.LowerAccelV1.WaveBSplit.ReturnsPrecisionAndMono) := by
  unfold Conjectures.Bsd.LowerAccelV1.WaveBSplit.ReturnsPrecisionAndMono
  refine ⟨?_, ?_, ?_⟩
  · unfold Conjectures.Bsd.MegaC14C15.Mix.returnPrecision
    have smaller (m n : ℕ) (hn : n < m) : 1 / (10:ℝ)^m < 1 / (10:ℝ)^n := by
      apply one_div_lt_one_div_of_lt (by positivity)
      exact pow_lt_pow_right₀ (by norm_num : (1:ℝ)<10) hn
    have pos (m:ℕ) : 0 < 1 / (10:ℝ)^m := by positivity
    set_option maxRecDepth 4096 in
    exact ⟨pos 300, smaller 300 41 (by decide), smaller 300 40 (by decide),
      smaller 300 27 (by decide), smaller 300 13 (by decide), smaller 300 8 (by decide)⟩
  · intro T W a M gs v R c p w U h
    exact ⟨⟨w,U,h⟩,h.toRegular,h.pos,h.ne_bot,h.cost⟩
  · intro T W a M gs v R c p w U h
    exact ⟨h.toRegular,h.pos,h.rank,h.cost⟩
