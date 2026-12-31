import Conjectures.TriangleLogSaving.Dc06.Bulk

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- From our earlier estimate using EstermannAlmostAllPolylog (registry seed contribution).
open Filter
noncomputable section
namespace LongE

theorem short (B : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ((thin (7*Y/8)).card:ℝ) ≤ Y/(Real.log Y)^B/2 := by
  obtain ⟨C,hC,hc⟩ := band_many (B+1)
  have ht : Tendsto (fun Y : ℕ => 7*Y/8) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (8*b)] with Y h
    omega
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht))
  filter_upwards [ht.eventually hc, hl.eventually (eventually_ge_atTop (2*2^B*C)),
    eventually_ge_atTop (8:ℕ)] with Y h hcst hY
  let x := 7*Y/8
  change 2*2^B*C ≤ Real.log x at hcst
  change ((thin x).card:ℝ) * (Real.log x)^(B+1) ≤ C * x at h
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hx : 0 < Real.log x := lt_of_lt_of_le (by positivity) hcst
  have hxy : (x:ℝ) ≤ Y := by exact_mod_cast (show x ≤ Y by unfold x; omega)
  have hlog : Real.log Y ≤ 2 * Real.log x := by
    have hm : (Y:ℝ) ≤ 2*x := by exact_mod_cast (show Y ≤ 2*x by unfold x; omega)
    have hx2 : (2:ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by unfold x; omega)
    have hq : (Y:ℝ) ≤ (x:ℝ)^2 := hm.trans (by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hq
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hx
  calc
    _ ≤ (thin x).card * (2:ℝ) * (2*Real.log x)^B * Real.log x := by gcongr
    _ = 2*2^B * ((thin x).card * (Real.log x)^(B+1)) := by rw [mul_pow,pow_succ]; ring
    _ ≤ 2*2^B * (C * Y) := mul_le_mul_of_nonneg_left (h.trans (by gcongr)) (by positivity)
    _ = (Y:ℝ)*(2*2^B*C) := by ring
    _ ≤ _ := by gcongr

end LongE
