import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlockCrit2A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlockCrit2B

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

/-- Sharp RH-conditional bound on `E1Sum K k s` for `1/2 + δ0 ≤ s.re ≤ 1`. -/
lemma E1Sum_crit_bound (hRH : RiemannHypothesis) {K k : ℕ} {δ0 : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4)
    {s : ℂ} (hs_lo : 1 / 2 + δ0 ≤ s.re) (hs_hi : s.re ≤ 1) :
    ‖E1Sum K k s‖ ≤
      (10 ^ 26 / δ0 ^ 6) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
        q00UB K k * ((K ^ 2 : ℕ) : ℝ) ^ (1 / 2 + δ0 - s.re) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |s.im| by linarith [abs_nonneg s.im])]
  have hq00_nn : 0 ≤ q00Blk K k := by unfold q00Blk; positivity
  set Sa : ℂ → ℂ := primeSum K (2 * K)
  set Sb : ℂ → ℂ := primeSum (2 * K) (4 * K)
  let F_b : ℂ → ℂ := fun z => (B1 (aBox K) (z - 1 - s)) ^ 4 * Sa (s + 1 - z) * Sb (s + 1 - z)
  let g : ℂ → ℂ := fun z => F_b z * (-(deriv Z z / Z z) + 1 / (z - 1))
  obtain ⟨S_Λ, S_p, hE1_eq, hpp_err, hSΛ_eq⟩ := E1Sum_crit_setup hRH hK hkK hδ0 hδ1 hs_lo hs_hi
  have hres_bd := E1Sum_crit_res_bound hRH hK hkK hδ0 hδ1 hs_lo hs_hi
  have hint_bd := E1Sum_crit_int_bound hRH hK hkK hδ0 hδ1 hs_lo hs_hi
  rw [hE1_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq00_nn]
  have htri : ‖Sa s * Sb s - S_p‖ ≤ ‖S_Λ - S_p‖ + ‖(1 - (B1 (aBox K) s) ^ 4) * Sa s * Sb s‖ +
      ‖(1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ := by
    rw [show Sa s * Sb s - S_p = (S_Λ - S_p) + (Sa s * Sb s - S_Λ) by ring]
    have hSΛ' : Sa s * Sb s - S_Λ = (1 - (B1 (aBox K) s) ^ 4) * Sa s * Sb s -
        (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) := hSΛ_eq
    rw [hSΛ']
    have hns1 := norm_add_le (S_Λ - S_p) ((1 - (B1 (aBox K) s) ^ 4) * Sa s * Sb s -
        (1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I))
    have hns2 := norm_sub_le ((1 - (B1 (aBox K) s) ^ 4) * Sa s * Sb s)
        ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I))
    linarith
  have hpp' : q00Blk K k * ‖S_Λ - S_p‖ ≤ (10 ^ 24 / δ0 ^ 6) * (Real.log N) ^ 12 *
      (Real.log (2 + |s.im|)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
    refine hpp_err.trans ?_
    have hlog9 : Real.log (9 * N) ≤ 2 * Real.log N := by
      have : 9 * N ≤ N ^ 2 := by nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
      have := Real.log_le_log (by linarith [hb.hN_pos]) this; rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hln2 : (Real.log N) ^ 2 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
    have hlt1 : (1 : ℝ) ≤ 4 * (Real.log (2 + |s.im|)) ^ 2 := by nlinarith
    have hδ1' : 1 ≤ 1 / δ0 ^ 6 := (le_div_iff₀ (pow_pos hδ0 6)).mpr (by
      have hsq : δ0 ^ 2 ≤ 1 := by nlinarith
      have h4 : δ0 ^ 4 ≤ 1 := by nlinarith [sq_nonneg δ0]
      nlinarith [pow_nonneg hδ0.le 4])
    have hq00UB_nn : 0 ≤ q00UB K k := by unfold q00UB; positivity
    have hWn_nn : 0 ≤ (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
        q00UB K k * N ^ (1 / 2 + δ0 - s.re) :=
      mul_nonneg (mul_nonneg (by positivity) hq00UB_nn) (by positivity)
    calc 32000 * (Real.log (9 * N)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re)
        ≤ 32000 * (2 * Real.log N) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith [hb.hN_ge1])) hlog9 2) (by norm_num)) hq00UB_nn) (by positivity)
      _ ≤ 128000 * (Real.log N) ^ 12 * (4 * (Real.log (2 + |s.im|)) ^ 2) *
            q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
          have hstep2 : 32000 * (2 * Real.log N) ^ 2 ≤ 128000 * (Real.log N) ^ 12 := by nlinarith
          have hstep : 32000 * (2 * Real.log N) ^ 2 ≤ 128000 * (Real.log N) ^ 12 * (4 * (Real.log (2 + |s.im|)) ^ 2) :=
            hstep2.trans (le_mul_of_one_le_right (by positivity) hlt1)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hq00UB_nn) (by positivity)
      _ = 512000 * ((Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
            q00UB K k * N ^ (1 / 2 + δ0 - s.re)) := by ring
      _ ≤ (10 ^ 24 / δ0 ^ 6) * ((Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
            q00UB K k * N ^ (1 / 2 + δ0 - s.re)) :=
          mul_le_mul_of_nonneg_right (by
            have : (512000 : ℝ) ≤ 10 ^ 24 := by norm_num
            have h1 := mul_le_mul_of_nonneg_left hδ1' (by norm_num : (0:ℝ) ≤ 10 ^ 24)
            linarith [show 10 ^ 24 * (1 / δ0 ^ 6) = 10 ^ 24 / δ0 ^ 6 by ring]) hWn_nn
      _ = _ := by ring
  set Wn := (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 * q00UB K k * N ^ (1 / 2 + δ0 - s.re) / δ0 ^ 6
  have hq00UB_nn : 0 ≤ q00UB K k := by unfold q00UB; positivity
  have h12 : (10 ^ 24 + 10 ^ 24 + 3 * 10 ^ 25) * Wn ≤ 10 ^ 26 * Wn :=
    mul_le_mul_of_nonneg_right (by norm_num)
      (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hq00UB_nn) (by positivity)) (by positivity))
  have hmul := mul_le_mul_of_nonneg_left htri hq00_nn
  have heq_r : (10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
      q00UB K k * N ^ (1 / 2 + δ0 - s.re) = 10 ^ 26 * Wn := by dsimp only [Wn]; ring
  have heq_s : (10 ^ 24 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
      q00UB K k * N ^ (1 / 2 + δ0 - s.re) +
      (10 ^ 24 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
      q00UB K k * N ^ (1 / 2 + δ0 - s.re) +
      (3 * 10 ^ 25 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
      q00UB K k * N ^ (1 / 2 + δ0 - s.re) = (10 ^ 24 + 10 ^ 24 + 3 * 10 ^ 25) * Wn := by dsimp only [Wn]; ring
  change q00Blk K k * ‖Sa s * Sb s - S_p‖ ≤ _; linarith

end BH04
end
