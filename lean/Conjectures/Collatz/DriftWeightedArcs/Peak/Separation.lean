import Conjectures.Collatz.DriftWeightedBoundary.Phase

/- A lower bound for the chord of the Collatz rotation. We need only
the unit separation of unequal integer powers of two and three. -/
noncomputable section
open Finset CollatzDriftPairs DWB
namespace DSP

def D (h : ℕ) : ℝ := ‖1 - atom 3 ^ h‖
def R (n : ℕ) : Finset ℕ := (Icc 1 (2*n)).filter (fun h => (n : ℝ) * D h ^ 100 ≤ 1)
def P (O : Finset ℕ) (h : ℕ) : ℂ := ∑ x ∈ O, atom x ^ h

private theorem log_next {x y : ℝ} (hx : 0 < x) (hxy : x+1 ≤ y) :
    1 / y ≤ Real.log y - Real.log x := by
  have hy : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' : 1 / y ≤ 1 - x / y := by field_simp; linarith
  linarith

private theorem log_apart {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    1 ≤ 2 * (m : ℝ) * |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_comm (2 * (m : ℝ)),← div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))]
  rcases lt_or_gt_of_ne hne with h|h
  · have hs : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    apply le_trans (one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ)+1)
      (by linarith : (m:ℝ)+1 ≤ 2*m))
    exact (log_next hm' le_rfl).trans (sub_le_sub (Real.log_le_log (by positivity) hs) le_rfl)
  · have hs : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact (one_div_le_one_div_of_le hm' (by linarith)).trans
      ((log_next hn' hs).trans (le_abs_self _))

private theorem chord {t : ℝ} (ht : |t| ≤ 1/2) :
    4 * |t| ≤ ‖Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) - 1‖ := by
  have hp := Real.pi_pos
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi * t) (by
    rw [abs_mul,abs_of_pos hp]
    nlinarith)
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private theorem shifted_chord {h k : ℕ}
    (hk : |(h : ℝ) * phase 3 - (k : ℝ)| ≤ 1/2) :
    4 * |(h : ℝ) * phase 3 - (k : ℝ)| ≤ D h := by
  rw [D,norm_sub_rev,atom,← Complex.exp_nat_mul]
  convert chord hk using 3
  rw [show Complex.I * ((2 * Real.pi * ((h : ℝ) * phase 3 - (k : ℝ)) : ℝ) : ℂ) =
      (h : ℂ) * (2 * Real.pi * Complex.I * (phase 3 : ℂ)) -
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_sub,Complex.exp_nat_mul_two_pi_mul_I,div_one]

theorem d_lower {h : ℕ} (hh : 0 < h) : 1 ≤ (3 : ℝ)^h * D h := by
  let k := ⌊(h : ℝ) * phase 3 + 1/2⌋₊
  have hp : 0 < phase 3 := div_pos (Real.log_pos (by norm_num)) log_two_pos
  have hk : |(h : ℝ) * phase 3 - (k : ℝ)| ≤ 1/2 := by
    have ha : (k : ℝ) ≤ (h : ℝ) * phase 3 + 1/2 := Nat.floor_le (by positivity)
    have hb : (h : ℝ) * phase 3 + 1/2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hne : (3:ℕ)^h ≠ 2^k := by
    intro he
    have h1 : (3:ℕ)^h % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [he] at h1
    by_cases hk0 : k = 0
    · rw [hk0,pow_zero] at he
      exact (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hh.ne').ne' he
    · simp [Nat.pow_mod,zero_pow hk0] at h1
  have hl := log_apart (by positivity) (by positivity) hne
  push_cast at hl
  rw [Real.log_pow,Real.log_pow] at hl
  have he : (h : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 =
      ((h : ℝ) * phase 3 - (k : ℝ)) * Real.log 2 := by
    unfold phase
    rw [Nat.cast_ofNat,sub_mul,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne']
  rw [he,abs_mul,abs_of_pos log_two_pos,mul_comm 2,mul_assoc] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (shifted_chord hk)
  nlinarith [abs_nonneg ((h : ℝ) * phase 3 - (k : ℝ)), Real.log_two_lt_d9]

end DSP
end
