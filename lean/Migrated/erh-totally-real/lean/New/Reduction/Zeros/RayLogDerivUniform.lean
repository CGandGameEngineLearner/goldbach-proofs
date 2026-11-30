import New.Reduction.Zeros.HeckeConvexity

/-!
# The logarithmic derivative of ray class L-functions, uniformly in the modulus

For a fixed number field `k` there is one constant `C` such that for every nonzero modulus `m`,
every ray class character `χ` of modulus `m` and every `s` with `re s ≥ 249 / 256`,
`‖logDeriv (entireRayHeckeL k χ) s‖ ≤ C * log (N m + 3 + |im s|)`.

The inputs are the half-plane `re s > 31 / 32` without zeros
(`New.exists_entire_rayHeckeL_ne_zero_of_re_gt`), the growth bound that is uniform in the modulus
(`New.norm_entireRayHeckeL_le_poly_uniform`), the lower bound on `re s = 2`, and the
Borel–Carathéodory inequality on the disc about `2 + i t` of radius `527 / 512`.
-/

noncomputable section

open Complex Real Set Filter Topology Metric NumberField
open DedekindZetaZeroFree
open scoped Classical

namespace New

/-- The completed entire function of a ray class character of nonzero modulus satisfies its
defining property. -/
theorem isEntireRayHeckeL_entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (χ : RayClassCharacter k m) :
    IsEntireRayHeckeL k χ (entireRayHeckeL k χ) := by
  obtain ⟨L, hL, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm χ
  rwa [entireRayHeckeL_eq_of_isEntireRayHeckeL hL]

/-- **Uniform logarithmic-derivative bound.** For a number field `k` there is `C > 0` such that
for every nonzero modulus `m`, every ray class character `χ` of modulus `m` with values of norm at
most one, and every `s` with `re s ≥ 249 / 256`,
`‖logDeriv (entireRayHeckeL k χ) s‖ ≤ C * log (N m + 3 + |im s|)`. -/
theorem norm_logDeriv_entireRayHeckeL_le_uniform (k : Type) [Field k] [NumberField k] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Ideal (𝓞 k)) (_ : m ≠ ⊥) (χ : RayClassCharacter k m),
      (∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1) → ∀ s : ℂ, 249 / 256 ≤ s.re →
        ‖logDeriv (entireRayHeckeL k χ) s‖ ≤
          C * Real.log ((Ideal.absNorm m : ℝ) + 3 + |s.im|) := by
  obtain ⟨A₀, hA₀⟩ := norm_entireRayHeckeL_le_poly_uniform k
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set c_low : ℝ := rexp (-∑' v : FinPlace k, (v.q : ℝ) ^ (-2 : ℝ))
  have hc_low_pos : 0 < c_low := Real.exp_pos _
  set K : ℕ := Nat.ceil (Real.log (1 / c_low) / Real.log 4) + 1
  have h4K : 1 / c_low ≤ (4 : ℝ) ^ K := by
    have hlogB : Real.log (1 / c_low) ≤ (K : ℝ) * Real.log 4 := by
      have hceil : Real.log (1 / c_low) / Real.log 4 ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      exact (div_le_iff₀ hlog4).1 hceil
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / c_low), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact Real.exp_le_exp.2 hlogB
  set D : ℝ := 3 / 4 * (Module.finrank ℚ k : ℝ) + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set R : ℝ := 527 / 512
  set R' : ℝ := 33 / 32
  set δ : ℝ := 1 / 512
  set E : ℕ := 2 * A₀ + K + 1
  set C : ℝ := max (D / Real.log 3) (2 * (E : ℝ) * R / δ ^ 2)
  refine ⟨C, lt_of_lt_of_le (div_pos hD_pos hlog3) (le_max_left _ _), fun m hm χ hχ s hs ↦ ?_⟩
  have hL := isEntireRayHeckeL_entireRayHeckeL k hm χ
  set L := entireRayHeckeL k χ
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm m := by
    have : Ideal.absNorm m ≠ 0 := fun h ↦ hm (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set X : ℝ := (Ideal.absNorm m : ℝ) + 3 + |s.im|
  have hX4 : 4 ≤ X := by dsimp only [X]; linarith [abs_nonneg s.im]
  have h_log_ge : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hlogX_pos : 0 < Real.log X := hlog3.trans_le h_log_ge
  by_cases hs2 : 2 ≤ s.re
  · exact (norm_logDeriv_entireRayHeckeL_le_of_two_le_re hχ hL hs2).trans <|
      (div_mul_cancel₀ D hlog3.ne').symm.trans_le <|
      mul_le_mul (le_max_left _ _) h_log_ge hlog3.le (by positivity)
  push Not at hs2
  let c : ℂ := ⟨2, s.im⟩
  have hc_re : c.re = 2 := rfl
  have hR_pos : 0 < R := by norm_num [R]
  have hRR' : R < R' := by norm_num [R, R']
  have h_ball_re (w : ℂ) (hw : w ∈ ball c R') : 31 / 32 < w.re := by
    have h1 := (abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [sub_re, hc_re] at h1
    have := (abs_lt.1 h1).1
    norm_num [R'] at this
    linarith
  have h_closed_re_hi (w : ℂ) (hw : w ∈ closedBall c R) : w.re ≤ 4 := by
    have h1 := (abs_re_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_re, hc_re] at h1
    have := (abs_le.1 h1).2
    norm_num [R] at this
    linarith
  have h_closed_im (w : ℂ) (hw : w ∈ closedBall c R) : |w.im| ≤ |s.im| + 2 := by
    have h1 := (abs_im_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    rw [sub_im] at h1
    have htri : |w.im| - |s.im| ≤ |w.im - s.im| := abs_sub_abs_le_abs_sub w.im s.im
    have hc_im : c.im = s.im := rfl
    rw [hc_im] at h1
    norm_num [R] at h1
    linarith
  set M : ℝ := X ^ E
  have hM_gt : 1 < M := one_lt_pow₀ (by linarith : (1 : ℝ) < X) (by omega)
  have hg_bound (w : ℂ) (hw : w ∈ closedBall c R) : ‖L w / L c‖ ≤ M := by
    have hw_lo : -1 / 10 ≤ w.re := by
      have := h_ball_re w (closedBall_subset_ball hRR' hw)
      linarith
    have hw_hi : w.re ≤ 4 := h_closed_re_hi w hw
    have h_num : ‖L w‖ ≤ X ^ (2 * A₀) := by
      calc ‖L w‖ ≤ ((Ideal.absNorm m : ℝ) + 3 + |w.im|) ^ A₀ := hA₀ m hm χ L hL w hw_lo hw_hi
        _ ≤ (X ^ 2) ^ A₀ := by
            refine pow_le_pow_left₀ (by positivity) ?_ A₀
            have := h_closed_im w hw
            dsimp only [X] at hX4 ⊢
            nlinarith [abs_nonneg s.im, abs_nonneg w.im]
        _ = X ^ (2 * A₀) := by rw [← pow_mul]
    have h_den : c_low ≤ ‖L c‖ := norm_entireRayHeckeL_ge_of_re_eq_two hχ hL hc_re.ge
    rw [norm_div]
    calc ‖L w‖ / ‖L c‖ ≤ X ^ (2 * A₀) / c_low :=
          div_le_div₀ (by positivity) h_num hc_low_pos h_den
      _ = X ^ (2 * A₀) * (1 / c_low) := by ring
      _ ≤ X ^ (2 * A₀) * (4 : ℝ) ^ K := mul_le_mul_of_nonneg_left h4K (by positivity)
      _ ≤ X ^ (2 * A₀) * X ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hX4 K) (by positivity)
      _ ≤ X ^ (2 * A₀) * X ^ K * X := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = M := by dsimp only [M, E]; ring
  have hs_dist : ‖s - c‖ = 2 - s.re := by
    rw [show s - c = ((s.re - 2 : ℝ) : ℂ) from Complex.ext (by simp [c]) (by simp [c]),
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
  have hs_mem : s ∈ ball c R := by
    rw [mem_ball_iff_norm, hs_dist]; norm_num [R]; linarith
  have h_gap : δ ≤ R - ‖s - c‖ := by rw [hs_dist]; norm_num [R, δ]; linarith
  have hδ_pos : 0 < δ := by norm_num [δ]
  have h_bc : ‖logDeriv L s‖ ≤ (2 * (E : ℝ) * R / δ ^ 2) * Real.log X := by
    have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_gt.le
    calc ‖logDeriv L s‖ ≤ 2 * Real.log M * R / (R - ‖s - c‖) ^ 2 :=
          borel_caratheodory_norm_logDeriv_le hR_pos hRR' hM_gt
            hL.1.differentiableOn
            (fun w hw ↦ entireRayHeckeL_ne_zero_of_re_gt k hm χ (h_ball_re w hw)) hg_bound hs_mem
      _ ≤ 2 * Real.log M * R / δ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos)
            (pow_le_pow_left₀ hδ_pos.le h_gap 2)
      _ = (2 * (E : ℝ) * R / δ ^ 2) * Real.log X := by
          simp only [M, Real.log_pow]; ring
  exact h_bc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_pos.le)

end New

end
