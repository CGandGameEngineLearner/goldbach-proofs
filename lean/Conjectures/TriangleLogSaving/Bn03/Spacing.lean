import Conjectures.TriangleLogSaving.Bn03.Prelude
import Conjectures.TriangleLogSaving.Bi02.Recovery

/-! Separation of logarithmic frequencies on arbitrary intervals, retaining
the distance between the two indices in the denominator. -/
noncomputable section
namespace WindowBN
open VariationBI Finset

def spacing (n m : ℕ) : ℝ := (((n.dist m + 1 : ℕ) : ℝ))⁻¹

lemma spacing_pos (n m : ℕ) : 0 < spacing n m := by
  unfold spacing
  positivity

lemma spacing_comm (n m : ℕ) : spacing n m = spacing m n := by
  unfold spacing
  rw [Nat.dist_comm]

private theorem fiber_le (S : Finset ℕ) (n i : ℕ) :
    (S.filter fun m => n.dist m + 1 = i).card ≤ 2 := by
  have sub : (S.filter fun m => n.dist m + 1 = i) ⊆ {n - (i-1), n + (i-1)} := by
    intro m hm
    have h := (mem_filter.mp hm).2
    simp only [mem_insert, mem_singleton]
    unfold Nat.dist at h
    omega
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem spacing_sum {S : Finset ℕ} {X : ℕ} (hS : S ⊆ Finset.Icc 1 X)
    {n : ℕ} (hn : n ∈ S) :
    ∑ m ∈ S, spacing n m ≤ 2 * height X := by
  have hn' := Finset.mem_Icc.mp (hS hn)
  have hg (m : ℕ) (hm : m ∈ S) : n.dist m + 1 ∈ Finset.Icc 1 X := by
    have hm' := Finset.mem_Icc.mp (hS hm)
    rw [Finset.mem_Icc]
    unfold Nat.dist
    omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh : (∑ i ∈ Finset.Icc 1 X, (i:ℝ)⁻¹) ≤ height X := by
    have h := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h.trans (add_le_add le_rfl (Real.log_le_log hx (by linarith)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_fiberwise_of_maps_to (g := fun m => n.dist m + 1) hg (spacing n), mul_sum]
  refine sum_le_sum fun i _ => ?_
  have eq : ∀ m ∈ S.filter (fun m => n.dist m + 1 = i), spacing n m = (i:ℝ)⁻¹ :=
    fun m hm => by unfold spacing; rw [(mem_filter.mp hm).2]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_le S n i) (by positivity)

private theorem log_gap_ordered {X n m : ℕ} (hm : 1 ≤ m) (h : m < n) (hn : n ≤ X) :
    ((n.dist m + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) * |Real.log n - Real.log m| := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hn' : 0 < (n : ℝ) := by linarith
  have hnx : (n : ℝ) ≤ X := by exact_mod_cast hn
  have hg := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at hg
  have hh := (le_div_iff₀ hn').mp (le_sub_iff_add_le.mp hg)
  rw [Nat.dist_eq_sub_of_le_right h.le, Nat.cast_add, Nat.cast_one, Nat.cast_sub h.le]
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log n - Real.log m)) hn'.le
  have h2 := mul_le_mul_of_nonneg_right hnx (abs_nonneg (Real.log n - Real.log m))
  linarith only [hh, hmn, h1, h2]

theorem cross_bound {X n m : ℕ} (hn : n ∈ Finset.Icc 1 X) (hm : m ∈ Finset.Icc 1 X)
    (b c : ℝ) (hb : -(X:ℝ) ≤ b) (hc : c ≤ X) :
    ‖∫ t in Set.Ioc b c, wave n t * star (wave m t)‖ ≤ 4 * (X:ℝ) * spacing n m := by
  have hs := spacing_pos n m
  rcases le_total b c with hbc|hbc
  · rw [← intervalIntegral.integral_of_le hbc]
    by_cases he : n = m
    · subst m
      have hsp : spacing n n = 1 := by simp [spacing, Nat.dist]
      simp only [wave_mul_star_self, hsp, mul_one, intervalIntegral.integral_const,
        norm_smul, Real.norm_eq_abs, norm_one, abs_of_nonneg (sub_nonneg.mpr hbc)]
      linarith
    let z : ℂ := ((Real.log n - Real.log m : ℝ) : ℂ) * Complex.I
    have hh : ((n.dist m + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) * ‖z‖ := by
      simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨hn1,hnx⟩ := Finset.mem_Icc.mp hn
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hm
      rcases lt_or_gt_of_ne he with h|h
      · rw [Nat.dist_comm, abs_sub_comm]
        exact log_gap_ordered hn1 h hmx
      · exact log_gap_ordered hm1 h hnx
    have hz : z ≠ 0 := by
      intro he'
      rw [he', norm_zero, mul_zero] at hh
      exact (not_lt_of_ge hh) (by positivity)
    have hw (t : ℝ) : wave n t * star (wave m t) = Complex.exp (z * t) := by
      simp only [wave, z, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
      congr 1
      ring
    have hx (u : ℝ) : ‖Complex.exp (z * u)‖ = 1 := by
      simp only [Complex.norm_exp, z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]
    simp_rw [hw]
    rw [integral_exp_mul_complex hz, norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
    refine (norm_sub_le _ _).trans ?_
    rw [hx, hx, spacing, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hh]
  · rw [Set.Ioc_eq_empty_of_le hbc, MeasureTheory.setIntegral_empty, norm_zero]
    positivity

end WindowBN
end
