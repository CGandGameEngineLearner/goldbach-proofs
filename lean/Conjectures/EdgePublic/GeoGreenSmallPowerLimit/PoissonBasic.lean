import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Lattice

noncomputable section
namespace GLim.Tri.PS
open MeasureTheory Filter Asymptotics
open scoped Real FourierTransform

def wt (x : ℝ) := (1 + x^2)⁻¹

lemma wt_pos (x : ℝ) : 0 < wt x := by unfold wt; positivity

lemma wt_le (x : ℝ) : wt x ≤ 1 := by
  unfold wt
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])

lemma wt_inv_sq {x : ℝ} (h : x ≠ 0) : wt x ≤ 1 / x^2 := by
  rw [wt,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma wt_summable : Summable fun k : ℤ => wt k := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr
    (by norm_num : 1 < (2:ℕ))) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with k hk
  rw [Real.norm_of_nonneg (wt_pos _).le]
  exact wt_inv_sq (by exact_mod_cast hk)

lemma wt_integrable : Integrable wt := integrable_inv_one_add_sq

lemma summable_prod_wt {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℤ × ℤ → E} (C : ℝ) (h : ∀ p, ‖F p‖ ≤ C * wt p.1 * wt p.2) :
    Summable F :=
  Summable.of_norm_bounded
    (summable_mul_of_summable_norm (wt_summable.mul_left C).norm wt_summable.norm) h

private lemma ps_one {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * wt x)
    (hs : Summable fun m : ℤ => 𝓕 f m) :
    (∑' n : ℤ, f n) = ∑' m : ℤ, 𝓕 f m := by
  have ho : IsBigO (cocompact ℝ) f fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [(isCompact_singleton (x := (0:ℝ))).compl_mem_cocompact] with x hx
    have hx' : x ≠ 0 := hx
    refine (h x).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [Real.rpow_neg (abs_nonneg x), Real.rpow_two, sq_abs, Real.norm_of_nonneg (by positivity),
      ← one_div]
    exact wt_inv_sq hx'
  simpa using Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf one_lt_two ho hs 0

def phase (m x : ℝ) := Complex.exp (↑(-2 * π * x * m) * Complex.I)

lemma phase_norm (m x : ℝ) : ‖phase m x‖ = 1 := by rw [phase,Complex.norm_exp]; simp

lemma phase_integral (f : ℝ → ℂ) (m : ℝ) :
    𝓕 f m = ∫ x : ℝ, phase m x * f x :=
  Real.fourier_real_eq_integral_exp_smul f m

def row (F : ℝ → ℝ → ℂ) (m : ℝ) (y : ℝ) := 𝓕 (fun x => F x y) m

variable {F : ℝ → ℝ → ℂ} {C : ℝ}

lemma row_cont (hcx : ∀ y, Continuous (fun x => F x y)) (hcy : ∀ x, Continuous (F x))
    (hc : 0 ≤ C) (h : ∀ x y, ‖F x y‖ ≤ C * wt x * wt y) (m : ℝ) :
    Continuous (row F m) := by
  unfold row
  simp_rw [phase_integral]
  refine continuous_of_dominated (fun y => ?_) (fun y => .of_forall fun x => ?_)
    (wt_integrable.const_mul C) (.of_forall fun x => continuous_const.mul (hcy x))
  · apply Continuous.aestronglyMeasurable
    exact (show Continuous (phase m) by unfold phase; fun_prop).mul (hcx y)
  · rw [norm_mul,phase_norm,one_mul]
    exact (h x y).trans (mul_le_of_le_one_right (mul_nonneg hc (wt_pos _).le) (wt_le _))

lemma row_bd (h : ∀ x y, ‖F x y‖ ≤ C * wt x * wt y) (m y : ℝ) :
    ‖row F m y‖ ≤ (C * ∫ x, wt x) * wt y := by
  rw [row,phase_integral]
  refine (norm_integral_le_of_norm_le ((wt_integrable.const_mul C).mul_const (wt y))
    (.of_forall fun x => ?_)).trans_eq ?_
  · rw [norm_mul,phase_norm,one_mul]; exact h x y
  · rw [integral_mul_const,integral_const_mul]

lemma fourier_sum (hcx : ∀ y, Continuous (fun x => F x y))
    (h : ∀ x y, ‖F x y‖ ≤ C * wt x * wt y) (m : ℝ) :
    𝓕 (fun x => ∑' n : ℤ, F x n) m = ∑' n : ℤ, row F m n := by
  let g (n : ℤ) (x : ℝ) := phase m x * F x n
  have hb (n : ℤ) (x : ℝ) : ‖g n x‖ ≤ C * wt x * wt n := by
    unfold g
    rw [norm_mul,phase_norm,one_mul]
    exact h _ _
  have hi (n : ℤ) : Integrable (g n) := by
    refine ((wt_integrable.const_mul C).mul_const (wt n)).mono' ?_ (.of_forall (hb n))
    exact ((show Continuous (phase m) by unfold phase; fun_prop).mul (hcx n)).aestronglyMeasurable
  have hs : Summable fun n : ℤ => ∫ x, ‖g n x‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (wt_summable.mul_left (C * ∫ x, wt x))
    refine (integral_mono (hi n).norm ((wt_integrable.const_mul C).mul_const (wt n))
      (hb n)).trans_eq ?_
    rw [integral_mul_const,integral_const_mul]
  simp_rw [row,phase_integral,← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm

theorem ps_two (hcx : ∀ y, Continuous (fun x => F x y)) (hcy : ∀ x, Continuous (F x))
    (hc : 0 ≤ C) (h : ∀ x y, ‖F x y‖ ≤ C * wt x * wt y)
    (hs : Summable fun p : ℤ × ℤ => 𝓕 (row F p.1) p.2) :
    (∑' p : ℤ × ℤ, F p.1 p.2) = ∑' p : ℤ × ℤ, 𝓕 (row F p.1) p.2 := by
  have hF : Summable fun p : ℤ × ℤ => F p.1 p.2 := summable_prod_wt C fun p => h _ _
  have he (m : ℤ) : 𝓕 (fun x => ∑' n : ℤ, F x n) m = ∑' n : ℤ, 𝓕 (row F m) n := by
    rw [fourier_sum hcx h]
    exact ps_one (row_cont hcx hcy hc h m)
      (mul_nonneg hc (integral_nonneg fun x => (wt_pos x).le)) (row_bd h m) (hs.prod_factor m)
  have hd : Continuous fun x => ∑' n : ℤ, F x n := by
    refine continuous_tsum (fun n : ℤ => hcx n) (wt_summable.mul_left C) ?_
    intro n x
    exact (h x n).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc (wt_le x))
      (wt_pos _).le)
  have hb (x : ℝ) : ‖∑' n : ℤ, F x n‖ ≤ (C * ∑' n : ℤ, wt n) * wt x := by
    refine (tsum_of_norm_bounded (wt_summable.hasSum.mul_left (C * wt x))
      (fun n => h x n)).trans_eq ?_
    ring
  have hf : Summable fun m : ℤ => 𝓕 (fun x => ∑' n : ℤ, F x n) m :=
    hs.prod.congr fun m => (he m).symm
  rw [hF.tsum_prod, hs.tsum_prod, ps_one hd (mul_nonneg hc
    (tsum_nonneg fun n => (wt_pos _).le)) hb hf]
  exact tsum_congr he

end GLim.Tri.PS
end
