import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open scoped Classical
open Finset

theorem smooth_exists : ∃ W : ℝ → ℝ, Regular W := by
  let g : ContDiffBump (5/8 : ℝ) := ⟨7/50, 3/20, by norm_num, by norm_num⟩
  refine ⟨g, fun j => g.contDiff, g.nonneg', ?_, fun _ => g.le_one, ?_⟩
  · rw [g.support_eq]
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    change |x - 5/8| < 3/20 at hx
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := hx
    apply g.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |x - 5/8| ≤ 7/50
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma upper_lip {W : ℝ → ℝ} (hW : Regular W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |W x - W y| ≤ B * |x - y| := by
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW.2.2.1
  obtain ⟨B,hB⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hc (hW.1 1) (by norm_num)
  refine ⟨B, B.property, fun x y => ?_⟩
  simpa only [Real.dist_eq] using hB.dist_le_mul x y

private lemma upper_e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp_ofReal_mul_I]

private lemma upper_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

private lemma upper_e_lower (x : ℝ) (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖1 - e x‖ := by
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  have ha : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div Real.pi]
    exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have hh := Real.mul_abs_le_abs_sin ha
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith

private lemma upper_moebius {q : ℕ} (hq : 1 ≤ q) :
    ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
  have ht : (1:ℝ) ≤ Nat.totient q := by
    exact_mod_cast (show 1 ≤ Nat.totient q from Nat.totient_pos.mpr hq)
  have hp : 0 < (Nat.totient q : ℝ) := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_one hp]
  refine le_trans ?_ ht
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))

private def upperSum (W : ℝ → ℝ) (Y : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 Y, (W ((m:ℝ)/Y) : ℂ) * e (m * β)

private lemma upper_M_le {q : ℕ} (hq : 1 ≤ q) (W : ℝ → ℝ) (Y : ℕ) (β : ℝ) :
    ‖M W Y q β‖ ≤ ‖upperSum W Y β‖ := by
  rw [M, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (upper_moebius hq)

private lemma upper_trivial {W : ℝ → ℝ} (hW : Regular W) (Y : ℕ) (β : ℝ) :
    ‖upperSum W Y β‖ ≤ (Y:ℝ) := by
  unfold upperSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 Y, (1:ℝ) := by
      refine sum_le_sum fun m _ => ?_
      rw [norm_mul, upper_e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hW.2.1 _)]
      exact hW.2.2.2.1 _
    _ = _ := by simp

private lemma upper_shift (g : ℕ → ℂ) {Y : ℕ} (h : g Y = g 0) :
    (∑ m ∈ Finset.Icc 1 Y, g (m-1)) = ∑ m ∈ Finset.Icc 1 Y, g m := by
  have ht (N : ℕ) : (∑ m ∈ Finset.Icc 1 N, (g m - g (m-1))) = g N - g 0 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      abel
  have hs := ht Y
  rw [sum_sub_distrib, h, sub_self] at hs
  exact (sub_eq_zero.mp hs).symm

private lemma upper_telescoping {W : ℝ → ℝ} (hW : Regular W) {Y : ℕ}
    (hY : 1 ≤ Y) (β : ℝ) :
    (1 - e β) * upperSum W Y β =
      ∑ m ∈ Finset.Icc 1 Y, ((W ((m:ℝ)/Y) - W (((m-1:ℕ):ℝ)/Y) : ℝ) : ℂ) * e (m * β) := by
  have hy : (Y:ℝ) ≠ 0 := by positivity
  have hw0 : W 0 = 0 := by
    by_contra hn
    have hl := (hW.2.2.1 (show (0:ℝ) ∈ Function.support W from hn)).1
    norm_num at hl
  have hw1 : W 1 = 0 := by
    by_contra hn
    have hu := (hW.2.2.1 (show (1:ℝ) ∈ Function.support W from hn)).2
    norm_num at hu
  let g : ℕ → ℂ := fun m => (W ((m:ℝ)/Y) : ℂ) * e (m * β)
  have ht : g Y = g 0 := by simp [g, hy, hw0, hw1]
  change (1 - e β) * (∑ m ∈ Finset.Icc 1 Y, g m) = _
  rw [sub_mul, one_mul, ← upper_shift g ht, mul_sum]
  nth_rw 1 [upper_shift g ht]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm1 := (mem_Icc.mp hm).1
  have he : e ((m:ℝ)*β) = e β * e (((m-1:ℕ):ℝ) * β) := by
    rw [← upper_e_add, Nat.cast_sub hm1, Nat.cast_one]
    congr 1
    ring
  unfold g
  rw [he, Complex.ofReal_sub]
  ring

private lemma upper_variation {W : ℝ → ℝ} (hW : Regular W) {Y : ℕ}
    (hY : 1 ≤ Y) (β B : ℝ) (hb : ∀ x y, |W x - W y| ≤ B * |x - y|) :
    ‖(1 - e β) * upperSum W Y β‖ ≤ B := by
  have hy : (0:ℝ) < Y := by positivity
  rw [upper_telescoping hW hY]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 Y, B / Y := by
      refine sum_le_sum fun m hm => ?_
      rw [norm_mul, upper_e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      apply (hb _ _).trans
      rw [Nat.cast_sub (mem_Icc.mp hm).1, Nat.cast_one, ← sub_div, sub_sub_cancel,
        abs_of_nonneg (by positivity), mul_one_div]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_div_cancel₀ _ hy.ne']

theorem M_decay (W : ℝ → ℝ) (hW : Regular W) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y q : ℕ, 1 ≤ Y → 1 ≤ q → ∀ β : ℝ, |β| ≤ 1/2 →
      ‖M W Y q β‖ ≤ Y ∧ |β| * ‖M W Y q β‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := upper_lip hW
  refine ⟨B+1, by positivity, ?_⟩
  intro Y q hY hq β hβ
  have hm := upper_M_le hq W Y β
  refine ⟨hm.trans (upper_trivial hW Y β), ?_⟩
  have he : |β| ≤ ‖1 - e β‖ :=
    (show |β| ≤ 4*|β| by linarith only [abs_nonneg β]).trans (upper_e_lower β hβ)
  refine (mul_le_mul he hm (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [← norm_mul]
  exact (upper_variation hW hY β B hb).trans (by linarith)

end FB11
end
