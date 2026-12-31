import Conjectures.TriangleLogSaving.Gi02.PriorOutside
import Conjectures.TriangleLogSaving.Gi02.PriorPulse

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses our GH08 logarithmic layers and DC04 major arc definitions.
open Finset Filter Real DR AreaH
open scoped Topology Classical
namespace FArc

private theorem densBound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
      |density n hi j η - main hi j| ≤ C/log n := by
  obtain ⟨A,hA,ha⟩ := inside
  obtain ⟨B,hB,hb⟩ := outside
  refine ⟨10*A+B, by positivity, ?_⟩
  filter_upwards [ha,hb,parts,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop 0)] with n h₁ h₂ hp hn
  change 0 < log n at hn
  intro hi j η hη
  obtain ⟨hw,hp'⟩ := hp hi j η hη
  rw [add_div, mul_div_assoc]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (h₂ hi j η hη))
  unfold density
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ A/log n)))
  rw [sum_mul]
  apply sum_le_sum
  intro p hpm
  have hl : lv n p ≤ 1/2 + margin n := by
    have ht : lv n p ≤ rightE hi - η := (mem_filter.mp hpm).2.2
    have hr : rightE hi ≤ 1/2 := by cases hi <;> norm_num [rightE]
    linarith [(abs_le.mp hη).1]
  simp only [mul_assoc, ← mul_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))]
  exact mul_le_mul_of_nonneg_left (h₁ j η hη p hl (hp' p hpm).1) (by positivity)

private theorem weightSum (s : Finset ℕ) (f : ℕ → ℂ) (K L : ℝ) (hk : 0 ≤ K)
    (hl : 0 ≤ L) (hw : (∑ i ∈ s, 1/(i:ℝ)) ≤ 10)
    (h : ∀ i ∈ s, ‖f i‖*L ≤ K*(1/(i:ℝ))) :
    ‖∑ i ∈ s, f i‖*L ≤ K*10 := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hl).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hw hk))
  rw [sum_mul, mul_sum]
  exact sum_le_sum h

theorem applyMain (mv : ∀ (n T : ℕ), big T n → (∀ X, Scale T X → AP T X) →
    ∀ a : ℝ, near n a (T^400) → ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
    ∀ p ∈ part n hi η, ∀ r ∈ mults n p η j,
      ‖signal n (p*r) a - (((1/(p:ℝ))*(1/(r:ℝ))*(1/(1-lv n p-lv n r)):ℝ):ℂ)*signal n 1 a‖ *
        (log n)^2 ≤ 20000*(n:ℝ)*(1/(p:ℝ))*(1/(r:ℝ)))
    (sg : ∀ (n T : ℕ), big T n → (∀ X, Scale T X → AP T X) →
    ∀ a : ℝ, ‖signal n 1 a‖*log n ≤ 1000*(n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ), big T n → (∀ X, Scale T X → AP T X) →
      ∀ a : ℝ, near n a (T^400) → ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
      ‖pattern n hi j η a - (main hi j:ℂ)*signal n 1 a‖*(log n)^2 ≤ C*n := by
  obtain ⟨C,hC,h⟩ := densBound
  refine ⟨2000000+C*1000, by positivity, ?_⟩
  filter_upwards [h,parts,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop 0)] with n hd hp hn
  change 0 < log n at hn
  intro T g ap a ha hi j η hη
  obtain ⟨hw,hp'⟩ := hp hi j η hη
  have first : ‖pattern n hi j η a - (density n hi j η:ℂ)*signal n 1 a‖*(log n)^2 ≤
      2000000*(n:ℝ) := by
    unfold pattern density
    simp only [Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    refine (weightSum _ _ (20000*(n:ℝ)*10) _ (by positivity) (sq_nonneg _) hw ?_).trans
      (le_of_eq (by ring))
    intro p hm
    refine (weightSum _ _ (20000*(n:ℝ)*(1/(p:ℝ))) _ (by positivity) (sq_nonneg _)
      (hp' p hm).2 (mv n T g ap a ha hi j η hη p hm)).trans (le_of_eq (by ring))
  have second : ‖(density n hi j η:ℂ)*signal n 1 a - (main hi j:ℂ)*signal n 1 a‖*
      (log n)^2 ≤ C*1000*n := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have he := (le_div_iff₀ hn).mp (hd hi j η hη)
    have hk := mul_le_mul he (sg n T g ap a) (by positivity) hC.le
    linarith only [hk]
  rw [add_mul]
  have hh := add_le_add first second
  rw [← add_mul] at hh
  refine le_trans ?_ hh
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sub_add_sub_cancel] using norm_add_le (pattern n hi j η a - (density n hi j η:ℂ)*signal n 1 a) ((density n hi j η:ℂ)*signal n 1 a - (main hi j:ℂ)*signal n 1 a)

end FArc
