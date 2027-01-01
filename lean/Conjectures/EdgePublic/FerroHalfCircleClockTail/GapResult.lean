import Conjectures.EdgePublic.FerroHalfCircleClockTail.GapSeries

noncomputable section
namespace FTOD.HC
open Finset Gap

theorem slice_gap {l : ℕ} (x : X l) {s : ℝ} (hs : 0 < s) (_hs' : s ≤ 1)
    (F U : W l → ℝ) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
    (hu' : ∀ (a b : Equiv.Perm (X l)) (S : Finset (E l)) (i : E l),
      U (a * tau l i * b, insert i S) ≤ 6 * U (a*b,S))
    (h0 : ∀ w : W l, (x,0) ∉ w.2 → w.1 x = x → w.1 (other x) = other x →
      F w + s * F (tick (x,0) w) = 0)
    (h1 : ∀ w : W l, (x,0) ∉ w.2 → (w.1 x = x ∨ w.1 (other x) = other x) →
      |F w| ≤ s*U w) :
    |∑ w, ker l s w * F w| ≤ 1000000*s^2 * ∑ w, ker l s w * U w := by
  have hclear : Clear x (zeroW l) := ⟨notMem_empty _, rfl, rfl⟩
  have hcost (n : ℕ) :
      |Gap.coeff s n * runs univ F n (zeroW l) -
       Gap.coeff s n * shadow x F n (zeroW l)| ≤
      Gap.coeff s n * cost s U n (zeroW l) := by
    have hpos : 0 ≤ Gap.coeff s n := by unfold Gap.coeff; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (gap_runs x hs.le hu hf hu'
      (fun w hw => h1 w hw.1 hw.2) n _ hclear) hpos
  have hF := sum_univ F s
  have hG := sum_shadow x F s (fun w hw => h0 w hw.1 hw.2.1 hw.2.2)
  have hU := sum_cost U s
  unfold Gap.Sum at hF hG hU
  have h := hF.sub hG
  rw [sub_zero] at h
  have hnn : 0 ≤ ∑ w, ker l s w * U w :=
    sum_nonneg fun w _ => mul_nonneg (ker_nonneg hs.le w) (hu w)
  have hc : 2664 ≤ (1000000:ℝ) := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg s)) hnn)
  exact abs_le.mpr ⟨hasSum_le (fun n => (abs_le.mp (hcost n)).1) hU.neg h,
    hasSum_le (fun n => (abs_le.mp (hcost n)).2) h hU⟩

end FTOD.HC
