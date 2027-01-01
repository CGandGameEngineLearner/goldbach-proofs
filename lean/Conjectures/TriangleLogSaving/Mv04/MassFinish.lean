import Conjectures.TriangleLogSaving.Mv04.MassIdentity
import Conjectures.TriangleLogSaving.Mv04.Inner
import Conjectures.TriangleLogSaving.Mv04.Outer

open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

lemma cost_eq {n : ℕ} (h : Large n) :
    longSum n (low n) - longSum n (U n) =
      (∑ q ∈ Qset n, wfn n q * (divSum n q (middle n) + divSum n q (extra n) / Real.log q)) -
      ∑ q ∈ Qset n, wfn n q * tail n q / Real.log q := by
  have hs : (Qset n).filter (· ≤ n) = Qset n := filter_eq_self.mpr fun _ hq =>
    (mem_range.mp (mem_filter.mp hq).1).le
  rw [longSum,longSum,hs,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hl := (log_pos_q h hq).1
  rw [← sub_div,← mul_sub,mass_change h hq]
  field_simp

theorem lower_cutoff (hs : SieveBound) :
    ∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Even n →
      ∃ c : ℕ, n ≤ c^12 ∧ c^10 ≤ n ∧ longSum n c - longSum n (U n) ≤
        mainSize n / 16 + (7/8)*(-shortSum n c - mainSize n / 6) := by
  have hev := (large_eventually.and cut_small).and ((bounded inner).and (outer hs))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  refine ⟨max 1025 N,le_max_left _ _,?_⟩
  intro n hn he
  obtain ⟨⟨h,hc⟩,ha,hb⟩ := hN n ((le_max_right _ _).trans hn)
  refine ⟨low n,h.c12,h.c10,?_⟩
  rw [cost_eq h]
  have htr := tail_sum_le h (hb he)
  have hhalf : (n:ℝ)/(32 * Real.log n ^ 2) = ((n:ℝ) / Real.log n ^ 2)/32 := by ring
  rw [hhalf] at ha htr
  linarith only [(abs_le.mp ha).2,(abs_le.mp htr).1,mainSize_lower n,hc he]

end MVFour
