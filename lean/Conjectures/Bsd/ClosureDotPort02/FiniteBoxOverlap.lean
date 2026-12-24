import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Finite half-open interval overlap; no arithmetic coefficients are used.
noncomputable section
open MeasureTheory Set
namespace DotTwoBankOverlap

private theorem overlap_set (a b c d s : ℝ) :
    Ioc a b ∩ {t : ℝ | t + s ∈ Ioc c d} =
      Ioc (max a (c - s)) (min b (d - s)) := by
  ext t
  simp only [mem_inter_iff, mem_setOf_eq, mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    exact ⟨⟨ha,by linarith⟩,⟨hb,by linarith⟩⟩
  · rintro ⟨⟨ha,hc⟩,⟨hb,hd⟩⟩
    exact ⟨⟨ha,hb⟩,⟨by linarith,by linarith⟩⟩

private theorem overlap_length (a b l u : ℝ) (hab : a ≤ b) (hlu : l ≤ u) :
    max (min b u - max a l) 0 =
      max (b-l) 0 - max (a-l) 0 - max (b-u) 0 + max (a-u) 0 := by
  rcases le_total b l with hbl | hlb
  · have hal := hab.trans hbl
    have hbu := hbl.trans hlu
    have hau := hab.trans hbu
    simp only [min_eq_left hbu, max_eq_right hal,
      max_eq_right (sub_nonpos.mpr hbl), max_eq_right (sub_nonpos.mpr hal),
      max_eq_right (sub_nonpos.mpr hbu), max_eq_right (sub_nonpos.mpr hau)] <;> ring
  · rcases le_total u a with hua | hau
    · have hla := hlu.trans hua
      have hub := hua.trans hab
      have hlb' := hla.trans hab
      simp only [min_eq_right hub, max_eq_left hla,
        max_eq_right (sub_nonpos.mpr hua), max_eq_left (sub_nonneg.mpr hlb'),
        max_eq_left (sub_nonneg.mpr hla), max_eq_left (sub_nonneg.mpr hub),
        max_eq_left (sub_nonneg.mpr hua)] <;> ring
    · rcases le_total a l with hal | hla
      · rcases le_total b u with hbu | hub
        · simp only [min_eq_left hbu, max_eq_right hal,
            max_eq_left (sub_nonneg.mpr hlb), max_eq_right (sub_nonpos.mpr hal),
            max_eq_right (sub_nonpos.mpr hbu), max_eq_right (sub_nonpos.mpr hau)] <;> ring
        · simp only [min_eq_right hub, max_eq_right hal,
            max_eq_left (sub_nonneg.mpr hlu), max_eq_left (sub_nonneg.mpr hlb),
            max_eq_right (sub_nonpos.mpr hal), max_eq_left (sub_nonneg.mpr hub),
            max_eq_right (sub_nonpos.mpr hau)] <;> ring
      · rcases le_total b u with hbu | hub
        · simp only [min_eq_left hbu, max_eq_left hla,
            max_eq_left (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hlb),
            max_eq_left (sub_nonneg.mpr hla), max_eq_right (sub_nonpos.mpr hbu),
            max_eq_right (sub_nonpos.mpr hau)] <;> ring
        · simp only [min_eq_right hub, max_eq_left hla,
            max_eq_left (sub_nonneg.mpr hau), max_eq_left (sub_nonneg.mpr hlb),
            max_eq_left (sub_nonneg.mpr hla), max_eq_left (sub_nonneg.mpr hub),
            max_eq_right (sub_nonpos.mpr hau)] <;> ring

theorem volume_ioc_shift_hinge (a b c d s : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (volume : Measure ℝ).real (Ioc a b ∩ {t : ℝ | t + s ∈ Ioc c d}) =
      -(max (s+a-c) 0 - max (s+a-d) 0 -
        max (s+b-c) 0 + max (s+b-d) 0) := by
  rw [overlap_set a b c d s, Real.volume_real_Ioc]
  rw [overlap_length a b (c-s) (d-s) hab (sub_le_sub_right hcd s)]
  rw [show b-(c-s)=s+b-c by ring,
    show a-(c-s)=s+a-c by ring,
    show b-(d-s)=s+b-d by ring,
    show a-(d-s)=s+a-d by ring]
  ring

theorem integral_ioc_shift_hinge (a b c d s : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ t : ℝ, (Ioc a b).indicator (1 : ℝ → ℝ) t *
      (Ioc c d).indicator (1 : ℝ → ℝ) (t+s)) =
      -(max (s+a-c) 0 - max (s+a-d) 0 -
        max (s+b-c) 0 + max (s+b-d) 0) := by
  classical
  let U : Set ℝ := Ioc a b ∩ {t : ℝ | t+s ∈ Ioc c d}
  have hU : MeasurableSet U := by
    change MeasurableSet (Ioc a b ∩ {t : ℝ | t+s ∈ Ioc c d})
    rw [overlap_set a b c d s]
    exact measurableSet_Ioc
  have hprod :
      (fun t : ℝ => (Ioc a b).indicator (1 : ℝ → ℝ) t *
        (Ioc c d).indicator (1 : ℝ → ℝ) (t+s)) = U.indicator (1 : ℝ → ℝ) := by
    funext t
    by_cases ha : t ∈ Ioc a b
    · by_cases hc : t+s ∈ Ioc c d
      · have hu : t ∈ U := ⟨ha,hc⟩
        rw [Set.indicator_of_mem ha (1 : ℝ → ℝ), Set.indicator_of_mem hc (1 : ℝ → ℝ),
          Set.indicator_of_mem hu (1 : ℝ → ℝ)] <;> simp
      · have hu : t ∉ U := fun h => hc h.2
        rw [Set.indicator_of_mem ha (1 : ℝ → ℝ), Set.indicator_of_notMem hc (1 : ℝ → ℝ),
          Set.indicator_of_notMem hu (1 : ℝ → ℝ)] <;> simp
    · by_cases hc : t+s ∈ Ioc c d
      · have hu : t ∉ U := fun h => ha h.1
        rw [Set.indicator_of_notMem ha (1 : ℝ → ℝ), Set.indicator_of_mem hc (1 : ℝ → ℝ),
          Set.indicator_of_notMem hu (1 : ℝ → ℝ)] <;> simp
      · have hu : t ∉ U := fun h => ha h.1
        rw [Set.indicator_of_notMem ha (1 : ℝ → ℝ), Set.indicator_of_notMem hc (1 : ℝ → ℝ),
          Set.indicator_of_notMem hu (1 : ℝ → ℝ)] <;> simp
  rw [hprod, integral_indicator_one hU]
  exact volume_ioc_shift_hinge a b c d s hab hcd

private theorem positive_part (x : ℝ) : max x 0 = (x + |x|) / 2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, abs_of_nonpos hx]
    ring
  · rw [max_eq_left hx, abs_of_nonneg hx]
    ring

theorem integral_ioc_shift_abs (a b c d s : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ t : ℝ, (Ioc a b).indicator (1 : ℝ → ℝ) t *
      (Ioc c d).indicator (1 : ℝ → ℝ) (t+s)) =
      -( |s+a-c| - |s+a-d| - |s+b-c| + |s+b-d| ) / 2 := by
  rw [integral_ioc_shift_hinge a b c d s hab hcd]
  simp only [positive_part]
  ring

theorem abs_pair_shift_ramp (s d : ℝ) (hs : 0 ≤ s) :
    |s+d| + |s-d| = 2 * (s + max (|d|-s) 0) := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, abs_of_nonneg (add_nonneg hs hd)]
    rcases le_total d s with hds | hsd
    · rw [abs_of_nonneg (sub_nonneg.mpr hds), max_eq_right (sub_nonpos.mpr hds)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hsd), max_eq_left (sub_nonneg.mpr hsd)]
      ring
  · rw [abs_of_nonpos hd, abs_of_nonneg (sub_nonneg.mpr (hd.trans hs))]
    rcases le_total (-d) s with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ s+d), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos (by linarith : s+d ≤ 0), max_eq_left (sub_nonneg.mpr h)]
      ring

end DotTwoBankOverlap
