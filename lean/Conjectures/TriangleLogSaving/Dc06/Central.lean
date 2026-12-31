import Conjectures.TriangleLogSaving.Dc06.Bulk

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- From our earlier estimate using EstermannAlmostAllPolylog (registry seed contribution).
-- Uses our Bulk.lean adaptation of EstermannAlmostAllPolylog (registry seed contribution).
open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
noncomputable section
namespace LongE

def mid (N : ℕ) := (Icc 1 N).filter fun p => N ≤ 4*p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime

theorem central {Y N x : ℕ} (hY : 100000000 ≤ Y) (hL : 100 ≤ Real.log Y)
    (hx : x = 7*Y/8) (hn : Y ≤ N) (hu : 20*N ≤ 21*Y) (he : Even N)
    (hh : N ∉ thin x) (hz : 10^10*(Real.log Y)^2 ≤ Y) :
    (Y:ℝ) ≤ 1000000 * (mid N).card * (Real.log Y)^2 := by
  have ht : N ∈ target x := by
    simp only [target, mem_filter, mem_range]
    exact ⟨by omega, he, by omega, by omega⟩
  have hr : (length x:ℝ)/576 < rep x N :=
    lt_of_not_ge fun h => hh (mem_filter.mpr ⟨ht,h⟩)
  let S := (band x).filter (fun p => N-p ∈ band x ∧ p≤N)
  let T := S.filter (fun p => p.Prime ∧ (N-p).Prime)
  have sub : T ⊆ mid N ∪ (mid N).image (fun p => N-p) ∪ {N/2} := by
    intro p hp
    simp only [T, S, band, mem_filter, mem_range] at hp
    obtain ⟨⟨⟨_,hp1,_⟩,⟨_,hp2,_⟩,hpn⟩,hp3,hp4⟩ := hp
    simp only [mem_union, mem_singleton]
    rcases lt_trichotomy (2*p) N with h|h|h
    · left; left
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hpn⟩,by omega,h,hp3,hp4⟩
    · right; omega
    · left; right
      have eq : N-(N-p) = p := by omega
      exact mem_image.mpr ⟨N-p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        by omega,by omega,hp4,by rwa [eq]⟩,eq⟩
  have hc : (T.card:ℝ) ≤ 2*(mid N).card+1 := by
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_singleton] at h
    have h' := card_union_le (mid N) ((mid N).image (fun p => N-p))
    have h'' := card_image_le (f := fun p => N-p) (s := mid N)
    exact_mod_cast (show T.card ≤ 2*(mid N).card+1 by omega)
  have hb : rep x N ≤ (2*(mid N).card+1)*(Real.log Y)^2 := by
    have eq : rep x N = ∑ p ∈ T, Real.log p * Real.log (N-p : ℕ) := by
      unfold T
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases a : p.Prime <;> by_cases b : (N-p).Prime <;> simp [primeWeight,a,b]
    rw [eq]
    calc
      _ ≤ ∑ _p ∈ T, (Real.log Y)^2 := by
        apply sum_le_sum
        intro p hp
        simp only [T,S,band,mem_filter,mem_range] at hp
        have hp1 := hp.2.1.pos
        have hp2 := hp.2.2.pos
        rw [sq]
        exact mul_le_mul (Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ Y by omega)))
          (Real.log_le_log (by positivity) (by exact_mod_cast (show N-p ≤ Y by omega)))
          (Real.log_nonneg (by exact_mod_cast hp2)) (by linarith)
      _ = (T.card:ℝ)*(Real.log Y)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hl : (Y:ℝ) ≤ 40*(length x:ℝ) := by
    exact_mod_cast (show Y ≤ 40*length x by unfold length; omega)
  linarith only [hl,hr,hb,hz,sq_nonneg (Real.log Y)]

end LongE
