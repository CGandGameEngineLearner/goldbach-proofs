import Conjectures.Goldbach.SurplusAffineProductBv.Grid
import Conjectures.Goldbach.SurplusAffineMarks

noncomputable section
open Finset Filter Real
open scoped Classical
namespace SAPB

def piCount (x : ℝ) : ℝ := (Nat.primesLE ⌊x⌋₊).card

lemma pi_estimate {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧
      (1-t)*x ≤ piCount x * Real.log x ∧ piCount x * Real.log x ≤ (1+t)*x := by
  have hp := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact ne_of_gt (div_pos (by linarith) (Real.log_pos hx)))] at hp
  filter_upwards [eventually_gt_atTop 1, hp.eventually_const_lt (show 1-t < 1 by linarith),
    hp.eventually_lt_const (show 1 < 1+t by linarith)] with x hx hl hu
  simp only [Pi.div_apply, div_div_eq_mul_div] at hl hu
  have hx0 : 0 < x := by linarith
  rw [piCount, Nat.primesLE_card_eq_primeCounting]
  exact ⟨hx, ((lt_div_iff₀ hx0).mp hl).le, ((div_lt_iff₀ hx0).mp hu).le⟩

lemma q_card {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hxy : x ≤ y) :
    piCount x ≤ ((Q N x).card:ℝ) + (Real.sqrt N + 2) ∧
    ((Q N x).card:ℝ) ≤ piCount y := by
  have hd : (D N).card ≤ 2 := Conjectures.Goldbach.SurplusAffineMarks N N hN le_rfl
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆
      (Q N x ∪ Icc 1 ⌊Real.sqrt N⌋₊) ∪ D N := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    by_cases h : p ∈ D N
    · exact mem_union.mpr (Or.inr h)
    apply mem_union.mpr
    left
    apply mem_union.mpr
    rcases le_or_gt p ⌊Real.sqrt N⌋₊ with h'|h'
    · exact Or.inr (mem_Icc.mpr ⟨hp.pos,h'⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h',hle⟩,hp⟩,h⟩)
  have hcard : (Nat.primesLE ⌊x⌋₊).card ≤ (Q N x).card + ⌊Real.sqrt N⌋₊ + 2 := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add ((card_union_le _ _).trans (by simp)) hd
  constructor
  · have h' : piCount x ≤ ((Q N x).card:ℝ) + ⌊Real.sqrt N⌋₊ + 2 := by
      unfold piCount
      exact_mod_cast hcard
    linarith [Nat.floor_le (Real.sqrt_nonneg (N:ℝ))]
  · unfold piCount
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp (Finset.mem_sdiff.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp h).2.trans (Nat.floor_mono hxy), hp⟩

lemma q_estimate {N : ℕ} (hN : 1 ≤ N) {x y t : ℝ} (_ht : 0 < t) (ht' : t ≤ 1)
    (hx : 1 < x) (hxy : x ≤ y) (hyx : (1-t)*y ≤ x)
    (hlo : (1-t)*x ≤ piCount x * Real.log x)
    (hhi : piCount y * Real.log y ≤ (1+t)*y)
    (hsmall : (Real.sqrt N + 2) * Real.log y ≤ t * y) :
    (1-3*t)*y ≤ ((Q N x).card:ℝ) * Real.log y ∧
    ((Q N x).card:ℝ) * Real.log y ≤ (1+t)*y := by
  have hy := hx.trans_le hxy
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hL := (Real.log_pos hy).le
  obtain ⟨hl,hu⟩ := q_card hN hxy
  refine ⟨?_, (mul_le_mul_of_nonneg_right hu hL).trans hhi⟩
  have h₁ := mul_le_mul_of_nonneg_left hyx (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul (show piCount x ≤ _ from hl) (Real.log_le_log hx0 hxy)
    (Real.log_pos hx).le (by positivity)
  linarith [mul_nonneg (sq_nonneg t) hy0.le]

end SAPB
