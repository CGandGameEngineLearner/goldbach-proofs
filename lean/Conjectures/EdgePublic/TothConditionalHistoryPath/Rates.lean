import Conjectures.EdgePublic.TothConditionalHistoryPath.Base
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section

def pathCost (P B : ℝ) := 32 * (P+B) + 12*P + 2*((200*P+200)*P) + 800*((20*P+21)*P + B)

lemma pathCost_pos {P B : ℝ} (hP : 0 < P) (hB : 0 < B) : 0 < pathCost P B := by
  unfold pathCost; positivity

lemma rate_bound {s P B v n M u η lam q : ℝ}
    (hs : 0 < s) (hP : 0 < P) (hB : 0 < B) (hv : 0 < v) (hn : 0 ≤ n)
    (hu : 1/4 ≤ u) (hh : 1/s ≤ P*v)
    (he : |η-u| + |lam-q| ≤ B*v) (h4 : M ≤ 4)
    (h : 1/8 ≤ η → n ≤ s/8 →
      M ≤ 12/s + (2*((200*P+200)*(1+n)/s) +
        4*(200*(1+n)*((20*P+20)/s + (|η-u| + |lam-q| + 1/s))))) :
    M ≤ pathCost P B * v * (1+n) := by
  have hi : s⁻¹ ≤ P*v := by simpa only [one_div] using hh
  have hpc : 32 * P ≤ pathCost P B := by
    unfold pathCost
    nlinarith only [hP,hB,mul_pos (show 0 < 200*P+200 by positivity) hP,
      mul_pos (show 0 < 20*P+21 by positivity) hP]
  have hbc : 32 * B ≤ pathCost P B := by
    unfold pathCost
    nlinarith only [hP,hB,mul_pos (show 0 < 200*P+200 by positivity) hP,
      mul_pos (show 0 < 20*P+21 by positivity) hP]
  have ht : 1 ≤ 1+n := by linarith
  have ht0 : 0 < 1+n := by linarith
  by_cases hη : 1/8 ≤ η
  · by_cases hns : n ≤ s/8
    · have hcouple : (20*P+20)/s + (|η-u| + |lam-q| + 1/s) ≤ ((20*P+21)*P+B)*v := by
        simp only [div_eq_mul_inv]
        linarith only [he,hi,mul_le_mul_of_nonneg_left hi hP.le]
      have hdom : 12/s ≤ 12*P*v*(1+n) := by
        rw [div_eq_mul_inv]
        exact (show 12*s⁻¹ ≤ 12*P*v by linarith).trans (le_mul_of_one_le_right (by positivity) ht)
      have hmul : (200*P+200)*(1+n)/s ≤ (200*P+200)*(1+n)*(P*v) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hi (by positivity)
      have hlarge : 32 * (P+B) * v * (1+n) ≥ 0 := by positivity
      unfold pathCost
      linarith only [h hη hns,hdom,hmul,hlarge,
        mul_le_mul_of_nonneg_left hcouple (show 0 ≤ 200*(1+n) by positivity)]
    · have hns' : 1/8 ≤ (1+n)/s := (le_div_iff₀ hs).mpr (by linarith)
      rw [div_eq_mul_inv (1+n) s] at hns'
      have hh' : 1/8 ≤ (1+n)*(P*v) := hns'.trans (mul_le_mul_of_nonneg_left hi ht0.le)
      linarith only [h4,hh',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpc hv.le) ht0.le]
  · have h0 : 1/8 ≤ B*v := by
      linarith only [he, hu, hη, neg_le_abs (η-u), abs_nonneg (lam-q)]
    have h1 : 32*B*v ≤ pathCost P B *v*(1+n) :=
      (mul_le_mul_of_nonneg_right hbc hv.le).trans
        (le_mul_of_one_le_right (mul_nonneg (pathCost_pos hP hB).le hv.le) ht)
    linarith

lemma path_finite (d N : ℕ) {P B : ℝ} (hP : 0 < P) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ pathCost P B ≤ C ∧
      ∀ l < N, 4 ≤ C * Z_fn (V d l : ℝ) ^ (-chi_exp d) := by
  let F := fun l => Z_fn (V d l : ℝ) ^ (-chi_exp d)
  have hF (l) : 0 < F l := Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  let c := ∑ l ∈ Finset.range N, 4 / F l
  refine ⟨max (pathCost P B) c,(pathCost_pos hP hB).trans_le (le_max_left _ _),
    le_max_left .., fun l hl => (div_le_iff₀ (hF l)).mp ?_⟩
  exact (Finset.single_le_sum (f := fun j => 4 / F j)
     (fun j _ => div_nonneg (by norm_num) (hF j).le) (Finset.mem_range.mpr hl)).trans (le_max_right ..)

end
end Path765
