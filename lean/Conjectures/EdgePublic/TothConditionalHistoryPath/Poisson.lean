import Conjectures.EdgePublic.TothConditionalHistoryPath.Base
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section

private lemma square_average (w : ℕ → ℝ) (uw : Summable w) (hw : ∀ n, 0 ≤ w n)
    {c : ℝ} (hc : 0 < c) (h1 : c * (∑' n, w n) = 1) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 2) :
    (c * ∑' n, w n * f n)^2 ≤ c * ∑' n, w n * (f n)^2 := by
  have hF : Summable (fun n => w n * f n) := by
    refine Summable.of_norm_bounded (uw.mul_right 2) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_left (hf n) (hw n)
  have hG : Summable (fun n => w n * (f n)^2) := by
    refine Summable.of_norm_bounded (uw.mul_right 4) fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw n) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (f n), hf n, abs_nonneg (f n)]) (hw n)
  let m := c * ∑' n, w n * f n
  have hX : ∀ n, 2*m*(w n*f n) - m^2*w n ≤ w n * (f n)^2 := by
    intro n
    nlinarith only [mul_nonneg (hw n) (sq_nonneg (m - f n))]
  have h := ((hF.mul_left (2*m)).sub (uw.mul_left (m^2))).tsum_le_tsum hX hG
  rw [Summable.tsum_sub (hF.mul_left _) (uw.mul_left _), tsum_mul_left, tsum_mul_left] at h
  change m^2 ≤ _
  calc m^2 = 2*m*m - m^2*(c*∑' n, w n) := by rw [h1]; ring
    _ = c * (2*m*(∑' n, w n*f n) - m^2*(∑' n, w n)) := by dsimp [m]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

/-- The same starting permutation is used for every future path length.
Jensen's inequality is applied before averaging over this initial state. -/
lemma poisson_path {d l : ℕ} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (D : ℕ → Equiv.Perm (X d l) → ℝ) (hD : ∀ n σ, |D n σ| ≤ 2)
    (A : ℝ) (hA : ∀ n, avg d l a (fun σ => (D n σ)^2) ≤ A * (1 + (n:ℝ))) :
    avg d l a (fun σ =>
      (Real.exp (-T) * ∑' n : ℕ, T^n / (n.factorial : ℝ) * D n σ)^2) ≤ A * (1+T) := by
  let w := fun n : ℕ => T^n / (n.factorial : ℝ)
  have hw : ∀ n, 0 ≤ w n := fun n => by dsimp [w]; positivity
  have hs : Summable w := Real.summable_pow_div_factorial T
  have h1 : Real.exp (-T) * ∑' n, w n = 1 := by
    have hw' : ∑' n, w n = Real.exp T := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hw', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hm : Real.exp (-T) * ∑' n : ℕ, w n * (1 + (n:ℝ)) = 1 + T :=
    poisson_one_add_h T
  have hsm : Summable (fun n : ℕ => w n * (1 + (n:ℝ))) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h, mul_zero] at hm
    linarith
  let F := fun (n : ℕ) (σ : Equiv.Perm (X d l)) => w n * (D n σ)^2
  have hF : ∀ n σ, |F n σ| ≤ w n * 4 := by
    intro n σ
    dsimp only [F]
    rw [abs_of_nonneg (mul_nonneg (hw n) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (hw n)
    nlinarith only [sq_abs (D n σ), hD n σ, abs_nonneg (D n σ)]
  have hsF : Summable (fun n => avg d l a (F n)) := by
    refine Summable.of_norm_bounded (hs.mul_right 4) fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (avg_nonneg d l ha
      (show ∀ σ, 0 ≤ F n σ from fun σ => mul_nonneg (hw n) (sq_nonneg _)))]
    exact avg_le_const d l a _ ha _ fun σ => (le_abs_self _).trans (hF n σ)
  refine (avg_mono d l a ha _ (fun σ => Real.exp (-T) * ∑' n, F n σ)
    (fun σ => square_average w hs hw (Real.exp_pos _) h1 (fun n => D n σ) (fun n => hD n σ))).trans ?_
  rw [avg_mul_const, avg_tsum_of_bounded d l (hs.mul_right 4) F hF]
  calc Real.exp (-T) * (∑' n, avg d l a (F n))
      ≤ Real.exp (-T) * ∑' n : ℕ, A * (w n * (1 + (n:ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hsF.tsum_le_tsum ?_ (hsm.mul_left A)) (Real.exp_pos _).le
        intro n
        dsimp only [F]
        rw [avg_mul_const]
        exact (mul_le_mul_of_nonneg_left (hA n) (hw n)).trans_eq (by ring)
    _ = A * (1+T) := by rw [tsum_mul_left, mul_left_comm, hm]

end
end Path765
