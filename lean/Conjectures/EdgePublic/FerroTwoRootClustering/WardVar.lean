import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Root.Ward
open Finset Equiv Matrix NormedSpace Press Axis
open scoped Classical

lemma cosh_bound (x : ℝ) : x^2 ≤ 4 * (Real.exp x + Real.exp (-x) - 2) := by
  have f (y : ℝ) (hy : 0 ≤ y) : (1+y/2)^2 ≤ Real.exp y := by
    rw [show Real.exp y = Real.exp (y/2)^2 by rw [sq,← Real.exp_add]; congr 1; ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (y/2)]) _
  rcases le_total 0 x with h|h
  · nlinarith [f x h,Real.add_one_le_exp (-x)]
  · nlinarith [f (-x) (by linarith),Real.add_one_le_exp x]

theorem quadratic {U : Type} [Fintype U] (w f : U → ℝ)
    (hw : ∀ u, 0 ≤ w u) (h1 : ∑ u, w u = 1) {K t : ℝ} (hk : 0 ≤ K) (ht : 0 < t)
    (h : ∀ d : ℝ, 0 ≤ d → d ≤ t/2 →
      (∑ u, w u * Real.exp (d*f u)) ≤ Real.exp (K*d^2) ∧
      (∑ u, w u * Real.exp (-(d*f u))) ≤ Real.exp (K*d^2)) :
    (∑ u, w u * (f u)^2) ≤ 16*K := by
  let d := min (t/2) (1/(2*K+2))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd1 : d * (2*K+2) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2*K+2)).mp (min_le_right (t/2) _)
  have hs : K*d^2 ≤ 1/2 := by
    have h0 : d ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ K*d by positivity) (sub_nonneg.mpr h0)]
  have hb : Real.exp (K*d^2) ≤ 1+2*(K*d^2) := by
    have hi := Real.add_one_le_exp (-(K*d^2))
    rw [Real.exp_neg,← one_div, le_div_iff₀ (Real.exp_pos _)] at hi
    apply le_of_mul_le_mul_right _ (show 0 < 1-K*d^2 by linarith)
    nlinarith [mul_nonneg (show 0 ≤ K*d^2 by positivity) (show 0 ≤ 1-2*(K*d^2) by linarith)]
  have he := h d hd.le (min_le_left _ _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  calc
    _ ≤ 4 * ((∑ u, w u * Real.exp (d*f u)) + (∑ u, w u * Real.exp (-(d*f u))) -
          2 * ∑ u, w u) := by
      rw [Finset.mul_sum, Finset.mul_sum _ _ 2, ← sum_add_distrib, ← sum_sub_distrib, Finset.mul_sum _ _ 4]
      refine sum_le_sum fun u _ => ?_
      nlinarith only [mul_le_mul_of_nonneg_left (cosh_bound (d*f u)) (hw u)]
    _ ≤ _ := by rw [h1]; linarith only [he.1,he.2,hb]

variable {l : ℕ} {J : Type} [Fintype J] {β t : ℝ}

lemma pair_var (e : Pairs l J) (hb : 0 < β) (ht : 0 < t) (c : J → ℝ)
    (hc : ∀ j, |c j| ≤ 1) :
    (∑ u, diagLaw l β t u * (Disc.projection e (polar l β t) c u)^2) ≤
      16 * (16 * Fintype.card J / t) := by
  obtain ⟨m,_,hm⟩ := diag_moment e hb ht
  have h : (∑ u, diagLaw l β t u * (Disc.projection e m c u)^2) ≤
      16 * (16 * Fintype.card J / t) := by
    refine quadratic _ _ (Disc.mass_nonneg hb t) (Disc.mass_one l hb t) (by positivity) ht ?_
    intro d hd hd'
    have h' := hm (fun j => -c j) (by intro j; rw [abs_neg]; exact hc j) d hd hd'
    simp only [neg_mul, sum_neg_distrib, mul_neg] at h'
    rw [show 16 * (Fintype.card J:ℝ) / t * d^2 = 16 * d^2 * Fintype.card J / t by ring]
    exact ⟨hm c hc d hd hd',h'⟩
  let f := Disc.projection e (polar l β t) c
  let a := ∑ j, c j * (2 * (polar l β t - m))
  have he (u : Col l) : Disc.projection e m c u = f u + a := by
    unfold f a Disc.projection
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold edgeSum face; ring
  have hf : ∑ u, diagLaw l β t u * f u = 0 := Disc.sum_projection e hb t c
  have hu (u : Col l) :
      diagLaw l β t u * (Disc.projection e m c u)^2 =
        diagLaw l β t u * (f u)^2 + (2*a) * (diagLaw l β t u * f u) +
          a^2 * diagLaw l β t u := by rw [he]; ring
  simp only [hu,sum_add_distrib, ← Finset.mul_sum, hf, Disc.mass_one l hb, mul_zero,
    mul_one, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg a)) h

end FTOD.Root.Ward
