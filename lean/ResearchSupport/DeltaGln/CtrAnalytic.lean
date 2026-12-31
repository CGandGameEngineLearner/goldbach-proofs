import ResearchSupport.DeltaGln.CtrDisc
import ResearchSupport.DeltaGln.CtrEstimate

/-!
From uniform growth on zero-free discs to hard Dirichlet sums. Only the right edge
uses the Dirichlet series. The half-plane to the right of 1/2 need contain no
poles or zeros for this argument.
-/
set_option autoImplicit false
set_option linter.style.longLine false
namespace GoldbachGL
open Complex Metric Set

theorem norm_sum_of_disc {a : ℕ → ℂ} {D B : ℝ} {n y : ℕ} {F : ℂ → ℂ}
    (hn : 1 ≤ n) (hy : y ≤ n) (hD : 0 ≤ D) (ha : ∀ k, 1 ≤ k → ‖a k‖ ≤ D * Real.log k)
    (hB : 0 < B)
    (hF : ∀ t : ℝ, |t| ≤ ((n:ℝ)+1)^4 →
      DifferentiableOn ℂ F (ball ((2:ℂ) + t * I) (3 / 2)))
    (h0 : ∀ t : ℝ, |t| ≤ ((n:ℝ)+1)^4 →
      ∀ z ∈ ball ((2:ℂ) + t * I) (3 / 2), F z ≠ 0)
    (hb : ∀ t : ℝ, |t| ≤ ((n:ℝ)+1)^4 →
      ∀ z ∈ ball ((2:ℂ) + t * I) (3 / 2), ‖F z‖ ≤ Real.exp B * ‖F (2 + t * I)‖)
    (he : ∀ s : ℂ, s.re = 2 → LSeries a s = -logDeriv F s) :
    ‖∑ k ∈ Finset.Icc 1 y, a k‖ ≤
      perronC * (4800 * B + D) * (n:ℝ) ^ (11/20:ℝ) * (1 + Real.log n) := by
  refine norm_sum_of_rect (G := fun s => -logDeriv F s) hn hy
      (by norm_num) (by norm_num) hD ha ?_ ?_ ?_
  · intro s hs
    have ht : |s.im| ≤ ((n:ℝ)+1)^4 := abs_le.mpr hs.2
    have hm : s ∈ ball ((2:ℂ) + s.im * I) (3 / 2) := by
      have heq : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [mem_ball, dist_eq_norm, heq, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1.1, hs.1.2]
    have hd := hF s.im ht
    have hd' : DifferentiableOn ℂ (logDeriv F) (ball ((2:ℂ) + s.im * I) (3 / 2)) :=
      (hd.deriv isOpen_ball).div hd (h0 _ ht)
    exact (hd'.neg.differentiableAt (isOpen_ball.mem_nhds hm)).differentiableWithinAt
  · intro s hs
    have ht : |s.im| ≤ ((n:ℝ)+1)^4 := abs_le.mpr hs.2
    rw [norm_neg]
    exact logDeriv_disc hB hs.1.1 hs.1.2 (hF _ ht) (h0 _ ht) (hb _ ht)
  · intro t _
    exact (he _ (by simp)).symm

end GoldbachGL
