module

public import EHP.CurvedTailPairChange

@[expose] public section

noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace EHP

theorem inversePairTerm_integrable (a : ℕ → ℂ) (x θ R : ℝ) (jk : ℕ × ℕ)
    (hR : 0 < R) (hv : 0 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    IntegrableOn (fun r => inversePairTerm a x r θ jk) (Ioi R) := by
  let C : ℂ := a jk.1*conj (a jk.2)*
    Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
  have he : (fun r => inversePairTerm a x r θ jk) =
      fun r => C*((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ) := by
    funext r
    exact inversePairTerm_factor a x θ r jk
  rw [he]
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith) hR).ofReal).const_mul C

theorem curvedTailPairChange_low_diagonal (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hR : 0 < R) (j : ℕ)
    (hv1 : ((2 : ℝ)*j-1)*x ≤ 1) : curvedTailPairChange n a x τ R (j,j) ≤ 0 := by
  by_cases hj : j = 0
  · subst j
    rw [curvedTailPairChange_zero]
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hv : 0 < ((2 : ℝ)*j-1)*x := mul_pos (by linarith) hx
  have hp := diagonal_pair_change_nonpos n a x τ 0 1 R j hτ hR hv hv1
  have hm := diagonal_pair_change_nonpos n a x τ Real.pi (-1) R j hτ hR hv hv1
  unfold curvedTailPairChange
  simp only [relativeCurvedPairTerm, straightPairTerm,
    show (j,j) ≠ (0,0) by simp [hj], ite_false, ite_true, Complex.add_re]
  exact add_nonpos hp hm

theorem integral_four_re {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f₁ f₂ f₃ f₄ : α → ℂ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ r, (f₁ r+f₂ r+(f₃ r+f₄ r)).re ∂μ) =
      ((∫ r, f₁ r ∂μ)+(∫ r, f₂ r ∂μ)+((∫ r, f₃ r ∂μ)+(∫ r, f₄ r ∂μ))).re := by
  have hh : (∫ r, (f₁ r+f₂ r+(f₃ r+f₄ r)).re ∂μ) =
      (∫ r, f₁ r+f₂ r+(f₃ r+f₄ r) ∂μ).re :=
    Complex.reCLM.integral_comp_comm ((h₁.add h₂).add (h₃.add h₄))
  have hsplit := integral_add (h₁.add h₂) (h₃.add h₄)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add h₁ h₂, integral_add h₃ h₄] at hh
  exact hh

/-- After both straight-ray contributions cancel, the two first
off-diagonal pairs have exactly the signed curved contribution. -/
theorem curvedTailPairChange_first_pair_sum (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hn : 2 ≤ n) (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hx1 : x < 1) (hτ : 0 < τ) (hR : 0 < R) :
    curvedTailPairChange n a x τ R (n,0)+curvedTailPairChange n a x τ R (0,n) =
      ∫ r in Ioo (curvedRayStart τ R) (1/τ), firstCurvedPairContribution n a x τ r := by
  let s := curvedRayStart τ R
  have hs := curvedRayStart_mem τ R hτ hR
  have hc (θ ε : ℝ) (jk : ℕ × ℕ) :=
    curvedPairTerm_integrable n a x τ θ ε s hx hτ hs.1 hs.2 jk
  have hv : 0 < ((n : ℝ)-1)*x := by nlinarith only [hnx, hx1]
  have hi (θ : ℝ) (jk : ℕ × ℕ) (hh : jk = (n,0) ∨ jk = (0,n)) :
      IntegrableOn (fun r => inversePairTerm a x r θ jk) (Ioi R) := by
    apply inversePairTerm_integrable a x θ R jk hR
    rcases hh with rfl | rfl <;> simpa using hv
  have hcurved := integral_four_re (volume.restrict (Ioo s (1/τ)))
    (curvedPairTerm n a x τ 0 1 (n,0)) (curvedPairTerm n a x τ 0 1 (0,n))
    (curvedPairTerm n a x τ Real.pi (-1) (n,0)) (curvedPairTerm n a x τ Real.pi (-1) (0,n))
    (hc 0 1 (n,0)) (hc 0 1 (0,n)) (hc Real.pi (-1) (n,0)) (hc Real.pi (-1) (0,n))
  have hstraight := integral_four_re (volume.restrict (Ioi R))
    (fun r => inversePairTerm a x r 0 (n,0)) (fun r => inversePairTerm a x r 0 (0,n))
    (fun r => inversePairTerm a x r Real.pi (n,0)) (fun r => inversePairTerm a x r Real.pi (0,n))
    (hi 0 (n,0) (Or.inl rfl)) (hi 0 (0,n) (Or.inr rfl))
    (hi Real.pi (n,0) (Or.inl rfl)) (hi Real.pi (0,n) (Or.inr rfl))
  simp_rw [first_inverse_pairs_straight_cancel n a x _ ha0 hnx] at hstraight
  rw [integral_zero] at hstraight
  unfold curvedTailPairChange
  have hn0 : n ≠ 0 := by omega
  simp only [relativeCurvedPairTerm, straightPairTerm, Prod.mk.injEq, hn0,
    false_and, and_false, ite_false, ZMod.natCast_self, Nat.cast_zero, ite_true,
    intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo,
    Complex.add_re, Complex.sub_re]
  change (∫ r in Ioo s (1/τ), curvedPairTerm n a x τ 0 1 (n,0) r).re -
      (∫ r in Ioi R, inversePairTerm a x r 0 (n,0)).re +
      ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ Real.pi (-1) (n,0) r).re -
        (∫ r in Ioi R, inversePairTerm a x r Real.pi (n,0)).re) +
    ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ 0 1 (0,n) r).re -
      (∫ r in Ioi R, inversePairTerm a x r 0 (0,n)).re +
      ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ Real.pi (-1) (0,n) r).re -
        (∫ r in Ioi R, inversePairTerm a x r Real.pi (0,n)).re)) = _
  change (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) = _ at hcurved
  simp only [Complex.add_re] at hcurved hstraight
  linarith only [hcurved, hstraight]

theorem curvedTailPairChange_first_pair_bound (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hn : 2 ≤ n) (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hx1 : x < 1) (hτ : 0 < τ) (hR : 0 < R) :
    curvedTailPairChange n a x τ R (n,0)+curvedTailPairChange n a x τ R (0,n) ≤
      2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) := by
  rw [curvedTailPairChange_first_pair_sum n a x τ R hn ha0 hnx hx hx1 hτ hR]
  have hs := curvedRayStart_mem τ R hτ hR
  exact (first_curved_pair_integral_bound n a x τ (curvedRayStart τ R)
    ha0 hnx hx hτ hs.1 hs.2).2

end EHP
