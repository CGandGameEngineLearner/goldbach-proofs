module

public import EHP.CurvedRelativeSeries
public import EHP.CurvedPairMatrix
public import EHP.FirstPairContribution
public import EHP.DiagonalPairContribution

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace EHP

def curvedTailPairChange (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ) (jk : ℕ × ℕ) : ℝ :=
  (((∫ r in (curvedRayStart τ R)..(1/τ), relativeCurvedPairTerm n a x τ 0 1 jk r) -
      (∫ r in Ioi R, straightPairTerm n a x 0 jk r)) +
    ((∫ r in (curvedRayStart τ R)..(1/τ), relativeCurvedPairTerm n a x τ Real.pi (-1) jk r) -
      (∫ r in Ioi R, straightPairTerm n a x Real.pi jk r))).re

def curvedTailRelativeChange (p : ℂ[X]) (τ R : ℝ) : ℝ :=
  ((∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ 0 1 r) -
      (∫ r in Ioi R, straightInverseRelativeDensity p 0 r)) +
    ((∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ Real.pi (-1) r) -
      (∫ r in Ioi R, straightInverseRelativeDensity p Real.pi r))

/-- The coefficient-pair changes sum to the actual power-subtracted
inverse-speed difference on both complete target arms. -/
theorem exterior_curved_tail_change_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 1 < R) (hs : 1 < curvedRayStart τ R) :
    HasSum (curvedTailPairChange p.natDegree
      (fun j => iteratedDeriv j H 0/(j.factorial : ℂ)) (p.natDegree : ℝ)⁻¹ τ R)
      (curvedTailRelativeChange p τ R) := by
  have hst := (curvedRayStart_mem τ R hτ (zero_lt_one.trans hR)).2
  have hcp := (exterior_curved_relative_integral_hasSum p hp (by omega) hcv g H hg0 hga hg
    hHa hH0 hH τ 0 1 (curvedRayStart τ R) hτ hs hst).2
  have hcn := (exterior_curved_relative_integral_hasSum p hp (by omega) hcv g H hg0 hga hg
    hHa hH0 hH τ Real.pi (-1) (curvedRayStart τ R) hτ hs hst).2
  have hsp := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH 0 R hR).2
  have hsn := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH Real.pi R hR).2
  have hh := Complex.hasSum_re ((hcp.sub hsp).add (hcn.sub hsn))
  unfold curvedTailPairChange curvedTailRelativeChange
  simpa only [
    intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re] using hh

theorem curvedTailPairChange_zero (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ) :
    curvedTailPairChange n a x τ R (0,0) = 0 := by
  simp [curvedTailPairChange, relativeCurvedPairTerm, straightPairTerm]

theorem curvedTailPairChange_noncongruent (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (jk : ℕ × ℕ) (hc : (jk.1 : ZMod n) ≠ (jk.2 : ZMod n)) :
    curvedTailPairChange n a x τ R jk = 0 := by
  have hjk : jk ≠ (0,0) := by intro he; simp [he] at hc
  simp [curvedTailPairChange, relativeCurvedPairTerm, straightPairTerm,
    curvedPairTerm, hjk, hc]

theorem curvedTailPairChange_zero_coefficient (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (jk : ℕ × ℕ) (ha : a jk.1 = 0 ∨ a jk.2 = 0) :
    curvedTailPairChange n a x τ R jk = 0 := by
  rcases ha with ha | ha <;>
    simp [curvedTailPairChange, relativeCurvedPairTerm, straightPairTerm,
      curvedPairTerm, inversePairTerm, ha]

theorem curvedTailPairChange_high_bound (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (jk : ℕ × ℕ) (hc : (jk.1 : ZMod n) = (jk.2 : ZMod n))
    (hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    curvedTailPairChange n a x τ R jk ≤
      2*τ*(curvedRayStart τ R)^(1+x)*
        (highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) := by
  have hjk : jk ≠ (0,0) := by
    intro he
    simp only [he, Nat.cast_zero, zero_add, zero_sub, neg_mul, one_mul] at hv
    linarith
  have hpos := curved_pair_change_bound n a x τ 0 1 R hτ hR hsmall (by norm_num) jk hc hv
  have hneg := curved_pair_change_bound n a x τ Real.pi (-1) R hτ hR hsmall (by norm_num) jk hc hv
  unfold curvedTailPairChange
  simp only [relativeCurvedPairTerm, straightPairTerm, hjk, hc, ite_false, ite_true]
  apply le_trans (Complex.re_le_norm _)
  apply le_trans (norm_add_le _ _)
  have hb := add_le_add hpos hneg
  apply hb.trans_eq
  simp only [highPairKernel, hc, hv, and_self, ite_true]
  ring

end EHP
