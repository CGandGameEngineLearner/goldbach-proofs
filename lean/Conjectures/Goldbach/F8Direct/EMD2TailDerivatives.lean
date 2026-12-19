import Conjectures.Goldbach.F8Direct.EMIntegerApprox

namespace F8Direct.EM10
open Finset
noncomputable section

def correctionPolynomialD1 (s : ℂ) (a : ℝ) : ℂ :=
  -((400 : ℂ)+a)/(s-1)^2 +
    ∑ k ∈ Finset.Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        ((ascPochhammer ℂ (2*k-1)).derivative).eval s * ((400 : ℂ)+a)^(-(2*k-1 : ℂ))

def correctionPolynomialD2 (s : ℂ) (a : ℝ) : ℂ :=
  2*((400 : ℂ)+a)/(s-1)^3 +
    ∑ k ∈ Finset.Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        ((ascPochhammer ℂ (2*k-1)).derivative.derivative).eval s *
          ((400 : ℂ)+a)^(-(2*k-1 : ℂ))

theorem correctionPolynomial_hasDerivAt (a : ℝ) {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (fun z => correctionPolynomial z a) (correctionPolynomialD1 s a) s := by
  have hs0 : s-1 ≠ 0 := sub_ne_zero.mpr hs
  have hrat : HasDerivAt (fun z : ℂ => ((400 : ℂ)+a)/(z-1))
      (-((400 : ℂ)+a)/(s-1)^2) s := by
    convert (hasDerivAt_const s ((400 : ℂ)+a)).div ((hasDerivAt_id s).sub_const 1) hs0 using 1
    · rfl
    · simp
  have hsum : HasDerivAt (fun z : ℂ => ∑ k ∈ Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        (ascPochhammer ℂ (2*k-1)).eval z * ((400 : ℂ)+a)^(-(2*k-1 : ℂ)))
      (∑ k ∈ Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        ((ascPochhammer ℂ (2*k-1)).derivative).eval s * ((400 : ℂ)+a)^(-(2*k-1 : ℂ))) s := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (((ascPochhammer ℂ (2*k-1)).hasDerivAt s).const_mul _).mul_const _
  exact (hrat.add_const (1/2)).add hsum

theorem correctionPolynomialD1_hasDerivAt (a : ℝ) {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (fun z => correctionPolynomialD1 z a) (correctionPolynomialD2 s a) s := by
  have hs0 : s-1 ≠ 0 := sub_ne_zero.mpr hs
  have hrat : HasDerivAt (fun z : ℂ => -((400 : ℂ)+a)/(z-1)^2)
      (2*((400 : ℂ)+a)/(s-1)^3) s := by
    convert (hasDerivAt_const s (-((400 : ℂ)+a))).div
      (((hasDerivAt_id s).sub_const 1).pow 2) (pow_ne_zero _ hs0) using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq]
      field_simp [hs0] <;> ring
  have hsum : HasDerivAt (fun z : ℂ => ∑ k ∈ Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        ((ascPochhammer ℂ (2*k-1)).derivative).eval z * ((400 : ℂ)+a)^(-(2*k-1 : ℂ)))
      (∑ k ∈ Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        ((ascPochhammer ℂ (2*k-1)).derivative.derivative).eval s *
          ((400 : ℂ)+a)^(-(2*k-1 : ℂ))) s := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact ((((ascPochhammer ℂ (2*k-1)).derivative).hasDerivAt s).const_mul _).mul_const _
  exact hrat.add hsum

end
end F8Direct.EM10
