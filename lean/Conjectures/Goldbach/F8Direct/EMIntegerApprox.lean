import Conjectures.Goldbach.F8Direct.EMFiveCorrections

namespace F8Direct.EM10
open Finset Set
noncomputable section

def correctionPolynomial (s : ℂ) (a : ℝ) : ℂ :=
  ((400 : ℂ)+a)/(s-1) + 1/2 +
    ∑ k ∈ Finset.Icc (1 : ℕ) 5,
      (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        (ascPochhammer ℂ (2*k-1)).eval s * ((400 : ℂ)+a)^(-(2*k-1 : ℂ))

def integerBranchApprox (s : ℂ) (r : ℝ) : ℂ :=
  (∑ n ∈ Finset.range 400, (3*(n : ℂ)+(r : ℂ))^(-s)) +
    ((1200 : ℂ)+r)^(-s)*correctionPolynomial s (r/3)

def integerCharacterApprox (s : ℂ) : ℂ :=
  integerBranchApprox s 1 - integerBranchApprox s 2

theorem scale_positive_power (s : ℂ) {z : ℝ} (hz : 0 < z) :
    (3 : ℂ)^(-s)*(z : ℂ)^(-s) = ((3*z : ℝ) : ℂ)^(-s) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 3) hz.le (-s)).symm

theorem correction_term_factor (s : ℂ) {a : ℝ} (ha : 0 < 400+a) (k : ℕ) :
    evenCorrection s a k = ((400 : ℂ)+a)^(-s) *
      ((bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
        (ascPochhammer ℂ (2*k-1)).eval s * ((400 : ℂ)+a)^(-(2*k-1 : ℂ))) := by
  have hz : (400 : ℂ)+a ≠ 0 := by
    have hcast : (400 : ℂ)+a = ((400+a : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr ha.ne'
  unfold evenCorrection
  rw [show -s-(2*k-1 : ℂ) = -s + -(2*k-1 : ℂ) by ring,
    Complex.cpow_add _ _ hz]
  ring

theorem hurwitzApprox_factor_tail (s : ℂ) {a : ℝ} (ha : 0 < 400+a) :
    hurwitzApprox s a =
      (∑ n ∈ Finset.range 400, ((n : ℂ)+a)^(-s)) +
      ((400 : ℂ)+a)^(-s)*correctionPolynomial s a := by
  have hz : (400 : ℂ)+a ≠ 0 := by
    have hcast : (400 : ℂ)+a = ((400+a : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr ha.ne'
  have hp : ((400 : ℂ)+a)^(1-s) = ((400 : ℂ)+a)^(-s)*((400 : ℂ)+a) := by
    rw [show (1 : ℂ)-s = -s+1 by ring, Complex.cpow_add _ _ hz, Complex.cpow_one]
  rw [hurwitzApprox_eq_five, hp]
  simp_rw [correction_term_factor s ha]
  rw [← Finset.mul_sum]
  dsimp only [correctionPolynomial]
  ring

theorem scaled_hurwitzApprox_eq_integer (s : ℂ) {r : ℝ} (hr : 0 < r) :
    (3 : ℂ)^(-s)*hurwitzApprox s (r/3) = integerBranchApprox s r := by
  have ht : 0 < (400 : ℝ)+r/3 := by positivity
  rw [hurwitzApprox_factor_tail s ht, mul_add, Finset.mul_sum]
  have hterm (n : ℕ) :
      (3 : ℂ)^(-s)*((n : ℂ)+(r/3 : ℝ))^(-s) = (3*(n : ℂ)+(r : ℂ))^(-s) := by
    push_cast
    have hz : 0 < (n : ℝ)+r/3 := by positivity
    have h := scale_positive_power s hz
    push_cast at h
    convert h using 1 <;> congr 1 <;> ring
  simp_rw [hterm]
  have htail : (3 : ℂ)^(-s)*((400 : ℂ)+(r/3 : ℝ))^(-s) = ((1200 : ℂ)+r)^(-s) := by
    simpa only [Nat.cast_ofNat, show (3 : ℂ)*400 = 1200 by norm_num] using hterm 400
  rw [← mul_assoc, htail]
  rfl

theorem characterApprox_eq_integer (s : ℂ) :
    characterApprox s = integerCharacterApprox s := by
  unfold characterApprox integerCharacterApprox
  rw [mul_sub]
  have h1 := scaled_hurwitzApprox_eq_integer s (by norm_num : (0 : ℝ) < 1)
  have h2 := scaled_hurwitzApprox_eq_integer s (by norm_num : (0 : ℝ) < 2)
  norm_num at h1 h2
  rw [h1,h2]

theorem norm_actual_character_sub_integer_lt {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖Zero1.chi.LFunction ((σ : ℂ)+1000*Complex.I) -
      integerCharacterApprox ((σ : ℂ)+1000*Complex.I)‖ < 21/25000 := by
  rw [← characterApprox_eq_integer]
  exact norm_actual_character_sub_approx_lt hσ0 hσ1

end
end F8Direct.EM10
