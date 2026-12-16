module

public import EHP.CurvedPairKernel
public import EHP.StraightPairSeries

@[expose] public section

noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace EHP

/-- Below the high-pair threshold, the full-fiber congruence leaves
only diagonal pairs and the first pair of multiples of the degree. -/
theorem low_congruent_pair_classification (n j k : ℕ) (hn : 2 ≤ n)
    (hc : (j : ZMod n) = (k : ZMod n)) (hs : j+k ≤ n+1) :
    j = k ∨ (j = 0 ∧ k = n) ∨ (j = n ∧ k = 0) := by
  have ordered (j k : ℕ) (hc : (j : ZMod n) = (k : ZMod n))
      (hs : j+k ≤ n+1) (hjk : j < k) : j = 0 ∧ k = n := by
    have he := (ZMod.natCast_eq_natCast_iff' j k n).mp hc
    have hjn : j < n := by omega
    have hkn : n ≤ k := by
      by_contra! hk
      rw [Nat.mod_eq_of_lt hjn, Nat.mod_eq_of_lt hk] at he
      omega
    have hk : k = n ∨ k = n+1 := by omega
    rcases hk with rfl | rfl
    · rw [Nat.mod_eq_of_lt hjn, Nat.mod_self] at he
      exact ⟨he, rfl⟩
    · rw [Nat.mod_eq_of_lt hjn, Nat.add_mod, Nat.mod_self,
        Nat.mod_eq_of_lt (show 1 < n by omega)] at he
      simp only [zero_add, Nat.mod_eq_of_lt (show 1 < n by omega)] at he
      omega
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact Or.inr (Or.inl (ordered j k hc hs hjk))
  · exact Or.inl hjk
  · have hh := ordered k j hc.symm (by omega) hjk
    exact Or.inr (Or.inr ⟨hh.2, hh.1⟩)

theorem pair_exponent_le_one_iff (n j k : ℕ) (hn : 0 < n) :
    ((j : ℝ)+(k : ℝ)-1)*(n : ℝ)⁻¹ ≤ 1 ↔ j+k ≤ n+1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← div_eq_mul_inv, div_le_iff₀ hnR]
  constructor
  · intro h
    have hh : (j : ℝ)+(k : ℝ) ≤ (n : ℝ)+1 := by linarith
    exact_mod_cast hh
  · intro h
    have hh : (j : ℝ)+(k : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast h
    linarith

/-- The first off-diagonal pair is signed. Adding the two target arms
retains its imaginary part instead of replacing it by its modulus. -/
theorem first_pair_two_arm_phase (a : ℂ) (θ : ℝ) :
    (a*Complex.exp (((-θ : ℝ) : ℂ)*I) + conj a*Complex.exp ((θ : ℂ)*I) +
      a*Complex.exp (((-(Real.pi-θ) : ℝ) : ℂ)*I) +
      conj a*Complex.exp (((Real.pi-θ : ℝ) : ℂ)*I)).re = 4*a.im*Real.sin θ := by
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg,
    Real.cos_pi_sub, Real.sin_pi_sub]
  ring

end EHP
