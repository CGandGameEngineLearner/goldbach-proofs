import Conjectures.TriangleLogSaving.Eg05.Stock

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Finish
open EG05.Fourier EG05.Uniform

def tilt (B : ℕ) := 1 + 100000*(B:ℝ)
def density (B : ℕ) (c : ℝ) := yieldAt B c / tilt B^4

lemma tilt_pos (B : ℕ) : 0 < tilt B := by unfold tilt; positivity
lemma density_pos (B : ℕ) (c : ℝ) : 0 < density B c :=
  div_pos (yieldAt_pos ..) (pow_pos (tilt_pos _) _)

variable {C B n : ℕ} {s : Site C B} {c : ℝ} {U : Finset Candidate}

lemma height_linear (s : Site C B) : height s.M ≤ tilt B*s.h := by
  have hy : Real.log s.Y ≤ 10*s.h := by
    rw [s.Ypow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hh : 1 ≤ (s.h:ℝ) := by exact_mod_cast s.hp
  rw [s.regime.height_eq,s.Spow,Nat.cast_pow,Real.log_pow,tilt]
  linarith only [hh,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) B)]

lemma index_le_height (s : Site C B) (hn : Target s.T n) : (s.h:ℝ) ≤ height n := by
  have hy : (s.h:ℝ) ≤ Real.log s.Y := by
    rw [s.Ypow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    have hl : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) s.h)]
  have hp : 0 < (s.Y:ℝ) := by exact_mod_cast s.yp
  exact hy.trans ((Real.log_le_log hp (Nat.cast_le.mpr s.yS)).trans (hn.log_lo s.regime))

lemma height_power (s : Site C B) (hn : Target s.T n) :
    height s.M^4 ≤ (s.h:ℝ)^2 * (height n^2*tilt B^4) := by
  have h₀ := height_linear s
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left (index_le_height s hn) (tilt_pos B).le)
  have ht := pos_height s.M
  have he := mul_le_mul (pow_le_pow_left₀ ht.le h₀ 2) (pow_le_pow_left₀ ht.le h₁ 2)
    (sq_nonneg _) (sq_nonneg _)
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

lemma Stock.mass (h : Stock s c U) (hn : Target s.T n)
    (hm : U.card ≤ s.T^16 * (layer s U n).card) :
    density B c*n/height n^2 ≤ (layer s U n).card := by
  have hp := yieldAt_pos B c
  have ht := s.tp
  have hh := s.hp
  have hn₀ := pos_height n
  have h₀ := tilt_pos B
  have h₁ : (U.card:ℝ) ≤ (s.T:ℝ)^16 * (layer s U n).card := by exact_mod_cast hm
  have hu := h.many.trans (mul_le_mul (height_power s hn) h₁ (by positivity) (by positivity))
  have hl : (n:ℝ)*(s.T:ℝ)^16 ≤ (s.T:ℝ)^32 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.high : (n:ℝ) ≤ (s.T:ℝ)^16)
      (by positivity : 0 ≤ (s.T:ℝ)^16)).trans_eq (by ring)
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp.le)
    (sq_nonneg (s.h:ℝ))
  rw [density,div_mul_eq_mul_div,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s.h:ℝ)^2*(s.T:ℝ)^16)
  exact le_trans (le_of_eq (by ring)) ((he.trans hu).trans_eq (by ring))

end EG05.Finish
end
