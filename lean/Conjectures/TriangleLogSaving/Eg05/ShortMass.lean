import Conjectures.TriangleLogSaving.Eg05.ShortProducts

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Uniform

variable {S M T i P : ℕ}

namespace Regime
variable (r : Regime S M T)
include r

lemma logS : 1/2 ≤ Real.log S := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ S by exact_mod_cast r.two)
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma height_eq : height M = 1 + 10000*Real.log S := by
  rw [height,r.size,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

lemma mate_price (hi : i ∈ primeBand S 1000) :
    1/100 ≤ height M * harmonicMass (mates T i) ∧
    height M * harmonicMass (mates T i) ≤ 32 := by
  obtain ⟨h₀,h₁,h₂⟩ := r.interval hi
  obtain ⟨a,b⟩ := r.plenty.window r.two h₀ h₁ h₂
  have hp := (mem_primeBand.mp hi).2.2.pos
  have ht : endAt T i ≤ M := by
    have hu : 2*startAt T i ≤ T :=
      (Nat.mul_le_mul_right _ (show 2 ≤ 2*i by omega)).trans (Nat.mul_div_le _ _)
    exact h₂.trans (hu.trans (r.hi.trans ((r.pow (by decide)).trans_eq r.size.symm)))
  have hg := r.large
  have hn : 0 < (endAt T i:ℝ) := by exact_mod_cast (show 0 < endAt T i by omega)
  have hu : Real.log (endAt T i) ≤ height M := (Real.log_le_log hn
    (Nat.cast_le.mpr ht)).trans (le_add_of_nonneg_left (by norm_num))
  have hx : height M ≤ 8*Real.log (startAt T i) := by
    have := r.pos
    have hl := Real.log_le_log (by positivity : 0 < (S:ℝ)^1400)
      (show (S:ℝ)^1400 ≤ startAt T i by exact_mod_cast r.start hi)
    rw [Real.log_pow,Nat.cast_ofNat] at hl
    rw [r.height_eq]
    linarith [r.logS]
  unfold mates
  have hl := mass_pos (primeRange (startAt T i) (endAt T i))
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_right hu hl]
  · linarith only [b,mul_le_mul_of_nonneg_right hx hl]

lemma negative_sum :
    harmonicMass (negative S T) = ∑ i ∈ primeBand S 1000, (i:ℝ)⁻¹*harmonicMass (mates T i) := by
  rw [harmonicMass,negative,sum_image r.distinct,pieces,sum_sigma]
  simp only [combinedFactors,Nat.cast_mul,mul_inv,harmonicMass,mul_sum]

lemma price_negative :
    smallMass/100 ≤ height M * harmonicMass (negative S T) ∧
    height M * harmonicMass (negative S T) ≤ 32 := by
  obtain ⟨n,hn⟩ := r.power
  have hl := r.plenty.band_min r.two hn (show 1 ≤ 1000 by decide) (by decide)
  have hu := (r.plenty.band r.two hn (show 1 ≤ 1000 by decide)).2
  norm_num at hu
  have h₁ (i : ℕ) (hi : i ∈ primeBand S 1000) : (i:ℝ)⁻¹*(1/100) ≤
      height M*((i:ℝ)⁻¹*harmonicMass (mates T i)) := by
    rw [mul_left_comm (height M)]
    exact mul_le_mul_of_nonneg_left (r.mate_price hi).1 (by positivity)
  have h₂ (i : ℕ) (hi : i ∈ primeBand S 1000) :
      height M*((i:ℝ)⁻¹*harmonicMass (mates T i)) ≤ (i:ℝ)⁻¹*32 := by
    rw [mul_left_comm (height M)]
    exact mul_le_mul_of_nonneg_left (r.mate_price hi).2 (by positivity)
  rw [r.negative_sum,mul_sum]
  constructor
  · apply le_trans _ (sum_le_sum h₁)
    rw [←sum_mul]
    unfold harmonicMass at hl
    linarith
  · apply (sum_le_sum h₂).trans
    rw [←sum_mul]
    unfold harmonicMass at hu
    linarith

lemma totient_cap : rho (negative S T) ≤ 4*harmonicMass (negative S T) := by
  rw [rho,harmonicMass,mul_sum]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨_,_,_,i,j,hi,hj,_,_,he,rfl⟩ := r.negative_mem ht
  have h₁ := hi.two_le
  have h₂ := hj.two_le
  have h₃ : i*j ≤ 4*(i*j).totient := by
    rw [Nat.totient_mul ((Nat.coprime_primes hi hj).mpr he.ne),Nat.totient_prime hi,Nat.totient_prime hj]
    exact (Nat.mul_le_mul (by omega : i ≤ 2*(i-1)) (by omega : j ≤ 2*(j-1))).trans_eq (by ring)
  have hp : 0 < (i*j).totient := Nat.totient_pos.mpr (Nat.mul_pos hi.pos hj.pos)
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h₃

lemma price_rho : height M * rho (negative S T) ≤ 128 := by
  have h := mul_le_mul_of_nonneg_left r.totient_cap (pos_height M).le
  linarith only [h,r.price_negative.2]

theorem sieve (hp : P = S^100) : Sieve (negative S T) P := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [hp,←pow_mul]
    exact (r.negative_mem ht).1.2.trans (r.pow (by decide))
  · intro t ht
    obtain ⟨_,_,_,i,j,hi,hj,hl,hu,_,rfl⟩ := r.negative_mem ht
    rw [hp,←pow_mul]
    exact ⟨i,j,hi,hj,(r.pow (by decide)).trans hl,(r.pow (by decide)).trans hu,rfl⟩
  · have hh : 128 ≤ height M := by rw [r.height_eq]; linarith [r.logS]
    apply le_of_mul_le_mul_left _ (pos_height M)
    rw [mul_one]
    exact r.price_rho.trans hh

end Regime
end EG05
end
