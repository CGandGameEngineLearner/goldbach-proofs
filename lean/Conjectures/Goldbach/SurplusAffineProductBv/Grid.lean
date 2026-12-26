import Conjectures.Goldbach.SurplusAffineProductBv.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

lemma bin_mem {p N : ℕ} (hl : 1 ≤ L N) (hp : 1 ≤ p) (hp' : p ≤ N) :
    bin N p ∈ J N := by
  have he := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast hp) (Nat.cast_le.mpr hp')
  apply mem_Icc.mpr
  refine ⟨Nat.zero_le _,Nat.ceil_mono ?_⟩
  calc
    Real.log p * L N ^ 8 ≤ L N * L N ^ 8 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

lemma bin_bounds {p N : ℕ} (hl : 2 ≤ L N) (hp : 1 ≤ p) :
    (p:ℝ) ≤ U N (bin N p) ∧ U N (bin N p) ≤ p * (1 + 2 / L N ^ 8) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 : 2 ≤ L N ^ 8 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  have h2 : 0 < L N ^ 8 := by linarith
  unfold U bin
  constructor
  · rw [← Real.log_le_iff_le_exp hp', le_div_iff₀ h2]
    exact Nat.le_ceil _
  have he : (⌈Real.log p * L N ^ 8⌉₊:ℝ) / L N ^ 8 ≤ Real.log p + 1 / L N ^ 8 := by
    rw [div_le_iff₀ h2, right_distrib, div_mul_cancel₀ _ h2.ne']
    have hp1 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add, Real.exp_log hp']
  apply mul_le_mul_of_nonneg_left _ hp'.le
  have ht : 1 / L N ^ 8 ≤ (1:ℝ)/2 := by gcongr
  have ht' : 0 < 1 / L N ^ 8 := by positivity
  have hi := Real.add_one_le_exp (-(1 / L N ^ 8))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (by positivity)] at hi
  have hpos : 0 < -(1 / L N ^ 8) + 1 := by linarith
  apply le_of_mul_le_mul_left _ hpos
  rw [show 2 / L N ^ 8 = 2 * (1 / L N ^ 8) by ring]
  nlinarith [mul_le_mul_of_nonneg_left ht ht'.le]

lemma cube_lower {p N : ℕ} (hp : N < p^3) :
    (N:ℝ)^((1:ℝ)/3) ≤ p := by
  have h : (N:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast hp.le
  refine (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
  rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ p)]
  norm_num

lemma q_iff {q N : ℕ} {v : ℝ} (hn : 1 ≤ N) (hv : 0 ≤ v) :
    q ∈ Q N v ↔ Real.sqrt N < (q:ℝ) ∧ (q:ℝ) ≤ v ∧ q.Prime ∧ ¬q ∣ N := by
  have hn' : N ≠ 0 := by omega
  simp only [Q,D,Finset.mem_sdiff,mem_filter,mem_Ioc,Nat.floor_lt (Real.sqrt_nonneg _),
    Nat.le_floor_iff hv,Nat.mem_primeFactors]
  have ht (hq : q.Prime) (h : Real.sqrt N < (q:ℝ)) : N < q ^ 3 := by
    have h' : (N:ℝ) < (q:ℝ)^2 := (Real.sqrt_lt (by positivity) (by positivity)).mp h
    exact (show N < q^2 by exact_mod_cast h').trans_le (Nat.pow_le_pow_right hq.pos (by decide))
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    exact ⟨h1,h2,h3,fun h => h4 ⟨⟨h3,h,hn'⟩,ht h3 h1⟩⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨⟨h1,h2⟩,h3⟩,fun h => h4 h.1.2.1⟩
end SAPB
