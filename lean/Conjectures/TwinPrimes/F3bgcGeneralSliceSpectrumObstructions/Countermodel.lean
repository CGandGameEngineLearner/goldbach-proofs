import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Distribution
-- SPDX-License-Identifier: Apache-2.0

/-
SPDX-License-Identifier: Apache-2.0
Averaging and normalisation of the partition countermodel.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree

variable {n L : ℕ} {F d : R}

def model (n L : ℕ) (F : R) :=
  mean n (fun e : Trial n L => sample n e.1 (readRow e.2) F)

def maxWeight := 1 + 35*weightBound four + 4*weightBound five

theorem maxWeight_pos : 0 < maxWeight := by
  have h₁ := weightBound_nonneg four
  have h₂ := weightBound_nonneg five
  unfold maxWeight
  positivity

theorem blend_bound {A : Option I → ℝ} {v : ℝ}
    (h₁ : ∀ j, |A j| ≤ weightBound four) (h₂ : |v| ≤ weightBound five) :
    |blend A v| ≤ maxWeight := by
  have he : |∑ i ∈ five, A (some i)| ≤ 5 * weightBound four := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum (s := five) fun i _ => h₁ (some i)
    rwa [sum_const,nsmul_eq_mul,five_card,Nat.cast_ofNat] at h
  unfold blend
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 15),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  unfold maxWeight
  linarith only [he,h₁ none,h₂]

theorem mean_blend (A : Trial n L → Option I → ℝ) (v : Trial n L → ℝ) :
    mean n (fun e => blend (A e) (v e)) =
      blend (fun j => mean n (fun e => A e j)) (mean n v) := by
  simp only [mean,mul_sum]
  exact blend_sum (trials n L) (fun _ => scale n L) A v

theorem Frame.bounded (h : Frame n L) (s : Supply n) (F : R) :
    |model n L F| ≤ maxWeight := by
  unfold model sample
  rw [mean_blend]
  apply blend_bound
  · exact fun j => h.mean_charge (m := mFour n j) (fun x => h.labelFour x j) (h.offsetFour j) s F
  exact h.mean_charge (m := mFive n) h.labelFive (offsetFive n L) s F

theorem Frame.prime (h : Frame n L) (s : Supply n) (hp : F ∈ primes n) :
    model n L F = 1 := by
  have ht : (0:ℝ) < (trials n L).card := by exact_mod_cast h.trials_pos s
  have hn : 0 < n := by have := h.pos; have := h.lo; omega
  have he (e : Trial n L) (he : e ∈ trials n L) :
      sample n e.1 (readRow e.2) F = if readRow e.2 n = F then 1 else 0 :=
    h.samplePrime _ (rowTable (trial_mem.mp he)) hp
  rw [model,mean,sum_congr rfl he,scale,div_mul_eq_mul_div,div_eq_iff ht.ne',one_mul]
  rw [trials,sum_product]
  simp only [sum_boole,sum_const,nsmul_eq_mul,card_univ,card_product,Nat.cast_mul]
  rw [mul_left_comm,mul_comm ((primes n).card:ℝ),← Nat.cast_mul,rows_prime hn hp]

theorem Frame.plain (h : Frame n L) (hd : d.Monic) (hl : 3*d.natDegree ≤ 2*n) :
    ∑ F ∈ multiples n d, model n L F = 0 := by
  unfold model mean
  rw [← mul_sum,sum_comm,sum_eq_zero (fun e he =>
    h.samplePlain e.1 (rowTable (trial_mem.mp he)) hd hl),mul_zero]

theorem Frame.signed (h : Frame n L) (hd : d.Monic) (hl : 9*d.natDegree ≤ 2*n) :
    ∑ F ∈ multiples n d, mu F * model n L F = 0 := by
  simp only [model,mean,mul_left_comm (mu _) (scale n L),← mul_sum]
  rw [show (∑ F ∈ multiples n d, mu F * ∑ e ∈ trials n L, sample n e.1 (readRow e.2) F) =
        ∑ e ∈ trials n L, ∑ F ∈ multiples n d, mu F * sample n e.1 (readRow e.2) F from by
      simp only [mul_sum]; rw [sum_comm]]
  rw [sum_eq_zero (fun e he => h.sampleSigned e.1 (rowTable (trial_mem.mp he)) hd hl),mul_zero]

theorem countermodel :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∃ g : R → ℝ, (∀ F ∈ M n, |g F| ≤ C) ∧
      (∀ P ∈ primes n, g P = 1) ∧
      (∀ d : R, d.Monic → 3*d.natDegree ≤ 2*n → ∑ F ∈ multiples n d, g F = 0) ∧
      (∀ d : R, d.Monic → 9*d.natDegree ≤ 2*n → ∑ F ∈ multiples n d, mu F * g F = 0) := by
  obtain ⟨N,hN⟩ := supply_large
  refine ⟨maxWeight,max N (503100*503100),maxWeight_pos,fun n hn => ?_⟩
  have h := getFrame (le_of_max_le_right hn)
  have s := hN n (le_of_max_le_left hn)
  exact ⟨model n (n/503100),fun F _ => h.bounded s F,fun _ hp => h.prime s hp,
    fun _ hd hl => h.plain hd hl,fun _ hd hl => h.signed hd hl⟩

end GenThree.Counter
