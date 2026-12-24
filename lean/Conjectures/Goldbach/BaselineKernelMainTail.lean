import Mathlib

open Finset

private theorem baseline_bound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    |(-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4| ≤ 203 := by
  have ha (k : ℕ) : 0 ≤ x^k := pow_nonneg hx k
  have hb (k : ℕ) : x^k ≤ 1 := pow_le_one₀ hx hu
  rw [abs_le]
  constructor <;> linarith [ha 2,ha 3,ha 4,hb 2,hb 3,hb 4]

theorem Conjectures.Goldbach.BaselineKernelMainTail : (∀ (N s i : ℕ), s ∈ (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N) →
  i ∈ Finset.range (((2*N-1)/3-N/3-1)+1) →
  let h : ℝ → ℝ := fun x => (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4
  let quotientLogArgument : ℕ → ℕ → ℝ := fun b d => if 1 < b ∧ d ≤ b then 1 - Real.log (d : ℝ) / Real.log (b : ℝ) else 0
  let centralQuotientIndex : ℕ → ℕ := fun i => (N - (N/3+i+1)) / s
  let centralMovingQuotientCoefficient : ℕ → ℕ → ℝ := fun d i => (ArithmeticFunction.moebius d : ℝ) * h (quotientLogArgument (centralQuotientIndex i) d)
  let centeredBaselineKernelTerm : ℕ → ℕ → ℝ := fun i d => (1 / ((s * d).totient : ℝ)) * centralMovingQuotientCoefficient d i
  let centeredBaselineKernel : ℕ → ℝ := fun i => ∑ d ∈ Finset.range (N + 1), centeredBaselineKernelTerm i d
  let centralReciprocalLog : ℕ → ℝ := fun i => 1 / Real.log ((N / 3 + i + 1 : ℕ) : ℝ)
  let centeredBaselineTotal : ℝ := ∑ i ∈ Finset.range (((2*N-1)/3-N/3-1)+1), centralReciprocalLog i * centeredBaselineKernel i
  let centeredBaselineTailKernel : ℕ → ℝ := fun i => ∑ d ∈ Finset.Icc 2 (min N (centralQuotientIndex i)), centeredBaselineKernelTerm i d
  centeredBaselineKernel i = (∑ d ∈ Finset.Icc 1 (min N (centralQuotientIndex i)), centeredBaselineKernelTerm i d) ∧
    |centeredBaselineKernel i| ≤ 203 * (∑ d ∈ Finset.Icc 1 (min N (centralQuotientIndex i)), (1 / ((s * d).totient : ℝ))) ∧
    centeredBaselineKernel i = -(1 / (s.totient : ℝ)) + (∑ d ∈ Finset.Icc 2 (min N (centralQuotientIndex i)), centeredBaselineKernelTerm i d) ∧
    centeredBaselineTotal = -(1 / (s.totient : ℝ)) * (∑ i ∈ Finset.range (((2*N-1)/3-N/3-1)+1), centralReciprocalLog i) + (∑ i ∈ Finset.range (((2*N-1)/3-N/3-1)+1), centralReciprocalLog i * centeredBaselineTailKernel i)) := by
  intro N s i hs hi h arg Q coeff term kernel logw total tail
  obtain ⟨hs,_,_,hN⟩ := mem_filter.mp hs
  obtain ⟨hs2,hsN⟩ := mem_Icc.mp hs
  let I := range (((2*N-1)/3-N/3-1)+1)
  have hQ (j : ℕ) (hj : j ∈ I) : 1 < Q j := by
    have hlarge : 16 * s ≤ N := by
      have h4 := Nat.pow_le_pow_left hs2 4
      rw [pow_succ] at hN
      exact (Nat.mul_le_mul_right s h4).trans hN
    have := mem_range.mp hj
    change j < ((2*N-1)/3-N/3-1)+1 at this
    exact (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by omega)
  have restrict (j : ℕ) :
      kernel j = ∑ d ∈ Icc 1 (min N (Q j)), term j d := by
    symm
    apply sum_subset
    · intro d hd
      rw [mem_Icc, le_min_iff] at hd
      exact mem_range.mpr (by omega)
    · intro d hd hx
      have := mem_range.mp hd
      rw [mem_Icc, le_min_iff] at hx
      by_cases hz : d = 0
      · subst d
        simp [term, coeff]
      have hlt : ¬ (1 < Q j ∧ d ≤ Q j) := by omega
      simp [term, coeff, arg, hlt, h]
  have splitK (j : ℕ) (hj : j ∈ I) :
      kernel j = -(1 / (s.totient : ℝ)) + tail j := by
    have hq := hQ j hj
    have hlo : 1 ≤ min N (Q j) := le_min (by omega) (by omega)
    rw [restrict, ← insert_Icc_add_one_left_eq_Icc hlo, sum_insert (by simp)]
    have h1 : term j 1 = -(1 / (s.totient : ℝ)) := by
      simp [term, coeff, arg, hq, hq.le, h]
      <;> ring
    rw [h1]
    <;> rfl
  refine ⟨restrict i, ?_, splitK i hi, ?_⟩
  · rw [restrict, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro d hd
    obtain ⟨hd1,hd⟩ := mem_Icc.mp hd
    have hdq := (le_min_iff.mp hd).2
    have hq := hQ i hi
    have hp : 0 < Real.log (Q i : ℝ) := Real.log_pos (by exact_mod_cast hq)
    have hpos : (1:ℝ) ≤ d := by exact_mod_cast hd1
    have hl := Real.log_nonneg hpos
    have hu := Real.log_le_log (by linarith : (0:ℝ) < d)
      (show (d:ℝ) ≤ Q i by exact_mod_cast hdq)
    have hx : 0 ≤ arg (Q i) d ∧ arg (Q i) d ≤ 1 := by
      unfold arg
      rw [ite_eq_left (And.intro hq hdq)]
      constructor
      · exact sub_nonneg.mpr ((div_le_one hp).mpr hu)
      · exact sub_le_self _ (div_nonneg hl hp.le)
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hc : |coeff d i| ≤ 203 := by
      unfold coeff
      rw [abs_mul]
      exact (mul_le_mul hmu (baseline_bound _ hx.1 hx.2) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    change |1 / ((s*d).totient : ℝ) * coeff d i| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((s*d).totient : ℝ)),mul_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · unfold total
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [splitK j hj]
    ring
