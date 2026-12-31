import Conjectures.TriangleLogSaving.Gr05.Model

/- The powerset and multiples estimates adapt our GV06 Tot and GW09,
   following kamyururi's Gu01. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown
open SiftGU

private def wtM (i : ℕ) := ((i:ℝ)-1)⁻¹

private lemma wtMPos (i : ℕ) (h : 2 ≤ i) : 0 ≤ wtM i := by
  have hi : (2:ℝ) ≤ i := by exact_mod_cast h
  exact inv_nonneg.mpr (by linarith)

private lemma powerCost (k n : ℕ) :
    cost n ^ k ≤ ∏ i ∈ n.primeFactors, (1 + (2:ℝ)^k * wtM i) := by
  rw [cost, ← prod_pow]
  apply Finset.prod_le_prod₀
  · intro i hi
    have h : 1 < (i:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hi).one_lt
    exact pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le)) _
  intro i hi
  have h := (Nat.prime_of_mem_primeFactors hi).two_le
  have h' : 2 ≤ (i:ℝ) := by exact_mod_cast h
  have hi0 : (0:ℝ) < i := by linarith
  have hp : 0 < (i:ℝ) - 1 := by linarith
  have hw := wtMPos i h
  have hu : wtM i ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have eq : (1-(i:ℝ)⁻¹)⁻¹ = 1 + wtM i := by
    unfold wtM
    rw [show 1 - (i:ℝ)⁻¹ = (i-1 : ℝ)/i by field_simp]
    field_simp
    ring
  rw [eq]
  suffices (1 + wtM i)^k ≤ 1 + ((2:ℝ)^k-1) * wtM i by
    exact this.trans (by nlinarith)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have h2 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + wtM i)).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg hw (sub_nonneg.mpr hu))]

private lemma budgetM (N k : ℕ) :
    (∏ i ∈ Icc 2 N, (1 + (2:ℝ)^k * wtM i / i)) ≤ exp (2^k) := by
  have hs (n : ℕ) (hn : 1 ≤ n) :
      (∑ i ∈ Icc 2 n, wtM i / i) = 1 - (n:ℝ)⁻¹ := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [show Icc 2 1 = ∅ by decide]
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega), ih, wtM, Nat.cast_succ, add_sub_cancel_right]
      have h : 0 < (n:ℝ) := by exact_mod_cast hn
      field_simp
      ring
  by_cases hn : 1 ≤ N
  · refine (Real.prod_one_add_le_exp_sum (Icc 2 N) (f := fun i => (2:ℝ)^k * wtM i / i)
      (fun i => by
        by_cases hi : 2 ≤ i
        · have := wtMPos i hi
          positivity
        · have : i ≤ 1 := by omega
          interval_cases i <;> norm_num [wtM])).trans ?_
    simp only [mul_div_assoc, ← Finset.mul_sum, hs N hn]
    exact exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  · have : N = 0 := by omega
    simp only [this, show Icc 2 (0:ℕ) = ∅ by decide, prod_empty]
    exact Real.one_le_exp (by positivity)

private lemma multBound (N d : ℕ) (hd : 0 < d) :
    (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ N / (d:ℝ) := by
  have h : ((Icc 1 N).filter (fun n => d ∣ n)).card ≤ (Icc 1 (N/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdiv) hd, Nat.div_le_div_right hu⟩
    · intro x hx y hy h
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self N d)

theorem costMoment (N k : ℕ) : ∑ n ∈ Icc 1 N, cost n ^ k ≤ exp (2^k)*(N:ℝ) := by
  let S := Icc 2 N
  let D (t : Finset ℕ) := ∏ i ∈ t, i
  let W (t : Finset ℕ) := ∏ i ∈ t, (2:ℝ)^k * wtM i
  have hw (t : Finset ℕ) (ht : t ∈ S.powerset) : 0 ≤ W t :=
    prod_nonneg fun i hi => mul_nonneg (by positivity) (wtMPos i (mem_Icc.mp (mem_powerset.mp ht hi)).1)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ t ∈ S.powerset, if D t ∣ n then W t else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      refine (powerCost k n).trans ?_
      rw [prod_one_add, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        have hs := mem_powerset.mp ht
        refine mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => ?_),
          dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) hs) (Nat.prod_primeFactors_dvd n)⟩
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (hs hi)).two_le,
          (Nat.le_of_dvd hl (Nat.dvd_of_mem_primeFactors (hs hi))).trans hu⟩
      · exact fun t ht _ => hw t (mem_filter.mp ht).1
    _ ≤ (∏ i ∈ S, (1 + (2:ℝ)^k * wtM i / i)) * (N:ℝ) := by
      rw [sum_comm, prod_one_add, sum_mul]
      refine sum_le_sum fun t ht => ?_
      have hd : 0 < D t := prod_pos fun i hi =>
        lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (mem_powerset.mp ht hi)).1
      rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib, ← Nat.cast_prod]
      refine (mul_le_mul_of_nonneg_right (multBound N (D t) hd) (hw t ht)).trans ?_
      change (N:ℝ) / D t * W t ≤ W t / D t * N
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (budgetM N k) (by positivity)

end Crown
