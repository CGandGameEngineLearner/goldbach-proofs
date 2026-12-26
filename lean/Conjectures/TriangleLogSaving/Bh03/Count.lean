import Conjectures.TriangleLogSaving.Bh03.Base

noncomputable section
namespace BH26
open Finset
open scoped Classical

private theorem un_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    (∏ i : Fin (n-1), (i.val+2) ^ n.factorization (i.val+2)) = n := by
  let g : Fin (n-1) → ℕ := fun i => i.val+2
  have hg : Set.InjOn g (↑(univ : Finset (Fin (n-1)))) := by
    intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  have hsub : n.primeFactors ⊆ univ.image g := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpn := Nat.le_of_mem_primeFactors hp
    refine mem_image.mpr ⟨⟨p-2,by omega⟩,mem_univ _,?_⟩
    exact Nat.sub_add_cancel hp2
  calc
    _ = ∏ p ∈ univ.image g, p ^ n.factorization p :=
      (prod_image (f := fun p => p ^ n.factorization p) hg).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      refine prod_subset hsub ?_
      intro p _ hp
      have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h,pow_zero]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem un_coordinate {n : ℕ} (f : Fin (n-1) → Fin (n+1))
    (hf : (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n)
    (hp : ∀ i, (f i).val ≠ 0 → Nat.Prime (i.val+2))
    (i : Fin (n-1)) : n.factorization (i.val+2) = (f i).val := by
  let v := fun j : Fin (n-1) => (j.val+2)^(f j).val
  have hne : ∀ j ∈ (univ : Finset (Fin (n-1))), v j ≠ 0 := by
    intro j _
    unfold v
    positivity
  calc
    _ = (∏ j, v j).factorization (i.val+2) := by rw [show (∏ j, v j) = n from hf]
    _ = ∑ j, (v j).factorization (i.val+2) := Nat.factorization_prod_apply hne
    _ = (v i).factorization (i.val+2) := by
      refine sum_eq_single_of_mem i (mem_univ _) ?_
      intro j _ hji
      by_cases hz : (f j).val = 0
      · simp [v,hz]
      have h : j.val+2 ≠ i.val+2 := fun h => hji (Fin.ext (Nat.add_right_cancel h))
      have hpj := hp j hz
      unfold v
      rw [hpj.factorization_pow, Finsupp.single_apply, ite_eq_right h]
    _ = (f i).val := by
      by_cases hz : (f i).val = 0
      · simp [v,hz]
      exact Nat.factorization_pow_self (hp i hz)

theorem count_primes {n : ℕ} (hn : 0 < n) : count primes n = 1 := by
  let f : Fin (n-1) → Fin (n+1) := fun i =>
    ⟨n.factorization (i.val+2),Nat.lt_succ_of_le (Nat.factorization_lt _ hn.ne').le⟩
  rw [count, ite_eq_right hn.ne',card_eq_one_iff_existsUnique]
  refine ⟨f, mem_filter.mpr ⟨mem_univ _,un_prod_factorization hn.ne',?_⟩,?_⟩
  · intro i hi
    have hp : Nat.Prime (i.val+2) := by
      by_contra h
      exact hi (Nat.factorization_eq_zero_of_not_prime n h)
    simp [primes,hp]
  · intro g hg
    obtain ⟨_,hv,ha⟩ := mem_filter.mp hg
    have hp : ∀ i, (g i).val ≠ 0 → Nat.Prime (i.val+2) := by
      intro i hi
      simpa [primes] using ha i hi
    funext i
    exact Fin.ext (un_coordinate g hv hp i).symm

theorem total_primes (x : ℝ) : total primes x = (⌊x⌋₊ : ℝ) := by
  calc
    _ = ∑ _n ∈ Icc 1 ⌊x⌋₊, (1:ℝ) := by
      refine sum_congr rfl ?_
      intro n hn
      rw [count_primes (mem_Icc.mp hn).1, Nat.cast_one]
    _ = _ := by simp [Nat.card_Icc]

theorem count_one (P : ℕ → Bool) : count P 1 = 1 := by
  simp [count]

theorem logCoeff_bound (P : ℕ → Bool) (n : ℕ) :
    |primePowers (gen P) n| ≤ ((n:ℝ)+1)^3 := by
  have hc (j : ℕ) : ((Icc j n).card : ℝ) ≤ (n:ℝ)+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast Nat.sub_le (n+1) j
  unfold primePowers
  calc
    _ ≤ ∑ m ∈ Icc 2 n, ∑ _k ∈ Icc 1 n, ((n:ℝ)+1) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      have hm' : (m:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (mem_Icc.mp hm).2
      by_cases h : m^k = n ∧ P m = true
      · rw [ite_eq_left h.1, gen, ite_eq_left h.2, abs_of_nonneg (Real.log_natCast_nonneg m)]
        exact (Real.log_le_self (Nat.cast_nonneg m)).trans (hm'.trans (by linarith))
      · have hz : (if m^k = n then gen P m else 0) = 0 := by
          split_ifs with hk
          · exact ite_eq_right (fun hp => h ⟨hk,hp⟩)
          · rfl
        rw [hz, abs_zero]
        positivity
    _ = ((Icc 2 n).card : ℝ) * (((Icc 1 n).card : ℝ) * ((n:ℝ)+1)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1) * (((n:ℝ)+1) * ((n:ℝ)+1)) := by
      gcongr
      · exact hc 2
      · exact hc 1
    _ = _ := by ring

theorem a_eq_logCoeff_sub (P : ℕ → Bool) (n : ℕ) :
    a P n = primePowers (gen P) n - primePowers (gen primes) n := by
  simp only [a, primePowers, b, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by
    by_cases hk : m^k = n <;> simp [hk]

end BH26
end
