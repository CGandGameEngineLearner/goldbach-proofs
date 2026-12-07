import RowProof

namespace ButheRow.Macrocell
open Real Chebyshev ArithmeticFunction Finset
open scoped ArithmeticFunction

abbrev A : ℕ := 1000000000000
abbrev B : ℕ := 1000004194304

private def roots : List ℕ := [0, 0, 0, 10000, 1000, 251, 100, 51, 31, 21, 15, 12, 10, 8, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

private theorem rootTable : ∀ k : Fin 40, 3 ≤ k.val →
    (roots[k.val]!)^k.val ≤ A ∧ B < (roots[k.val]!+1)^k.val := by decide +kernel

theorem noProperPower {p k : ℕ} (hp : p.Prime) (he : 2 ≤ k)
    (ha : A < p^k) (hb : p^k ≤ B) : False := by
  have hlt : k < 40 := by
    by_contra! h
    have hh := (Nat.pow_le_pow_left hp.two_le 40).trans (Nat.pow_le_pow_right hp.pos h)
    exact (show B < 2^40 by decide).not_ge (hh.trans hb)
  by_cases h2 : k = 2
  · subst k
    have pmin : 1000000 < p := by
      by_contra! h
      exact ha.not_ge ((Nat.pow_le_pow_left h 2).trans (by decide))
    have pmax : p < 1000003 := by
      by_contra! h
      exact (show B < 1000003^2 by decide).not_ge ((Nat.pow_le_pow_left h 2).trans hb)
    interval_cases p <;> norm_num1 at hp
  · have hh := rootTable ⟨k,hlt⟩ (by dsimp; omega)
    let r := roots[k]!
    change r^k ≤ A ∧ B < (r+1)^k at hh
    by_cases comp : p ≤ r
    · exact ha.not_ge ((Nat.pow_le_pow_left comp k).trans hh.1)
    · exact hh.2.not_ge ((Nat.pow_le_pow_left (by omega : r+1 ≤ p) k).trans hb)

theorem mangoldt_eq_prime {n : ℕ} (ha : A < n) (hb : n ≤ B) :
    Λ n = if n.Prime then Real.log n else 0 := by
  by_cases hp : n.Prime
  · simp [hp,vonMangoldt_apply_prime hp]
  · rw [ite_eq_right hp]
    apply vonMangoldt_eq_zero_iff.mpr
    rintro hn
    obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hn
    by_cases h : k=1
    · simp [h,pr] at hp
    · exact noProperPower pr (by omega) ha hb

/- The following two prime-sum lemmas are from PsiFinite/Block.lean at the Apache-2.0 revision identified in RowSieve. -/
theorem prime_part_block (A : ℕ) (hA : Even A) (hA2 : 2 ≤ A) : ∀ W : ℕ,
    ∑ m ∈ Ioc A (A + 2 * W), (if m.Prime then Real.log m else 0) =
      ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) := by
  intro W
  induction W with
  | zero => simp
  | succ W ih =>
    rw [show A + 2 * (W + 1) = (A + 2 * W + 1) + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]
    have hev : ¬ (A + 2 * W + 1 + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h | h
      · omega
      · obtain ⟨k, hk⟩ := hA; omega
    rw [ite_eq_right hev, add_zero, show A + 2 * W + 1 = A + 1 + 2 * W by ring]

theorem prime_part_bounds (A W : ℕ) (hA : 1 ≤ A) :
    (∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0)) * Real.log A ≤
      ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) ∧
    ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) ≤
      (∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0)) * Real.log (A + 2 * W) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum; intro j hj
    split_ifs
    · rw [one_mul]; apply Real.log_le_log hA0; push_cast; linarith
    · simp
  · apply Finset.sum_le_sum; intro j hj
    have hj' := Finset.mem_range.mp hj
    split_ifs
    · rw [one_mul]; apply Real.log_le_log (by positivity); push_cast
      have : (j : ℝ) + 1 ≤ W := by exact_mod_cast hj'
      linarith
    · simp


def oddCount (lo w : ℕ) : ℕ :=
  ∑ j ∈ range w, (if (lo+2*j).Prime then 1 else 0 : ℕ)

theorem addCounts {lo w v c d : ℕ} (h : oddCount lo w = c) (q : oddCount (lo+2*w) v = d) :
    oddCount lo (w+v) = c+d := by
  rw [← h, ← q]
  simp only [oddCount, sum_range_add, Nat.mul_add, Nat.add_assoc]

theorem prefixMass {w c : ℕ} (hw : w ≤ 2097152) (count : oddCount (A+1) w = c) :
    (c:ℝ)*27.63102111 ≤ psi (A+2*w : ℕ) - psi A ∧
    psi (A+2*w : ℕ) - psi A ≤ c*(27.63102113 + 4194304/1000000000000) := by
  have hab : A+2*w ≤ B := by dsimp [A,B]; omega
  have split : psi (A+2*w : ℕ) - psi A = ∑ m ∈ Ioc A (A+2*w), Λ m := by
    simp only [Chebyshev.psi,Nat.floor_natCast]
    rw [← Finset.sum_Ioc_consecutive (fun m => Λ m) (Nat.zero_le A) (by omega : A ≤ A+2*w)]
    ring
  rw [split, Finset.sum_congr rfl (fun m hm => mangoldt_eq_prime (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans hab))]
  rw [prime_part_block A (by decide) (by decide)]
  have p := prime_part_bounds A w (by decide)
  have cc : (∑ j ∈ range w, (if (A+1+2*j).Prime then (1:ℝ) else 0)) = c := by
    unfold oddCount at count
    exact_mod_cast count
  rw [cc] at p
  have lower : 27.63102111 ≤ log (A:ℝ) := by
    change 27.63102111 ≤ log (1000000000000:ℝ)
    rw [show (1000000000000:ℝ) = 10^12 by norm_num, Real.log_pow, Real.log_ten_eq]
    norm_num1
    linarith [Real.log_five_gt_d9,Real.log_two_gt_d9]
  have upper : log (A:ℝ) ≤ 27.63102113 := by
    change log (1000000000000:ℝ) ≤ 27.63102113
    rw [show (1000000000000:ℝ) = 10^12 by norm_num, Real.log_pow, Real.log_ten_eq]
    norm_num1
    linarith [Real.log_five_lt_d9,Real.log_two_lt_d9]
  have last : log (B:ℝ) ≤ 27.63102113 + 4194304/1000000000000 := by
    have t := Real.log_le_sub_one_of_pos
      (by norm_num [A,B] : (0:ℝ) < (B:ℝ)/A)
    rw [Real.log_div (by norm_num [B]) (by norm_num [A])] at t
    norm_num [A,B] at t upper ⊢
    linarith
  have last' := (Real.log_le_log (by positivity : (0:ℝ) < (A:ℝ)+2*w)
    (show (A:ℝ)+2*w ≤ B by exact_mod_cast hab)).trans last
  exact ⟨(mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg c)).trans p.1,
    p.2.trans (mul_le_mul_of_nonneg_left last' (Nat.cast_nonneg c))⟩

theorem psiMassOfCount (count : oddCount (A+1) 2097152 = 151523) :
    (4186735:ℝ) ≤ psi B - psi A ∧ psi B - psi A ≤ 4186736 := by
  have p := prefixMass (by decide) count
  exact ⟨(by norm_num : (4186735:ℝ) ≤ 151523*27.63102111).trans p.1,
    p.2.trans (by norm_num)⟩

end ButheRow.Macrocell
