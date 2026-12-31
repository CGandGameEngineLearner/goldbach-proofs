import Mathlib

open Finset
namespace RoughH

private noncomputable def coeffT (k n : ℕ) : ℝ :=
  if n < k then (-1)^n else if n = k then -1 else 0

private lemma cm (k n : ℕ) : |coeffT k n| ≤ 1 := by
  unfold coeffT
  split_ifs <;> simp [abs_pow]

private lemma paired (k n : ℕ) : coeffT k n + coeffT k (n+1) ≤ 0 := by
  by_cases h : n+1 < k
  · simp [coeffT, h, show n < k by omega, pow_succ]
  have h1 := (abs_le.mp (cm k n)).2
  by_cases e : n+1 = k
  · rw [show coeffT k (n+1) = -1 by simp [coeffT, e]]
    linarith
  have hn : ¬ n < k := by omega
  simp only [coeffT, ite_eq_right hn, ite_eq_right h, ite_eq_right e, add_zero]
  split <;> norm_num

private lemma points (P : Finset ℕ) (m k : ℕ) (hk : 1 ≤ k)
    (b : ℕ → ℕ → Prop) [∀ i p, Decidable (b i p)] :
    (∑ s ∈ P.powerset, coeffT k s.card *
      (((range m).filter fun i => ∀ p ∈ s, b i p).card : ℝ)) ≤
      (((range m).filter fun i => ∀ p ∈ P, ¬ b i p).card : ℝ) := by
  simp only [← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have eq : P.powerset.filter (fun s => ∀ p ∈ s, b i p) = (P.filter (b i)).powerset := by
    ext s
    simp only [mem_filter, mem_powerset, subset_iff]
    grind
  rw [eq]
  split
  · rename_i h
    rw [filter_eq_empty_iff.mpr h]
    simp [coeffT, show 0 < k by omega]
  · rename_i h
    push Not at h
    obtain ⟨p,hp,hb⟩ := h
    have he := mem_filter.mpr ⟨hp,hb⟩
    generalize ht : P.filter (b i) = t
    have hpt : p ∈ t := ht ▸ he
    rw [← insert_erase hpt, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
    refine sum_nonpos fun s hs => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))]
    exact paired _ _

private lemma bill (y k : ℕ) (hy : 2 ≤ y) :
    (∑ s ∈ y.primesLE.powerset.filter (fun s => s.card ≤ k), ∏ p ∈ s, (p:ℝ))
      ≤ (y:ℝ)^(2*k) := by
  let S := y.primesLE.powerset.filter (fun s => s.card ≤ k)
  have aux (s : Finset ℕ) (hs : s ∈ S) : (∏ p ∈ s, p) ∈ Icc 1 (y^k) := by
    obtain ⟨a,c⟩ := mem_filter.mp hs
    have h := mem_powerset.mp a
    refine mem_Icc.mpr ⟨prod_pos (fun p hp => (Nat.prime_of_mem_primesLE (h hp)).pos), ?_⟩
    calc
      _ ≤ ∏ _p ∈ s, y := prod_le_prod (fun p hp => Nat.le_of_mem_primesLE (h hp))
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) c
  have inj (s : Finset ℕ) (hs : s ∈ S) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE
      (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hc : S.card ≤ y^k := by
    suffices S.card ≤ (Icc 1 (y^k)).card by simpa using this
    exact card_le_card_of_injOn (fun s => ∏ p ∈ s, p) aux
      (fun s hs t ht e => (inj s hs).symm.trans ((congrArg Nat.primeFactors e).trans (inj t ht)))
  calc
    _ ≤ ∑ _s ∈ S, (y:ℝ)^k := sum_le_sum fun s hs => by
      rw [← Nat.cast_prod]
      exact_mod_cast (mem_Icc.mp (aux s hs)).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private lemma tailT (k n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (-1:ℝ)^n * x ≤ coeffT k n * x + 2 * (2^n*x) / 2^k := by
  by_cases h : n < k
  · rw [show coeffT k n = (-1)^n by simp [coeffT,h]]
    exact le_add_of_nonneg_right (by positivity)
  have hn : (-1:ℝ)^n ≤ 1 := le_trans (le_abs_self _) (by simp [abs_pow])
  have ha := (abs_le.mp (cm k n)).1
  have he : x ≤ 2^n*x / 2^k := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_gt h)) hx
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right hn hx, mul_le_mul_of_nonneg_right ha hx]

private lemma mainT (P : Finset ℕ) (k : ℕ) (μ : ℕ → ℝ) (hm : ∀ p ∈ P, 0 ≤ μ p) :
    (∏ p ∈ P, (1-μ p)) ≤ (∑ s ∈ P.powerset, coeffT k s.card * ∏ p ∈ s, μ p) +
      2 * (∏ p ∈ P, (1+2*μ p)) / 2^k := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg, prod_mul_distrib, prod_const]
  rw [mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun s hs => tailT _ _ _ (prod_nonneg fun p hp => hm p (mem_powerset.mp hs hp))

theorem truncated (y k m : ℕ) (hy : 2 ≤ y) (hk : 1 ≤ k)
    (μ : ℕ → ℝ) (hm : ∀ p ∈ y.primesLE, 0 ≤ μ p)
    (bad : ℕ → ℕ → Prop) [∀ i p, Decidable (bad i p)]
    (hc : ∀ s : Finset ℕ, s ⊆ y.primesLE →
      |(((range m).filter (fun i => ∀ p ∈ s, bad i p)).card : ℝ) -
         m * ∏ p ∈ s, μ p| ≤ ∏ p ∈ s, (p:ℝ)) :
    (m:ℝ) * (∏ p ∈ y.primesLE, (1-μ p)) ≤
      (((range m).filter (fun i => ∀ p ∈ y.primesLE, ¬bad i p)).card : ℝ) +
      2*m*(∏ p ∈ y.primesLE, (1+2*μ p))/2^k + 2*(y:ℝ)^(2*k) := by
  let A (s : Finset ℕ) := (((range m).filter (fun i => ∀ p ∈ s, bad i p)).card : ℝ)
  have upper : (m:ℝ) * (∑ s ∈ y.primesLE.powerset, coeffT k s.card * ∏ p ∈ s, μ p) ≤
      (∑ s ∈ y.primesLE.powerset, coeffT k s.card * A s) + (y:ℝ)^(2*k) := by
    refine le_trans ?_ (add_le_add_right (bill y k hy) _)
    rw [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    split
    · have he : |A s - m * ∏ p ∈ s, μ p| ≤ ∏ p ∈ s, (p:ℝ) := hc s (mem_powerset.mp hs)
      have h := mul_le_mul_of_nonneg_right (cm k s.card) (abs_nonneg (A s - m * ∏ p ∈ s, μ p))
      rw [← abs_mul, one_mul] at h
      linarith [(abs_le.mp (h.trans he)).1]
    · rename_i hn
      simp [coeffT, Nat.not_lt.mpr (le_of_not_ge hn), ne_of_gt (lt_of_not_ge hn)]
  have h := mul_le_mul_of_nonneg_left (mainT y.primesLE k μ hm) (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_add, ← mul_div_assoc, ← mul_assoc, mul_comm (m:ℝ) 2] at h
  have hp : (∑ s ∈ y.primesLE.powerset, coeffT k s.card * A s) ≤
      (((range m).filter (fun i => ∀ p ∈ y.primesLE, ¬bad i p)).card : ℝ) :=
    points _ _ _ hk bad
  linarith [show 0 ≤ (y:ℝ)^(2*k) by positivity]

end RoughH
