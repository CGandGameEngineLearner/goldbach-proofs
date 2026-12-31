import Conjectures.TriangleLogSaving.Gr05.Sieve

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Weighted with its original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace EngineA
open Crown

open scoped Topology


-- General weighted form of the pairing argument in our earlier GU06.
-- Adapted from our GR05 Sieve with real weights and general local densities.
private def sg (k n : ℕ) : ℝ := if n < k then (-1)^n else 0

private lemma pair_bound (A : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    ‖(∑ s ∈ A.powerset, sg k s.card) - (if A = ∅ then 1 else 0)‖ ≤
      ∑ s ∈ A.powerset, if s.card = k then (1:ℝ) else 0 := by
  by_cases ha : A = ∅
  · simp [ha, sg,hk]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ha
  rw [ite_eq_right ha, sub_zero, ← insert_erase hx, sum_powerset_insert (notMem_erase _ _),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))]
  by_cases h : s.card+1 < k
  · simp [sg,h,show s.card < k by omega,pow_succ]
    split_ifs <;> norm_num
  by_cases h' : s.card < k
  · simp [sg,h',show s.card+1=k by omega, norm_pow]
    split_ifs <;> norm_num
  simp [sg,h,h']
  split_ifs <;> norm_num

private lemma paired {ι : Type} (I : Finset ι) (P : Finset ℕ) (bad : ι → ℕ → Prop) (k : ℕ) (hk : 0 < k)
    (f : ι → ℝ) :
    let J := fun s : Finset ℕ => I.filter fun i => ∀ p ∈ s, bad i p
    ‖(∑ s ∈ P.powerset, sg k s.card * ∑ i ∈ J s, f i) -
        ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), f i‖ ≤
    ∑ s ∈ P.powerset, if s.card = k then ∑ i ∈ J s, ‖f i‖ else (0:ℝ) := by
  dsimp only
  have e (s : Finset ℕ) : (if s.card = k then ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), ‖f i‖ else (0:ℝ)) =
      ∑ i ∈ I, if ∀ p ∈ s, bad i p then (if s.card = k then ‖f i‖ else 0) else 0 := by
    by_cases h : s.card = k <;> simp [h, sum_filter]
  simp only [e]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, ← sum_sub_distrib, sum_comm (s := P.powerset)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  let A := P.filter (bad i)
  have hset : P.powerset.filter (fun s => ∀ p ∈ s, bad i p) = A.powerset := by
    ext s; simp only [A, mem_filter, mem_powerset, subset_iff]; grind
  have hn : (∀ p ∈ P, ¬bad i p) ↔ A = ∅ := by simp [A,filter_eq_empty_iff]
  rw [← sum_filter, ← sum_filter, hset, ← sum_mul]
  simp only [hn]
  simpa only [← norm_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_mul] using
    mul_le_mul_of_nonneg_right (pair_bound A k hk) (norm_nonneg (f i))


private lemma majorize (n k : ℕ) (q A S M B C D : ℝ) (hq : 0 ≤ q) (ha : ‖A‖ ≤ B)
    (hc : 0 ≤ C) (h : n ≤ k → ‖S - A*q‖ ≤ C*q+D ∧ M ≤ B*q+D) :
    (if n=k then M else 0) + ‖sg k n * S - (-1)^n * (A*q)‖ ≤
      (C+2*B/2^k)*(2^n*q) + (if n ≤ k then D else 0) := by
  have hb := le_trans (norm_nonneg _) ha
  have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h2 (hk : k ≤ n) : 2*B*q ≤ 2*B/2^k*(2^n*q) := by
    rw [← mul_assoc (2*B/2^k)]
    apply mul_le_mul_of_nonneg_right _ hq
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  rcases lt_or_ge n k with hn|hn
  · rw [sg, ite_eq_right (ne_of_lt hn), ite_eq_left hn, ite_eq_left hn.le, zero_add, ← mul_sub]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    apply (h hn.le).1.trans
    rw [← mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (le_trans
      (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right (by positivity) h1)) hq) _
  simp only [sg,not_lt_of_ge hn,ite_false,zero_mul, zero_sub, norm_neg, norm_mul, norm_pow,
    norm_one, one_pow, one_mul, Real.norm_of_nonneg hq]
  rw [add_mul]
  have t := mul_le_mul_of_nonneg_right ha hq
  have v : 0 ≤ C*(2^n*q) := by positivity
  rcases hn.eq_or_lt with rfl|hl
  · rw [ite_eq_left rfl, ite_eq_left le_rfl]
    linarith [(h le_rfl).2, h2 le_rfl]
  rw [ite_eq_right (ne_of_gt hl), ite_eq_right (not_le_of_gt hl)]
  linarith [h2 hl.le, show 0 ≤ B*q by positivity]

theorem weighted {ι : Type} (I : Finset ι) (P : Finset ℕ) (bad : ι → ℕ → Prop) (k : ℕ) (hk : 0 < k)
    (f : ι → ℝ) (A B C D : ℝ) (ha : |A| ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (r : ℕ → ℝ) (hr : ∀ p ∈ P, 0 ≤ r p)
    (h : ∀ s ∈ tiny P k, let J := I.filter fun i => ∀ p ∈ s, bad i p
      |(∑ i ∈ J, f i) - A*(∏ p ∈ s, r p)| ≤ C*(∏ p ∈ s, r p)+D ∧ (∑ i ∈ J, |f i|) ≤ B*(∏ p ∈ s, r p)+D) :
    |(∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), f i) - A * (∏ p ∈ P, (1-r p))| ≤
      (C+2*B/2^k)*(∏ p ∈ P, (1+2*r p)) + (tiny P k).card*D := by
  have _ := hd
  simp only [← Real.norm_eq_abs] at ha h ⊢
  let J := fun s : Finset ℕ => I.filter fun i => ∀ p ∈ s, bad i p
  have hD : A * (∏ p ∈ P, (1-r p)) = ∑ s ∈ P.powerset, (-1)^s.card * (A*(∏ p ∈ s, r p)) := by
    simp only [sub_eq_add_neg, prod_one_add, prod_neg, mul_sum]
    apply sum_congr rfl
    intros
    ring
  have hT : (∏ p ∈ P, (1+2*r p)) = ∑ s ∈ P.powerset, 2^s.card*(∏ p ∈ s, r p) := by
    simp only [prod_one_add, prod_mul_distrib, prod_const]
  have hK : (tiny P k).card*D = ∑ s ∈ P.powerset, if s.card ≤ k then D else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  rw [hD,hT,hK]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ s ∈ P.powerset,
    sg k s.card * ∑ i ∈ J s, f i) _).trans ?_
  rw [norm_sub_rev, ← sum_sub_distrib]
  refine (add_le_add (paired I P bad k hk f) (norm_sum_le _ _)).trans ?_
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun s hs => majorize _ _ _ A _ _ B C D
    (prod_nonneg fun p hp => hr p (mem_powerset.mp hs hp)) ha hc
    (fun hsk => h s (mem_filter.mpr ⟨hs,hsk⟩))

end EngineA
