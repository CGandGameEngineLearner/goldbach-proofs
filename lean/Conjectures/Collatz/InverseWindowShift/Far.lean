import Conjectures.Collatz.InverseWindowShift.Cost

namespace IWIN
open Finset IRAD

private theorem geometric {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) (k : ℕ) :
    ∑ r ∈ Icc 1 k, x^r ≤ 2*x := by
  suffices h : (∑ r ∈ Icc 1 k, x^r) + 2*x^(k+1) ≤ 2*x by
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega),pow_succ _ (k+1)]
    linarith only [ih,mul_le_mul_of_nonneg_left ht (show 0 ≤ x^(k+1) by positivity)]

theorem outside {n m k y L : ℕ} (hk : 0 < k) (hm : m ≤ n) (hl : 4 ≤ L)
    (hc : k ≤ 3^(L*(L+1)/2)) (hn : 3^(L+4)*k ≤ m)
    (hlo : 3^k < y) (hhi : y < 2*3^k) (a : ℕ) :
    let l := min n (m+Nat.log 2 (3^k))
    ((win m a (pool n y)).card:ℝ) ≤ ((win m a (hits n m k y (3^k))).card:ℝ) +
      400 * (k:ℝ) * mass l k / l := by
  intro l
  let S := win m a (pool n y)
  let C := win m a (hits n m k y (3^k))
  have hlm : m ≤ l := le_min hm (Nat.le_add_right _ _)
  have hln : l ≤ n := min_le_left _ _
  have hh : 2^l ≤ 2^m * 3^k := calc
    _ ≤ 2^(m+Nat.log 2 (3^k)) := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have hb : l = n ∨ 2^m * 3^k < 2^(l+1) := by
    by_cases h : l = n
    · exact Or.inl h
    have he : l+1 = m+(Nat.log 2 (3^k)+1) := by unfold l at h ⊢;omega
    rw [he,pow_add]
    exact Or.inr (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _)
      (by positivity))
  let N := ∑ r ∈ Icc 1 k, (slice k l r S).card
  have hcard : S.card ≤ C.card + N :=
    (card_le_card (cover hln hh hlo hhi a)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hsum : (q k:ℝ)*(N:ℝ) ≤ 400*((k:ℝ)/l)*(l.choose k:ℝ) := by
    unfold N
    rw [Nat.cast_sum,mul_sum]
    refine (sum_le_sum (s:=Icc 1 k) fun r hr =>
      price hk hl hc (hn.trans hlm) hb (mem_Icc.mp hr).2 a).trans ?_
    rw [← sum_mul,← mul_sum]
    have h := geometric (x:=12*((k:ℝ)/l)) (by positivity)
      (by linarith only [(IEB.ratio_small hk hl (hn.trans hlm)).2]) k
    have h0 : 0 ≤ (k:ℝ)/l := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith only [h,h0]) (by positivity)
  have hq : (0:ℝ) < q k := by unfold q; positivity
  refine le_trans (show (S.card:ℝ) ≤ (C.card:ℝ)+N by exact_mod_cast hcard)
    (add_le_add_right ?_ _)
  apply (mul_le_mul_iff_right₀ hq).mp
  refine hsum.trans_eq ?_
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  field_simp
  <;> ring

end IWIN
