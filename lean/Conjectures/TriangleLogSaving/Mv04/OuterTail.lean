import Conjectures.TriangleLogSaving.Mv04.Base

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from TriangleLogSaving.Mv08.Arithmetic and Mv08.Conclusion.
open Finset Filter MvPairEight MvPairEight.Distribution MvPairEight.ModelTransfer Mv01Sum1
open scoped Classical
noncomputable section
namespace MVFour.Outer
private def piece (U h Y e y b j : ℕ) :=
  ∑ a ∈ U.divisors, if b*(j*a) ≤ h then mu (j*a) *
    (if Y < b*(j*a)*e ∧ b*(j*a)*e ∣ y then 1 else 0) else 0

private lemma piece_le (S : Finset ℕ) (h Y y : ℕ) {b e j : ℕ} (hu : 0 < base S)
    (hb : 0 < b) (he : 0 < e) (hj : 0 < j) (hc : j.Coprime (base S)) :
    |piece (base S) h Y e y b j| ≤
    if j ∣ y then dataTerm S (e*b) (Y/(j*e*b)) (h/(j*b)) (y/j) else 0 := by
  by_cases hy : j ∣ y
  · rw [ite_eq_left hy, dataTerm]
    have heq : piece (base S) h Y e y b j =
        mu j * ∑ a ∈ (Ioc (Y/(j*e*b)) (h/(j*b))).filter
          (fun a => a ∣ base S ∧ e*b*a ∣ y/j), mu a := by
      let t := (Ioc (Y/(j*e*b)) (h/(j*b))).filter
          (fun a => a ∣ base S ∧ e*b*a ∣ y/j)
      have hsub : t ⊆ (base S).divisors :=
        fun a ha => Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2.1,hu.ne'⟩
      have ht (a : ℕ) (ha : a ∈ (base S).divisors) : a ∈ t ↔
          b*(j*a) ≤ h ∧ Y < b*(j*a)*e ∧ b*(j*a)*e ∣ y := by
        simp only [t,mem_filter,mem_Ioc, Nat.dvd_of_mem_divisors ha,true_and,
          Nat.div_lt_iff_lt_mul (by positivity : 0 < j*e*b),
          Nat.le_div_iff_mul_le (by positivity : 0 < j*b), Nat.dvd_div_iff_mul_dvd hy]
        rw [show a*(j*e*b) = b*(j*a)*e by ring, show a*(j*b) = b*(j*a) by ring,
          show j*(e*b*a) = b*(j*a)*e by ring]
        tauto
      have hset : t = (base S).divisors.filter (· ∈ t) := by ext a; simp only [mem_filter]; exact ⟨fun h => ⟨hsub h,h⟩,And.right⟩
      change _ = mu j * ∑ a ∈ t, mu a
      rw [piece, mul_sum, hset, sum_filter]
      refine sum_congr rfl fun a ha => ?_
      simp only [ht a ha, mu_mul (hc.of_dvd_right (Nat.dvd_of_mem_divisors ha))]
      by_cases hle : b*(j*a) ≤ h <;> simp [hle, mul_ite]
    rw [heq, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mu_abs j)
  · rw [ite_eq_right hy]
    have hz : piece (base S) h Y e y b j = 0 := by
      apply sum_eq_zero
      intro a _
      have hn : ¬ b*(j*a)*e ∣ y := fun hd =>
        hy ((show j ∣ b*(j*a)*e by exact ⟨b*a*e, by ring⟩).trans hd)
      simp [hn]
    rw [hz,abs_zero]

theorem inner_le (S : Finset ℕ) (h Y y : ℕ) {e : ℕ} (hu : 0 < base S)
    (he : 0 < e) (hc : Nat.Coprime 2 (base S)) :
    |MvPairEight.inner h Y e y| ≤
      ∑ j ∈ Icc 1 2, if j ∣ y then ∑ b ∈ (Icc 1 h).filter ((2*base S).Coprime ·),
        dataTerm S (e*b) (Y/(j*e*b)) (h/(j*b)) (y/j) else 0 := by
  have heq : MvPairEight.inner h Y e y =
      ∑ b ∈ (Icc 1 h).filter ((2*base S).Coprime ·), mu b *
      (piece (base S) h Y e y b 1 + piece (base S) h Y e y b 2) := by
    let f := fun k : ℕ => if Y < k*e ∧ k*e ∣ y then (1:ℝ) else 0
    have hin : MvPairEight.inner h Y e y = ∑ k ∈ Icc 1 h, mu k * f k := by
      simp [MvPairEight.inner,f,sum_filter]
    rw [hin,mu_partition _ _ (Nat.mul_pos (by decide : 0 < 2) hu)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_filter, double_split hu hc]
    simp only [piece, f, one_mul]
  have dist (j : ℕ) (g : ℕ → ℝ) (t : Finset ℕ) :
      (if j ∣ y then ∑ b ∈ t, g b else 0) =
      ∑ b ∈ t, if j ∣ y then g b else 0 := by by_cases h' : j ∣ y <;> simp [h']
  rw [heq, show Icc (1:ℕ) 2 = {1,2} by decide, sum_pair (by decide : (1:ℕ) ≠ 2),
      dist 1, dist 2, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  have hbp := (mem_Icc.mp (mem_filter.mp hb).1).1
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_abs b)).trans ((abs_add_le _ _).trans ?_)
  exact add_le_add (piece_le S h Y y hu hbp he (by decide) (Nat.coprime_one_left _))
    (piece_le S h Y y hu hbp he (by decide) hc)

theorem tail_eq {n q : ℕ} (hq : 0 < q) :
    tail n q = ∑ e ∈ Icc 1 (U n), vm e * MvPairEight.inner (U n) (Y n) e q := by
  let h := U n
  let Y := Y n
  have step (y : ℕ) :
      (∑ m ∈ (Ioc Y (h^2)).filter (· ∣ y), F h m) =
      ∑ e ∈ Icc 1 h, vm e * MvPairEight.inner h Y e y := by
    unfold F MvPairEight.inner
    simp only [mul_sum]
    rw [sum_sigma',sum_sigma']
    apply sum_nbij' (fun x => ⟨x.1/x.2,x.2⟩) (fun x => ⟨x.2*x.1,x.2⟩)
    · intro x hx
      obtain ⟨hm,hk⟩ := mem_sigma.mp hx
      obtain ⟨hm,hmy⟩ := mem_filter.mp hm
      obtain ⟨hk,hkh,heh⟩ := mem_filter.mp hk
      have hk' := Nat.pos_of_mem_divisors hk
      have hd := Nat.dvd_of_mem_divisors hk
      have hm0 : 0 < x.1 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm0 hd) hk',heh⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hk',hkh⟩, ?_⟩⟩
      dsimp only
      rw [Nat.mul_div_cancel' hd]
      exact ⟨(mem_Ioc.mp hm).1,hmy⟩
    · intro x hx
      obtain ⟨he,hk⟩ := mem_sigma.mp hx
      obtain ⟨hk,hY,hy⟩ := mem_filter.mp hk
      obtain ⟨he,heh⟩ := mem_Icc.mp he
      obtain ⟨hk,hkh⟩ := mem_Icc.mp hk
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hY, ?_⟩,hy⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hk he).ne'⟩,hkh,?_⟩⟩
      · exact (Nat.mul_le_mul hkh heh).trans_eq (sq _).symm
      · exact (Nat.mul_div_cancel_left _ hk).le.trans heh
    · intro x hx
      simp only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1)]
    · intro x hx
      simp only [Nat.mul_div_cancel_left _ (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hx).2).1).1]
    · intro x _
      exact mul_comm _ _
  have heq : q.divisors.filter (fun m => Y < m ∧ m ≤ h^2) = (Ioc Y (h^2)).filter (· ∣ q) := by
    ext m
    simp only [mem_filter,Nat.mem_divisors,hq.ne',ne_eq,not_false_eq_true,true_and,mem_Ioc,and_comm]
  unfold tail
  rw [heq]
  exact step q

theorem qpos {n q : ℕ} (hq : q ∈ Qset n) : 0 < q :=
  by have := (mem_filter.mp hq).2.1; omega

theorem qodd {n q : ℕ} (hn : 4^12 ≤ n) (he : Even n) (hq : q ∈ Qset n) : ¬ Even q := by
  obtain ⟨hp,ht,heq,hpt,hpn,_⟩ := q_decomp hn hq
  have hp2 : (n-q).minFac ≠ 2 := by intro h; rw [h] at hpn; omega
  have ht2 : (n-q)/(n-q).minFac ≠ 2 := by
    intro h
    have := hp.two_le
    omega
  have ho := (hp.odd_of_ne_two hp2).mul (ht.odd_of_ne_two ht2)
  intro hev
  rw [← heq] at ho
  rw [Nat.even_iff] at he hev
  rw [Nat.odd_iff] at ho
  omega

theorem tail_datum {n q z : ℕ} (hn : 4^12 ≤ n) (he : Even n) (hq : q ∈ Qset n) :
    |tail n q| ≤ datum (oddPrimes z) (U n) (Y n) 1 q := by
  have ho := qodd hn he hq
  have hd : ¬ 2 ∣ q := by simpa only [even_iff_two_dvd] using ho
  have hs : tail n q = ∑ e ∈ estrip (U n) (Y n), vm e * MvPairEight.inner (U n) (Y n) e q := by
    rw [tail_eq (qpos hq)]
    symm
    refine sum_subset (filter_subset _ _) fun e he' hle => ?_
    have hz : (Icc 1 (U n)).filter (fun a => Y n < a*e ∧ a*e ∣ q) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro a ha
      obtain ⟨ha,hY,hq'⟩ := mem_filter.mp ha
      refine hle (mem_filter.mpr ⟨he',fun h => hd (((even_iff_two_dvd.mp h).trans
        (dvd_mul_left e a)).trans hq'),?_⟩)
      rw [mul_comm]
      exact hY.trans_le (Nat.mul_le_mul_right e (mem_Icc.mp ha).2)
    rw [MvPairEight.inner,hz,sum_empty,mul_zero]
  rw [hs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he' => ?_)
  have hv : 0 ≤ vm e := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_mul, abs_of_nonneg hv]
  refine mul_le_mul_of_nonneg_left ?_ hv
  have h := inner_le (oddPrimes z) (U n) (Y n) q (e:=e) (base_pos (oddPrimes_prime z))
    (mem_Icc.mp (mem_filter.mp he').1).1 (oddPrimes_coprime z)
  rw [show Icc (1:ℕ) 2 = {1,2} by decide, sum_pair (by decide : (1:ℕ) ≠ 2),
    ite_eq_left (one_dvd q), ite_eq_right hd, add_zero, Nat.div_one] at h
  exact h

end MVFour.Outer
