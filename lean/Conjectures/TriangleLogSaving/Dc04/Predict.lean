import Conjectures.TriangleLogSaving.Dc04.Grid
import Conjectures.TriangleLogSaving.Dc04.Principal

open Finset
open scoped Classical
noncomputable section
namespace DR

private theorem closeCut {T B m : ℕ} (h : Scale T B) (hm : m ≤ B) :
    ∃ i ≤ T^14, cut T B i ≤ m ∧ ((m-cut T B i:ℕ):ℝ)*(T:ℝ)^14 ≤ B := by
  have hs : 0 < step T B := Nat.succ_pos _
  have ht : 0 < T^14 := pow_pos h.pos _
  have hl : B < T^14 * step T B := by
    unfold step
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod B (T^14)
    have := Nat.mod_lt B ht
    omega
  refine ⟨m / step T B, ((Nat.div_lt_iff_lt_mul hs).mpr (hm.trans_lt hl)).le, ?_, ?_⟩
  · exact Nat.div_mul_le_self _ _
  · have hc : m - cut T B (m / step T B) ≤ B / T^14 := by
      have hd : cut T B (m / step T B) + m % step T B = m := Nat.div_add_mod' _ _
      have he := Nat.mod_lt m hs
      change m % step T B < B / T^14 + 1 at he
      omega
    exact_mod_cast (Nat.mul_le_mul_right (T^14) hc).trans (Nat.div_mul_le_self B _)

private theorem runTail {T M B n m a : ℕ} (h : Scale T B) (g : Scale T M) (hn : n < M)
    (ha : a ≤ m) (hm : m ≤ B) (hd : ((m-a:ℕ):ℝ)*(T:ℝ)^14 ≤ B) (p : ℕ) :
    |running n p m - running n p a| * (T:ℝ)^9 ≤ B := by
  unfold running
  rw [← sum_Ico_consecutive _ (Nat.zero_le a) ha, add_sub_cancel_left]
  have he : |∑ q ∈ Ico a m, wt q * wt (n-p*q)| ≤ ((m-a:ℕ):ℝ)*(T:ℝ)^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _q ∈ Ico a m, (T:ℝ)^2 := by
        apply sum_le_sum
        intro q hq
        rw [abs_mul, sq]
        exact mul_le_mul (wt_bound h ((mem_Ico.mp hq).2.le.trans hm))
          (wt_bound g ((Nat.sub_le _ _).trans hn.le)) (abs_nonneg _) (Nat.cast_nonneg T)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2+9 ≤ 14))
    (Nat.cast_nonneg _)).trans hd

private theorem runCut {T M B n a p : ℕ} (h : Scale T B) (hap : AP T B)
    (hn : n < M) (ha : a ≤ B) (hp : p.Prime) (hp' : T^400 < p) (hh : p*a ≤ n) :
    |running n p a - conv M (T^400) p 0 a n - a*series (T^400) n| *
      (T:ℝ)^9 ≤ B := by
  have he : running n p a - conv M (T^400) p 0 a n =
      ∑ q ∈ Ico 0 a, wt q * approx (T^400) (n-p*q) := by
    rw [running, conv, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q hq
    have hq' := (Nat.mul_le_mul_left p (mem_Ico.mp hq).2.le).trans hh
    rw [show n+M-p*q = n-p*q+M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : n-p*q < M), res]
    ring
  rw [he]
  have H := principal h hap p n 0 a hp hp' (Nat.zero_le _) ha hh
  rw [Nat.sub_zero] at H
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 9 ≤ 20))
    (abs_nonneg _)).trans H

private theorem runMain {T B n a : ℕ} {z : ℝ} (h : Scale T B) (hm : mild T n)
    (hz : 0 < z) (ha : a ≤ ⌈z⌉₊) (hb : ⌈z⌉₊ ≤ B)
    (hd : ((⌈z⌉₊-a:ℕ):ℝ)*(T:ℝ)^14 ≤ B) :
    |a*series (T^400) n - full n*z| * (T:ℝ)^9 ≤ 3*B := by
  have h1 : |a*series (T^400) n - a*full n| * (T:ℝ)^9 ≤ B := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, mul_assoc]
    have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 9 ≤ 10))
      (abs_nonneg _)).trans hm.1
    exact (mul_le_of_le_one_right (Nat.cast_nonneg a) hs).trans (by exact_mod_cast ha.trans hb)
  have h2 : |a*full n - full n*z| * (T:ℝ)^9 ≤ 2*B := by
    have hc : |(a:ℝ) - z| ≤ ((⌈z⌉₊-a:ℕ):ℝ)+1 := by
      rw [Nat.cast_sub ha, abs_le]
      have hh : (a:ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast ha
      constructor <;> linarith [Nat.le_ceil z, Nat.ceil_lt_add_one hz.le]
    rw [mul_comm (full n), ← sub_mul, abs_mul, abs_of_nonneg hm.2.1, mul_assoc]
    apply (mul_le_mul hc (mul_le_mul_of_nonneg_right hm.2.2 (pow_nonneg (Nat.cast_nonneg T) 9))
      (mul_nonneg hm.2.1 (by positivity)) (by positivity)).trans
    rw [← pow_add, show (5:ℕ)+9 = 14 by rfl, add_mul, one_mul]
    linarith only [hd, h.more (show 14 ≤ 10000 by decide)]
  apply (mul_le_mul_of_nonneg_right (abs_sub_le _ (a*full n) _) (by positivity)).trans
  rw [add_mul]
  linarith only [h1,h2]

theorem predict {T M P B n : ℕ} (ho : Okay T M P B) (hap : AP T B)
    (hn : n < M) (hm : mild T n) (hq : quiet T M P B n)
    (S : Finset ℕ) (hs : S ⊆ range P) (z : ℝ) (hz : 0 < z) (hb : ⌈z⌉₊ ≤ B)
    (hp : ∀ p ∈ S, p.Prime ∧ T^400 < p ∧ p*⌈z⌉₊ ≤ n) :
    (∑ p ∈ S, |running n p ⌈z⌉₊ - full n*z|) * (T:ℝ)^6 ≤ (P:ℝ)*B := by
  have h := ho.2.2.1
  obtain ⟨i,hi,ha,hd⟩ := closeCut h hb
  let a := cut T B i
  let C (p : ℕ) := conv M (T^400) p 0 a n
  let E (p : ℕ) := |running n p ⌈z⌉₊ - full n*z|
  have hpw (p : ℕ) (hps : p ∈ S) :
      E p * (T:ℝ)^9 ≤ |C p| * (T:ℝ)^9 + 5*B := by
    obtain ⟨hpr,hl,hpn⟩ := hp p hps
    have hc := runCut h hap hn (ha.trans hb) hpr hl ((Nat.mul_le_mul_left p ha).trans hpn)
    have ht := runTail h ho.1 hn ha hb hd p
    have he := runMain h hm hz ha hb hd
    have he' : E p ≤ |running n p ⌈z⌉₊ - running n p a| + |C p| +
        |running n p a - C p - a*series (T^400) n| + |a*series (T^400) n - full n*z| := by
      unfold E
      apply (abs_sub_le _ (running n p a) _).trans
      have hi' := abs_sub_le (running n p a) (running n p a - C p) (full n*z)
      rw [sub_sub_cancel] at hi'
      linarith only [hi', abs_sub_le (running n p a - C p) (a*series (T^400) n) (full n*z)]
    apply (mul_le_mul_of_nonneg_right he' (by positivity)).trans
    simp only [add_mul]
    change |running n p a - C p - a * series (T^400) n| * (T:ℝ)^9 ≤ B at hc
    linarith only [hc,ht,he]
  have hw : (∑ p ∈ S, |C p|) * (T:ℝ)^9 ≤ (P:ℝ)*B :=
    (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs
      (f := fun p => |C p|) (by intros; positivity)) (by positivity)).trans (hq i hi (ha.trans hb))
  have hh : (S.card:ℝ) ≤ P := by exact_mod_cast (card_le_card hs).trans_eq (card_range P)
  have hj : (∑ p ∈ S, E p) * (T:ℝ)^9 ≤ 6*((P:ℝ)*B) := by
    rw [sum_mul]
    apply (sum_le_sum hpw).trans
    rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    linarith only [hw, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg B)]
  have h6 : (6:ℝ) ≤ (T:ℝ)^3 :=
    (show (6:ℝ) ≤ T by linarith [h.huge]).trans (le_self_pow₀ h.one (by decide : 3 ≠ 0))
  apply (mul_le_mul_iff_left₀ (show 0 < (T:ℝ)^3 by linarith)).mp
  rw [mul_assoc, ← pow_add, mul_comm ((P:ℝ)*B)]
  exact hj.trans (mul_le_mul_of_nonneg_right h6 (by positivity))

end DR
