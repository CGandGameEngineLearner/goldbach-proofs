import Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeftExceptional
import Conjectures.Goldbach.SurplusAffineIdentity.LocalRealLeftWeight

noncomputable section
open Finset Filter
open scoped Classical
namespace SAXILL

variable {N x : ℕ} {c V a ε : ℝ}

private lemma PBnn (N x : ℕ) (c : ℝ) : 0 ≤ (P+B N c) x := by
  rw [Pi.add_apply,P,B]
  split_ifs <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma error_prime (hn : 4 ≤ N) (hv : 0 < V) (ha : 0 < a)
    (hl : (N:ℝ)^(1-a) ≤ lo N) (hx : x ∈ X N) (hgood : x ∉ rpBad N) :
    |T N V x - P x| ≤ a * (P+B N c) x := by
  obtain ⟨hx',_,hlo,_⟩ := mem_filter.mp hx
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx'
  have hxN : x ≤ N := by omega
  rw [TU hn hv hx1]
  by_cases hp : x.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (hn0 hn) _) (hl.trans hlo)
    rw [Real.log_rpow (hn0 hn)] at hh
    have hu := Real.log_le_log (show (0:ℝ) < x by positivity) (Nat.cast_le.mpr hxN)
    have lower : 1-a ≤ Real.log x/L N := (le_div_iff₀ (hl0 hn)).mpr hh
    have upper : Real.log x/L N ≤ 1 := (div_le_one (hl0 hn)).mpr hu
    rw [Pi.add_apply,P,ite_eq_left hp]
    have hb : 0 ≤ B N c x := by unfold B; split_ifs <;> norm_num
    exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |Real.log x/L N - 1| ≤ a).trans
      (le_mul_of_one_le_right ha.le (by linarith))
  · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun h => hp (rpPrime hxN hgood h))
    have hp0 : P x = 0 := ite_eq_right hp
    rw [hz,zero_div,hp0,sub_zero,abs_zero]
    exact mul_nonneg ha.le (PBnn _ _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma point_bound (hn : 4 ≤ N) (hc : c ≤ 1/2) (he : ε < 1/1000)
    (ha : 0 < a) (hl : (N:ℝ)^(1-a) ≤ lo N) {D : ℝ} (hD : 0 < D)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^((1:ℝ)/12))
    (hx : x ∈ X N) :
    |(T N (Z N ε) x - P x) * S N (Z N ε) (C N c) (N-x)| ≤
      a * ((P+B N c) x * major N c (Z N ε) (N-x)) +
      (if x ∈ exceptional N then 5 * (D*(N:ℝ)^((1:ℝ)/12)) else 0) := by
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp (mem_filter.mp hx).1
  have hxN : x ≤ N := by omega
  have hy : 1 ≤ N-x := by omega
  have hyN : N-x ≤ N := Nat.sub_le _ _
  rw [abs_mul]
  by_cases hexc : x ∈ exceptional N
  · rw [ite_eq_left hexc]
    apply le_add_of_nonneg_of_le (mul_nonneg ha.le
      (mul_nonneg (PBnn _ _ _) (major_nn hn hc _ _)))
    have ht := TU_bound hn (hz0 hn ε) hx1 hxN
    have hs := S_bound hn hc he hy hyN
    refine (mul_le_mul ht hs (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left ((hτ _ hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hyN) (by norm_num)) hD.le))
      (by norm_num)
  · rw [ite_eq_right hexc,add_zero,← mul_assoc]
    have hxb : x ∉ rpBad N := fun h => hexc (mem_union_left _ h)
    have hyb : N-x ∉ rpBad N := fun h => hexc (mem_union_right _
      (mem_image.mpr ⟨N-x,h,Nat.sub_sub_self hxN⟩))
    have hs := S_major hn hc (hz0 hn ε) hy hyN (by
      intro r hr
      obtain ⟨hp,h3,_⟩ := mem_filter.mp hr
      exact rpSimple hn hy hyN hyb (Nat.mem_primeFactors.mp hp).1 h3)
    exact mul_le_mul (error_prime hn (hz0 hn ε) ha hl hx hxb) hs
      (abs_nonneg _) (mul_nonneg ha.le (PBnn _ _ _))

end SAXILL
