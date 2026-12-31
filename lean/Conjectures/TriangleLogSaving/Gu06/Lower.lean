import Conjectures.TriangleLogSaving.Gu06.Masks
import Conjectures.TriangleLogSaving.Gu06.Mert
import Conjectures.TriangleLogSaving.Gu06.Trunc
import Conjectures.TriangleLogSaving.Gu06.Scales

open Finset Filter
open scoped Classical
namespace RoughH

private theorem absorb (n m A B W P Q Y K : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ A)
    (hk : 0 < K) (hy : 0 ≤ Y) (hn : n ≤ 128*m)
    (hP : 1 ≤ A*P) (hQ : Q ≤ B) (hk' : 8*A*B ≤ K) (hy' : 2048*A*Y ≤ n)
    (ht : m*P ≤ W + 2*m*Q/K + 2*Y) : n ≤ 512*A*W := by
  have e : A*(2*m*Q/K) ≤ m/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hk' hm,
      mul_le_mul_of_nonneg_left hQ (mul_nonneg ha hm)]
  linarith only [e, hn, hy', mul_le_mul_of_nonneg_left ht ha,
    mul_le_mul_of_nonneg_left hP hm, mul_nonneg ha hy]

private theorem products (C t : ℝ) (hC : 1 ≤ C) (ht : 1 ≤ t) (y r : ℕ)
    (hy : 2 ≤ y) (hr : r ≤ 3) (hl : Real.log y ≤ t^20) :
    C*(Real.log y)^r ≤ C*t^(20*r) ∧ C*(Real.log y)^(2*r) ≤ C*t^120 ∧
    8*(C*t^(20*r))*(C*t^120) ≤ 8*C^2*t^180 ∧ C*t^(20*r) ≤ C*t^60 := by
  have h0 : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hc : 0 ≤ C := by linarith
  have aux (j : ℕ) : C*(Real.log y)^j ≤ C*t^(20*j) := by
    rw [pow_mul]
    gcongr
  refine ⟨aux r, (aux (2*r)).trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hc
  · calc
      _ = 8*C^2*t^(20*r+120) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hc

theorem windowLower : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t^24 = Real.log n →
    ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ D : Finset ℤ, D.card ≤ r → apt D →
    (∀ x : ℕ, n ≤ 4*x → 32*x ≤ 9*n → ∀ a ∈ D, ((x:ℤ)+a).natAbs ≠ 1) →
    (n:ℝ) ≤ C * t^(20*r) * (windowH n (t^20) D).card := by
  obtain ⟨C,hC,hM⟩ := mertens
  refine ⟨512*C, by linarith, ?_⟩
  filter_upwards [scales C hC, eventually_ge_atTop 1024] with n hn hn'
  intro t ht he r hr hr' D hd hap hav
  obtain ⟨y,k,hy,hk,hex,hl,hK,hY⟩ := hn t ht he
  obtain ⟨G,hG,hm⟩ := masks n D hap r hd
  let μ (p : ℕ) : ℝ := ((G p).card:ℝ) / p
  have hμ (p : ℕ) (hp : p ∈ y.primesLE) :
      0 ≤ μ p ∧ μ p*p ≤ r ∧ μ p*p ≤ (p:ℝ)-1 := by
    have pp := Nat.prime_of_mem_primesLE hp
    obtain ⟨_,h1,h2⟩ := hG p pp
    unfold μ
    rw [div_mul_cancel₀ _ (by exact_mod_cast pp.ne_zero)]
    exact ⟨by positivity, by exact_mod_cast h1, le_sub_iff_add_le.mpr (by exact_mod_cast h2)⟩
  obtain ⟨hP,hQ⟩ := hM y hy r hr hr' μ hμ
  let bad (i p : ℕ) := ∃ b ∈ G p, (p:ℤ) ∣ (i:ℤ)+b
  have tr := truncated y k (n/64) hy hk μ (fun p hp => (hμ p hp).1) bad
    (fun s hs => crtCount s (fun p hp => Nat.prime_of_mem_primesLE (hs hp)) G
      (fun p hp => (hG p (Nat.prime_of_mem_primesLE (hs hp))).1) _)
  have hw := deliver n y hn' (t^20) hex D hav G hm
  obtain ⟨hp,hq,hk₀,hy₀⟩ := products C t hC ht y r hy hr' hl
  have pos : 0 ≤ ∏ p ∈ y.primesLE, (1-μ p) := by
    refine prod_nonneg fun p h => sub_nonneg.mpr ?_
    have hp' := Nat.prime_of_mem_primesLE h
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by exact_mod_cast hp'.pos)
    linarith [(hμ p h).2.2]
  rw [mul_assoc 512 C]
  refine absorb _ ((n/64:ℕ):ℝ) _ (C*t^120) _ _ _ ((y:ℝ)^(2*k)) ((2:ℝ)^k)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (show n ≤ 128*(n/64) by omega))
    (hP.trans (mul_le_mul_of_nonneg_right hp pos)) (hQ.trans hq) (hk₀.trans hK) ?_
    (tr.trans (add_le_add_left (add_le_add_left (by exact_mod_cast hw) _) _))
  rw [mul_assoc 2048 C] at hY
  exact le_trans (by gcongr) hY

end RoughH
