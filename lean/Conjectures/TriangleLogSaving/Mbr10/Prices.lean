import Conjectures.TriangleLogSaving.Mbr10.Mertens

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

theorem common_prime {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (h : Λ (i*j) ≠ 0) :
    Λ (i*j) = log i.minFac ∧ ∃ a : ℕ, j = i.minFac^(a+1) := by
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  have hq := Nat.minFac_prime (n:=i) (by omega)
  have hd : i.minFac ∣ p^k := by
    rw [he]
    exact dvd_mul_of_dvd_left (Nat.minFac_dvd i) _
  have hqm := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  rw [hqm]
  constructor
  · rw [←he,ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp (show j ∣ p^k by rw [he]; simp)
    cases a with
    | zero => simp at ha; omega
    | succ a => exact ⟨a,ha⟩

def samePrice (i j : ℕ) := Λ (i*j)/(j:ℝ)

theorem same_sum {i : ℕ} (hi : 2 ≤ i) (K : ℕ) :
    (∑ j ∈ grid K, samePrice i j) ≤ 1 := by
  let p := i.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  let S := (grid K).filter fun j => Λ (i*j) ≠ 0
  have hs (j : ℕ) (hj : j ∈ S) : ∃ a : ℕ, j = p ^ (a+1) :=
    (common_prime hi (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2).2
  choose! f hf using hs
  have hinj : Set.InjOn f S := by
    intro j hj k hk he
    exact (hf j hj).trans (by rw [he,←hf k hk])
  have he : ∑ j ∈ grid K, samePrice i j = ∑ j ∈ S, samePrice i j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    have hz : Λ (i*j) = 0 := not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨hj,h⟩))
    rw [samePrice,hz,zero_div]
  let w (a : ℕ) := log p / p * ((p:ℝ)⁻¹)^a
  have hpos := Real.log_pos hp1
  have hw : (∑ j ∈ S, samePrice i j) = ∑ a ∈ S.image f, w a := by
    rw [sum_image hinj]
    apply sum_congr rfl
    intro j hj
    have hv : Λ (i*j) = log p :=
      (common_prime hi (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2).1
    unfold w
    rw [samePrice,hv,show (j:ℝ)=(p:ℝ)^(f j+1) by exact_mod_cast hf j hj,pow_succ,inv_pow]
    field_simp
  have ht := inv_lt_one_of_one_lt₀ hp1
  have hu : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hsum : Summable w := (summable_geometric_of_lt_one hu ht).mul_left _
  rw [he,hw]
  apply (hsum.sum_le_tsum _ (fun a _ => by dsimp [w]; positivity)).trans
  unfold w
  rw [tsum_mul_left,tsum_geometric_of_lt_one hu ht,←div_eq_mul_inv,
    div_le_iff₀ (by linarith : (0:ℝ) < 1 - (p:ℝ)⁻¹)]
  have hlog := Real.log_le_sub_one_of_pos hp0
  field_simp
  linarith

theorem below_pair (i j : ℕ) (u v : ℝ) :
    2*divPeak i j*(u*v) ≤ below i j*u^2 + above i j*v^2 := by
  unfold divPeak below above
  split
  · let q := i/j
    have he := mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n:=q))
      (sq_nonneg (u-v/sqrt q))
    rw [sub_sq,div_pow,sq_sqrt (by positivity)] at he
    change 2 * (Λ q / sqrt q) * (u*v) ≤ Λ q*u^2 + Λ q/q*v^2
    simp only [div_eq_mul_inv] at he ⊢
    linarith
  · simp

theorem product_pair {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (u v : ℝ) :
    2 * peak (i*j) * (u*v) ≤ samePrice i j * u^2 + samePrice j i * v^2 := by
  have he := mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n:=i*j))
    (sq_nonneg (u/sqrt j - v/sqrt i))
  rw [sub_sq,div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at he
  rw [peak,Nat.cast_mul,sqrt_mul (by positivity),samePrice,samePrice,mul_comm j i]
  simp only [div_eq_mul_inv,mul_inv_rev] at he ⊢
  linarith

theorem price_ratio (K : ℕ) (u : ℕ → ℝ) :
    2 * (∑ i ∈ grid K, ∑ j ∈ grid K, divPeak i j*(u i*u j)) ≤
      (log K + 14) * energy K u := by
  have h := sum_le_sum (s:=grid K) (fun i _ =>
    sum_le_sum (s:=grid K) (fun j _ => below_pair i j (u i) (u j)))
  simp only [mul_assoc (2:ℝ),sum_add_distrib,←mul_sum] at h
  apply h.trans
  rw [sum_comm (f:=fun i j => above i j * (u j)^2),←sum_add_distrib,energy,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_mul,←sum_mul,←add_mul]
  have hi' : 0 < i := by have := (mem_Icc.mp hi).1; omega
  exact mul_le_mul_of_nonneg_right (by linarith [below_sum hi' K,above_sum hi]) (sq_nonneg _)

theorem price_prod (K : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, peak (i*j)*(u i*u j)) ≤ energy K u := by
  have hp (i : ℕ) (hi : i ∈ grid K) : 0 < i := by have := (mem_Icc.mp hi).1; omega
  have h := sum_le_sum (s:=grid K) (fun i hi =>
    sum_le_sum (s:=grid K) (fun j hj => product_pair (hp i hi) (hp j hj) (u i) (u j)))
  simp only [mul_assoc (2:ℝ),sum_add_distrib,←mul_sum] at h
  rw [sum_comm (f:=fun i j => samePrice j i * (u j)^2)] at h
  have hs : (∑ i ∈ grid K, ∑ j ∈ grid K, samePrice i j * (u i)^2) ≤ energy K u := by
    apply sum_le_sum
    intro i hi
    rw [←sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (same_sum (mem_Icc.mp hi).1 K)
  linarith

end MBR
end
