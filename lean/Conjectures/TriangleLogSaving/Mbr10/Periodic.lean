import Conjectures.TriangleLogSaving.Mbr10.Sieve

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

def grid (K : ℕ) := Icc 2 K
def energy (K : ℕ) (u : ℕ → ℝ) := ∑ k ∈ grid K, u k ^ 2

theorem energy_nn (K : ℕ) (u : ℕ → ℝ) : 0 ≤ energy K u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem grid_size (K : ℕ) : ((grid K).card:ℝ) ≤ K := by
  exact_mod_cast (show (grid K).card ≤ K by rw [grid,Nat.card_Icc]; omega)

theorem grid_range {K k : ℕ} (hk : k ∈ grid K) :
    2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ K := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem weighted_sparse {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ → ℕ → ℝ) (hs : (∑ i ∈ grid K, ∑ j ∈ grid K, s i j ^ 2) ≤
      (K:ℝ)^2 * δ^2) (u : ℕ → ℝ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, s i j * (u i * u j)) ≤
      K * δ * energy K u := by
  let D := grid K ×ˢ grid K
  have hi := sum_mul_sq_le_sq_mul_sq D (fun z => s z.1 z.2) (fun z => u z.1 * u z.2)
  dsimp only [D] at hi
  simp only [sum_product,mul_pow] at hi
  have h : (∑ i ∈ grid K, ∑ j ∈ grid K, (u i)^2 * (u j)^2) = energy K u ^ 2 := by
    rw [sq, energy, sum_mul]
    simp_rw [mul_sum]
  rw [h] at hi
  have he := energy_nn K u
  apply le_of_sq_le_sq _ (by positivity)
  exact hi.trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring))

theorem basic_energy (K : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, u i * u j) ≤ K * energy K u := by
  have h : (∑ i ∈ grid K, ∑ _j ∈ grid K, (1:ℝ)^2) ≤ (K:ℝ)^2 * 1^2 := by
    simp only [one_pow,mul_one,sum_const,nsmul_eq_mul]
    rw [←sq]
    gcongr
    exact_mod_cast grid_size K
  simpa only [one_mul,mul_one] using
    weighted_sparse (by norm_num : (0:ℝ) ≤ 1) (fun _ _ => 1) h u

namespace Sieve

theorem cast_inj {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K)
    (h : (i:ZMod K) = (j:ZMod K)) : i = j := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  obtain ⟨c,d⟩ := mem_Icc.mp hj
  have he := Nat.ModEq.sub_right (by omega : 1 ≤ i) (by omega : 1 ≤ j) h
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

def screen (m : ℕ) (r : ℤ) (i j : ℕ) := live r ((i:ZMod m),(j:ZMod m))

theorem screen_sq (m : ℕ) (r : ℤ) (i j : ℕ) : screen m r i j ^ 2 = screen m r i j := by
  unfold screen live
  split <;> norm_num

theorem screen_total {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (r : ℤ) :
    (∑ i ∈ grid (m*n), ∑ j ∈ grid (m*n), screen m r i j ^ 2) ≤
    score m r * (n:ℝ)^2 := by
  let D := grid (m*n) ×ˢ grid (m*n)
  let f (z : ℕ × ℕ) := splitPair h ((z.1:ZMod (m*n)),(z.2:ZMod (m*n)))
  let g (z : (ZMod m × ZMod m) × (ZMod n × ZMod n)) := live r z.1
  have hg : (∑ z, g z) = score m r * (n:ℝ)^2 := by
    rw [Fintype.sum_prod_type,score,sum_mul]
    apply sum_congr rfl
    intro a _
    simp [g,ZMod.card,sq,mul_comm]
  have hf (i j : ℕ) : screen m r i j ^ 2 = g (f (i,j)) := by
    rw [screen_sq]
    change live r _ = live r (((ZMod.chineseRemainder h) (i:ZMod (m*n))).1,
      ((ZMod.chineseRemainder h) (j:ZMod (m*n))).1)
    rw [map_natCast,map_natCast]
    rfl
  have hfi : Set.InjOn f D := by
    intro z hz w hw he
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨hi',hj'⟩ := mem_product.mp hw
    have he' := (splitPair h).injective he
    exact Prod.ext (cast_inj hi hi' (congrArg Prod.fst he'))
      (cast_inj hj hj' (congrArg Prod.snd he'))
  simp_rw [hf]
  rw [←hg]
  have he : (∑ z ∈ D.image f, g z) =
      ∑ i ∈ grid (m*n), ∑ j ∈ grid (m*n), g (f (i,j)) := by
    rw [sum_image hfi]
    exact sum_product _ _ _
  rw [←he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => live_nn _ _

theorem weighted_screen {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (r : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hs : score m r ≤ (m:ℝ)^2 * δ^2) (u : ℕ → ℝ) :
    (∑ i ∈ grid (m*n), ∑ j ∈ grid (m*n), screen m r i j * (u i * u j)) ≤
      ((m*n:ℕ):ℝ) * δ * energy (m*n) u := by
  apply weighted_sparse hδ.le
  exact (screen_total h r).trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq
    (by push_cast; ring))

theorem small_factor {m t : ℕ} (hm : 0 < m) (ht : ¬ t.Coprime m) :
    Λ t ≤ log m := by
  have hg : 2 ≤ t.gcd m := by
    rw [Nat.coprime_iff_gcd_eq_one] at ht
    have := Nat.gcd_pos_of_pos_right t hm
    omega
  rw [ArithmeticFunction.vonMangoldt_apply]
  split
  · exact log_le_log (by exact_mod_cast Nat.minFac_pos t)
      (by exact_mod_cast (Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_left t m)).trans (Nat.gcd_le_right t hm))
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))

end Sieve
end MBR
end
