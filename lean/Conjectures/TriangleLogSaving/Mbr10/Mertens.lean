import Conjectures.TriangleLogSaving.Mbr10.Product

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

theorem inj_sum_le {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β) (hf : Set.InjOn f s) (hmem : ∀ a ∈ s, f a ∈ t)
    {v : α → ℝ} {w : β → ℝ} (he : ∀ a ∈ s, v a ≤ w (f a))
    (hw : ∀ b ∈ t, 0 ≤ w b) : (∑ a ∈ s, v a) ≤ ∑ b ∈ t, w b := by
  classical
  apply (sum_le_sum he).trans
  rw [←sum_image hf]
  apply sum_le_sum_of_subset_of_nonneg _ fun b hb _ => hw b hb
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact hmem _ ha

theorem upper_floor {N : ℕ} (_hN : 1 ≤ N) :
    (∑ d ∈ Icc 1 N, Λ d * ((N/d:ℕ):ℝ)) ≤ N*log N := by
  let b (n d : ℕ) := if d ∣ n then Λ d else 0
  have hn (n d : ℕ) : 0 ≤ b n d := by
    unfold b
    split
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hd (d : ℕ) (h : d ∈ Icc 1 N) :
      Λ d * ((N/d:ℕ):ℝ) ≤ ∑ n ∈ Icc 1 N, b n d := by
    have hp : 0 < d := (mem_Icc.mp h).1
    have he : Λ d * ((N/d:ℕ):ℝ) = ∑ _k ∈ Icc 1 (N/d), Λ d := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel_right,mul_comm]
    rw [he]
    apply inj_sum_le (fun k => k*d)
    · exact fun _ _ _ _ he => mul_right_cancel₀ hp.ne' he
    · intro k hk
      obtain ⟨a,c⟩ := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨Nat.mul_pos a hp,(Nat.le_div_iff_mul_le hp).mp c⟩
    · intro k hk
      exact le_of_eq (by simp [b])
    · exact fun n _ => hn n d
  apply (sum_le_sum hd).trans
  rw [sum_comm]
  have hcard : ((Icc 1 N).card:ℝ) = N := by simp [Nat.card_Icc]
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, log N := by
      apply sum_le_sum
      intro n hn'
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn'
      apply le_trans _ (log_le_log (by exact_mod_cast ha : (0:ℝ) < n)
        (by exact_mod_cast hb : (n:ℝ) ≤ N))
      rw [←ArithmeticFunction.vonMangoldt_sum]
      unfold b
      rw [←sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro d hd'
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd').2, by omega⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul,hcard]

theorem log_mass {N : ℕ} (hn : 0 < N) :
    (∑ d ∈ Icc 1 N, Λ d / d) ≤ log N + 14 := by
  have hp : (0:ℝ) < N := by positivity
  have hu : (∑ d ∈ Icc 1 N, Λ d) ≤ 14*N := by
    have hs : Icc 1 N ⊆ range (N+1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hi).2)
    apply (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
    apply (Chebyshev.sum_range_vonMangoldt_le (N+1)).trans
    push_cast
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  have ha (d : ℕ) (hd : d ∈ Icc 1 N) :
      (N:ℝ) * (Λ d / d) ≤ Λ d * (↑(N/d:ℕ):ℝ) + Λ d := by
    have hpos : 0 < d := (mem_Icc.mp hd).1
    have hh : (N:ℝ) < ((N/d:ℕ):ℝ) * d + d := by exact_mod_cast
      (Nat.lt_div_mul_add (a:=N) hpos)
    have h := mul_le_mul_of_nonneg_left hh.le (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
    linarith
  apply (sum_le_sum ha).trans
  rw [sum_add_distrib]
  linarith [upper_floor hn]

def below (i j : ℕ) := if j ∣ i then Λ (i/j) else 0
def above (i j : ℕ) := if j ∣ i then Λ (i/j) / ((i/j:ℕ):ℝ) else 0

theorem below_sum {i : ℕ} (hi : 0 < i) (K : ℕ) :
    (∑ j ∈ grid K, below i j) ≤ log i := by
  unfold below
  rw [←sum_filter,←ArithmeticFunction.vonMangoldt_sum]
  apply inj_sum_le (fun j => i/j)
  · intro j hj k hk he
    have h1 := Nat.div_mul_cancel (mem_filter.mp hj).2
    have h2 := Nat.div_mul_cancel (mem_filter.mp hk).2
    dsimp only at he
    rw [←he] at h2
    have hp : i/j ≠ 0 := fun hz => by rw [hz,zero_mul] at h1; omega
    exact mul_left_cancel₀ hp (h1.trans h2.symm)
  · intro j hj
    exact Nat.mem_divisors.mpr ⟨⟨j,(Nat.div_mul_cancel (mem_filter.mp hj).2).symm⟩,hi.ne'⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem above_sum {K j : ℕ} (hj : j ∈ grid K) :
    (∑ i ∈ grid K, above i j) ≤ log K - log j + 14 := by
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  have hp : 0 < j := by omega
  have hd := Nat.div_pos b hp
  have hq : log (↑(K/j:ℕ):ℝ) ≤ log K - log j := by
    rw [←log_div (by exact_mod_cast (show K ≠ 0 by omega))
      (by exact_mod_cast hp.ne')]
    apply log_le_log (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < (j:ℝ))]
    exact_mod_cast Nat.div_mul_le_self K j
  apply le_trans _ ((log_mass hd).trans (add_le_add_left hq 14))
  unfold above
  rw [←sum_filter]
  apply inj_sum_le (fun i => i/j)
  · intro i hi k hk he
    have h1 := Nat.div_mul_cancel (mem_filter.mp hi).2
    have h2 := Nat.div_mul_cancel (mem_filter.mp hk).2
    dsimp only at he
    rw [←he] at h2
    exact h1.symm.trans h2
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h2) hp,Nat.div_le_div_right h4⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

end MBR
end
