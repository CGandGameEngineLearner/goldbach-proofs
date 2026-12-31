import Conjectures.TriangleLogSaving.Gp01.Defs
import Main
import Conjectures.Goldbach.GrhProgressionError

-- Adapted from our private GV03 proof.
-- GRH by Levent Alpöge with Claude (Main), and the community proof GrhProgressionError.
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
namespace ConeM

private theorem ppBound (n t : ℕ) (ht : t ≤ n) (hn : 1 ≤ (n : ℝ)) (p : ℕ → Prop)
    [DecidablePred p] :
    |(∑ z ∈ (range (t+1)).filter p, vonMangoldt z) -
      ∑ z ∈ (range (t+1)).filter p, tw z| ≤ 2 * Real.sqrt n * Real.log n := by
  have he (z : ℕ) : vonMangoldt z - tw z =
      if ¬z.Prime then vonMangoldt z else 0 := by
    by_cases hz : z.Prime
    · simp [tw, hz, vonMangoldt_apply_prime hz]
    · simp [tw, hz]
  rw [← sum_sub_distrib]
  simp_rw [he]
  rw [← sum_filter, abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  have h := Chebyshev.psi_sub_theta_le hn
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  let T := (Ioc 0 n).filter (fun z => ¬z.Prime)
  have hz : 0 ∉ T := by simp [T]
  refine le_trans (b := ∑ z ∈ insert 0 T, vonMangoldt z) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro z h
    simp only [mem_filter, mem_range] at h
    simp only [T, mem_insert, mem_filter, mem_Ioc]
    exact or_iff_not_imp_left.mpr fun h0 => ⟨⟨by omega, by omega⟩, h.2⟩
  · rw [sum_insert hz, ArithmeticFunction.map_zero, zero_add]
    exact h

private theorem endpoint (n t : ℕ) (ht : t ≤ n) (hn : 1 ≤ (n : ℝ)) (p : ℕ → Prop)
    [DecidablePred p] :
    |(∑ z ∈ (range t).filter p, tw z) -
      ∑ z ∈ (range (t+1)).filter p, tw z| ≤ Real.log n := by
  rw [sum_filter, sum_filter, sum_range_succ, ← sub_sub, sub_self, zero_sub, abs_neg]
  by_cases hp : p t ∧ t.Prime
  · rw [ite_eq_left hp.1, tw, ite_eq_left hp.2, abs_of_nonneg]
    · exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast ht)
    · exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  · have : (if p t then tw t else 0) = 0 := by
      split
      · exact ite_eq_right (by tauto)
      · rfl
    rw [this, abs_zero]
    exact Real.log_nonneg hn

theorem progress : ∃ C : ℝ, 0 < C ∧ ∀ (n q a l u : ℕ), 1024 ≤ n → 0 < q → q ≤ n →
    a.Coprime q → l ≤ u → u ≤ n →
    |(∑ z ∈ (Ico l u).filter (fun z => z % q = a % q), tw z) -
        ((u-l : ℕ) : ℝ) / (Nat.totient q : ℝ)| ≤ C * tau n ^ 4 * Real.sqrt n := by
  obtain ⟨C, hC, H⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2 * (3 + 9 * C), by positivity, ?_⟩
  intro n q a l u hn hq hqn ha hlu hun
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hL : 1 ≤ Real.log n := by
    apply le_trans _ (Real.log_le_log (by norm_num) hn')
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hs := Real.one_le_sqrt.mpr hn1
  have hLL : Real.log n ≤ Real.log n ^ 2 := by nlinarith
  have hls : Real.log n ≤ Real.log n ^ 2 * Real.sqrt n :=
    hLL.trans (le_mul_of_one_le_right (sq_nonneg _) hs)
  let p (z : ℕ) := z % q = a % q
  have aux (t : ℕ) (ht : t ≤ n) :
      |(∑ z ∈ (range t).filter p, tw z) - (t : ℝ) / (Nat.totient q : ℝ)| ≤
        (3 + 9 * C) * Real.log n ^ 2 * Real.sqrt n := by
    have hB : 0 ≤ C * Real.sqrt n * (3 * Real.log n) ^ 2 := by positivity
    by_cases h : 2 ≤ t
    · have ht' : 2 ≤ (t : ℝ) := by exact_mod_cast h
      have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
      have hx : 1 ≤ 2 * (q : ℝ) * t := by
        calc
          _ ≤ 2 * (1 : ℝ) * 2 := by norm_num
          _ ≤ _ := by gcongr
      have hy : 2 * (q : ℝ) * t ≤ (n : ℝ)^3 := by
        rw [show (n : ℝ)^3 = n * (n : ℝ) * n by ring]
        gcongr
        · linarith
      have hz : Real.log (2 * (q : ℝ) * t) ≤ 3 * Real.log n := by
        simpa only [Real.log_pow, Nat.cast_ofNat] using
          Real.log_le_log (by linarith : 0 < 2 * (q : ℝ) * t) hy
      have hlog := Real.log_nonneg hx
      have hmain := (H q a t hq ha h).trans (show
          C * Real.sqrt t * (Real.log (2 * (q : ℝ) * t)) ^ 2 ≤
          C * Real.sqrt n * (3 * Real.log n) ^ 2 by gcongr)
      refine (abs_sub_le _ (∑ z ∈ (range (t+1)).filter p, tw z) _).trans ?_
      refine (add_le_add (endpoint n t ht hn1 p) (abs_sub_le _
        (∑ z ∈ (range (t+1)).filter p, vonMangoldt z) _)).trans ?_
      have hpp := ppBound n t ht hn1 p
      rw [abs_sub_comm] at hpp
      refine (add_le_add le_rfl (add_le_add hpp hmain)).trans ?_
      linarith [mul_le_mul_of_nonneg_right hLL (Real.sqrt_nonneg n)]
    · have hz : (∑ z ∈ (range t).filter p, tw z) = 0 := by
        apply sum_eq_zero
        intro z hz
        have hz' := mem_range.mp (mem_filter.mp hz).1
        exact ite_eq_right fun hp : z.Prime => by have := hp.two_le; omega
      rw [hz, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hφ : 1 ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
      refine (div_le_self (by positivity) hφ).trans ?_
      have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
      linarith
  have hτ : tau n ^ 4 = Real.log n ^ 2 := by
    rw [tau, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
  have hu := aux u hun
  have hl := aux l (hlu.trans hun)
  rw [sum_filter] at hu hl
  rw [hτ, sum_filter, sum_Ico_eq_sub _ hlu, Nat.cast_sub hlu, sub_div, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

end ConeM
