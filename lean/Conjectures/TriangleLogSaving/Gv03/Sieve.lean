import Conjectures.TriangleLogSaving.Gv03.CRT
import Conjectures.TriangleLogSaving.Gv03.Trunc
import Conjectures.TriangleLogSaving.Gv03.Mass
import Conjectures.TriangleLogSaving.Gv03.Scales

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

theorem tw_pos (z : ℕ) : 0 ≤ tw z := by
  unfold tw
  split
  next hp => exact Real.log_nonneg (by exact_mod_cast hp.pos)
  exact le_rfl

theorem sieve (k : ℕ) : ∀ᶠ n : ℕ in atTop, 1024 ≤ n → 2 ≤ tau n →
    ∃ E : ℝ, 0 ≤ E ∧ E * (12 * tau n)^k * (12 * tau n) * tau n ≤ n ∧
    ∀ (h a l u : ℕ) (S : Finset ℕ), (∃ j : ℕ, h = 2^j) → l ≤ u → u ≤ n →
      boundP n < l → S.card = k →
    |(∑ z ∈ (Ico l u).filter (good (oddP (boundP n)) h a S), tw z) -
        ((u-l : ℕ) : ℝ) * mulP (oddP (boundP n)) a S| ≤ E := by
  obtain ⟨C,hc,hap⟩ := crossP
  filter_upwards [scales C hc k] with n H hn ht
  obtain ⟨K,hK,hb⟩ := H
  have ht0 : 0 < tau n := by linarith
  refine ⟨_, by exact add_nonneg (by positivity) (by positivity), hb, ?_⟩
  intro h a l u S hh hu hv hy hs
  let bad (z p : ℕ) := ∃ b ∈ S, (z+a*h) % p = (b*h) % p
  let μ (p : ℕ) := ((res a S p).card : ℝ) / ((p:ℝ)-1)
  have h2 : 2 ≤ boundP n := Nat.le_floor (by
    push_cast; linarith [add_one_le_exp (tau n)])
  have hμ (p : ℕ) (hp : p ∈ oddP (boundP n)) : 0 ≤ μ p := by
    have hp' := (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2).two_le
    have : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast show 1 < p by omega)
    unfold μ
    positivity
  have e := truncated (boundP n) K h2 (Ico l u) bad tw μ tw_pos hμ (↑(u-l : ℕ))
    (C * tau n ^ 4 * Real.sqrt n) (by positivity) (by positivity) (by
      intro T hT hm
      have hl (p : ℕ) (hp : p ∈ T) := Nat.le_of_mem_primesLE (mem_erase.mp (hT hp)).2
      refine hap _ h a l u S T hn hh hu hv (fun p hp => ⟨Nat.prime_of_mem_primesLE
        (mem_erase.mp (hT hp)).2, (mem_erase.mp (hT hp)).1, (hl p hp).trans_lt hy⟩) ?_
      refine le_trans ?_ hK
      calc
        _ ≤ ∏ _p ∈ T, boundP n := prod_le_prod hl
        _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) hm)
  have eq : (Ico l u).filter (fun z => ∀ p ∈ oddP (boundP n), ¬bad z p) =
      (Ico l u).filter (good (oddP (boundP n)) h a S) := by
    ext z
    simp [bad,good]
  rw [eq] at e
  apply e.trans
  refine add_le_add_left ?_ _
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn' : ((u-l : ℕ):ℝ) ≤ n := by exact_mod_cast show u-l ≤ n by omega
  exact mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num))
    (inflate n k a S ht hs) (prod_nonneg fun p hp => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hμ p hp))) (by positivity)

end CellP
