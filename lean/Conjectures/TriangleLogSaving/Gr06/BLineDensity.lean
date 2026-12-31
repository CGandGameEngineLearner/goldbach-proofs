import Conjectures.TriangleLogSaving.Gr05.Bank

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 LineDensity with its original credits.
-- Uses our Gr05 cash normalization.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV
open Crown

namespace LineAux

def penalty := exp (∑' p : ℕ, 40000 * (1/(p:ℝ)^2))

private theorem point {p r : ℝ} {m : ℕ} (hp : 300 < p) (hm : m ≤ 130)
    (hr : r ≤ m/p) :
    1 ≤ exp (40000 * (1/p^2)) * (1-r) * (p/(p-1))^m := by
  have h : (m:ℝ) ≤ 130 := by exact_mod_cast hm
  have h0 : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have h2 : (m:ℝ)/p ≤ 1/2 := (div_le_iff₀ h0).mpr (by linarith)
  have h3 : 0 ≤ (m:ℝ)/p := by positivity
  have ht : 0 ≤ 1-((m:ℝ)/p)^2 := by nlinarith
  have hh : 1 + (m:ℝ)/p ≤ (p/(p-1))^m := by
    have hu := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/p by linarith [show (0:ℝ) ≤ 1/p by positivity]) m
    rw [← div_eq_mul_one_div] at hu
    refine hu.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    field_simp
    linarith
  calc
    _ ≤ (1 + 40000 * (1/p^2)) * (1-((m:ℝ)/p)^2) := by
      have hu : ((m:ℝ)/p)^2 ≤ 20000 * (1/p^2) := by
        rw [div_pow, ← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) m]) (by positivity)
      have hv : 1/2 ≤ 1-((m:ℝ)/p)^2 := by nlinarith
      linarith only [hu, mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 40000*(1/p^2) by positivity)]
    _ ≤ exp (40000 * (1/p^2)) * (1-((m:ℝ)/p)^2) :=
      mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp _) ht
    _ = exp (40000 * (1/p^2)) * (1-(m:ℝ)/p) * (1+(m:ℝ)/p) := by ring
    _ ≤ _ := by
      have hb : 0 ≤ 1-r := by linarith
      gcongr

theorem density {N m : ℕ} (P : Finset ℕ) (hp : P ⊆ (Y N).primesLE)
    (hb : ∀ p ∈ P, 300 < p) (hm : m ≤ 130) (r : ℕ → ℝ)
    (hr : ∀ p ∈ P, r p ≤ m/(p:ℝ)) :
    1 ≤ penalty * (∏ p ∈ P, (1-r p)) * cash N ^ m := by
  have hx : (∏ p ∈ P, exp (40000 * (1/(p:ℝ)^2))) ≤ penalty := by
    rw [← Real.exp_sum, penalty, Real.exp_le_exp]
    exact Summable.sum_le_tsum _ (fun i _ => by positivity)
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 40000)
  have hcash (p : ℕ) (h : p ∈ (Y N).primesLE) : 1 ≤ (p:ℝ)/(p-1) := by
    have h1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    rw [one_le_div (by linarith)]
    linarith
  have hcp : (∏ p ∈ P, (p:ℝ)/(p-1)) ≤ cash N :=
    prod_le_prod_of_subset_of_one_le₀ hp (fun p h => zero_le_one.trans (hcash p (hp h)))
      (fun p h _ => hcash p h)
  have hd : 0 ≤ ∏ p ∈ P, (1-r p) := by
    refine prod_nonneg fun p h => sub_nonneg.mpr ((hr p h).trans ?_)
    have : 300 < p := hb p h
    exact div_le_one_of_le₀ (by exact_mod_cast (show m ≤ p by omega)) (by positivity)
  have h0 : 0 ≤ ∏ p ∈ P, (p:ℝ)/(p-1) :=
    prod_nonneg fun p h => zero_le_one.trans (hcash p (hp h))
  have ht := one_le_prod₀ (s:=P) (fun p h => point
    (show 300 < (p:ℝ) by exact_mod_cast hb p h) hm (hr p h))
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow] at ht
  exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_right hx hd)
    (pow_le_pow_left₀ h0 hcp _) (by positivity) (mul_nonneg (exp_pos _).le hd))

end LineAux
end EngineV
