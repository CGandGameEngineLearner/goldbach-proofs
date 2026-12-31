import Conjectures.TriangleLogSaving.Gv06.Base
import Conjectures.TriangleLogSaving.Gv06.Price

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

-- The correction extends our GW09 product estimate.
open Bulk CellP

private lemma corr (p : ℕ) (hp : 3 ≤ p) (u : ℝ)
    (hu : u*(p-1) ≤ 1) (hb : 1/4 ≤ 1-u) :
    1 ≤ ((1+(p:ℝ)⁻¹) * costCorr p^128)*(1-u) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hc : 1+128*((p:ℝ)⁻¹)^2 ≤ costCorr p^128 := by
    have c : 1 + ((p:ℝ)⁻¹)^2 ≤ costCorr p := by
      unfold costCorr
      rw [le_div_iff₀ (by nlinarith)]
      field_simp
      nlinarith
    have b := one_add_mul_le_pow (show -2 ≤ ((p:ℝ)⁻¹)^2 by nlinarith) 128
    norm_num only [Nat.cast_ofNat] at b
    exact b.trans (pow_le_pow_left₀ (by positivity) c _)
  have hx : u * p ≤ 2 := by linarith only [hu, hb]
  have h1 : u ≤ 2 * (p:ℝ)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hp0]; exact hx
  have h2 : u ≤ (p:ℝ)⁻¹ + u * (p:ℝ)⁻¹ := by
    rw [← one_add_mul, ← div_eq_mul_inv, le_div_iff₀ hp0]; linarith only [hu]
  calc
    1 ≤ (1+(p:ℝ)⁻¹+128*((p:ℝ)⁻¹)^2)*(1-u) := by
      nlinarith only [h2, mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hp0).le,
        mul_le_mul_of_nonneg_right hb (sq_nonneg ((p:ℝ)⁻¹)),sq_nonneg ((p:ℝ)⁻¹)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith only [hb])
      nlinarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+(p:ℝ)⁻¹ by positivity),
        show 0 ≤ ((p:ℝ)⁻¹)^3 by positivity]

theorem lowerDens : ∃ C : ℝ, 1 ≤ C ∧ ∀ n Q a b : ℕ, 2 ≤ tau n →
    1 ≤ C * tau n * dens n Q a b := by
  refine ⟨12 * 2^128, by norm_num, ?_⟩
  intro n Q a b ht
  let y := boundP n
  have hy : 2 ≤ y := Nat.le_floor (by push_cast;linarith [Real.add_one_le_exp (tau n)])
  have hl : Real.log y ≤ tau n := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast show 0 < y by omega)]
    exact Nat.floor_le (exp_pos _).le
  have hsub : oddP y ⊆ y.primesLE := erase_subset _ _
  have hc : (∏ p ∈ oddP y, costCorr p) ≤ 2 := by
    refine (prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_).trans (costCorr_le _ hy)
    · exact fun p hp => zero_le_one.trans (costCorr_one _ (Nat.prime_of_mem_primesLE (hsub hp)).two_le)
    · exact fun p hp _ => costCorr_one _ (Nat.prime_of_mem_primesLE hp).two_le
  have hc0 : 0 ≤ ∏ p ∈ oddP y, costCorr p := prod_nonneg fun p hp =>
    zero_le_one.trans (costCorr_one _ (Nat.prime_of_mem_primesLE (hsub hp)).two_le)
  have hs' : (∏ p ∈ oddP y, (1+(p:ℝ)⁻¹)) ≤ 12 * tau n := by
    refine (prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans ?_
    exact (costSquarefree _ hy).trans (by linarith)
  let f (p : ℕ) : ℝ := if p ∣ Q ∨ a % p = b % p then 0 else ((p:ℝ)-1)⁻¹
  have hloc (p : ℕ) (hp : p ∈ oddP y) : 0 ≤ 1-f p ∧
      1 ≤ ((1+(p:ℝ)⁻¹)*costCorr p^128)*(1-f p) := by
    have hn := mem_erase.mp hp
    have h3 : 3 ≤ p := by have := (Nat.prime_of_mem_primesLE hn.2).two_le; omega
    have h : (3:ℝ) ≤ p := by exact_mod_cast h3
    have hl : 0 < (p:ℝ)-1 := by linarith
    have hlo : 1/4 ≤ 1-f p := by
      unfold f
      split
      · norm_num
      rw [le_sub_comm, ← one_div, div_le_iff₀ hl]; linarith
    refine ⟨by linarith, corr _ h3 _ ?_ hlo⟩
    · unfold f; split
      · simp
      rw [inv_mul_cancel₀ hl.ne']
  have hm := one_le_prod₀ (s := oddP y) (fun p hp => (hloc p hp).2)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow] at hm
  have h0 : 0 ≤ dens n Q a b := prod_nonneg fun p hp => (hloc p hp).1
  have ht0 : 0 < tau n := by linarith
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ h0)
  apply le_trans (mul_le_mul hs' (pow_le_pow_left₀ hc0 hc 128) (by positivity) (by positivity))
  exact le_of_eq (by ring)

end PairG
