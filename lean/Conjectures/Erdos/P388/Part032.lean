import Conjectures.Erdos.P388.Part014
import Conjectures.Erdos.P388.Part015
import Conjectures.Erdos.P388.Part016
import Conjectures.Erdos.P388.Part017
import Conjectures.Erdos.P388.Part028
import Conjectures.Erdos.P388.Part031

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.Endpoint
section FileEndpoint
section
noncomputable section

namespace Consecutive.Endpoint

open Finset Filter OAI.Problem337.Vaughan
open scoped ArithmeticFunction.vonMangoldt Real

variable {k U : ℕ} {H ξ : ℝ}

theorem rectangle (k U : ℕ) (ξ : ℝ) (a b : ℕ → ℂ) :
    (∑ d ∈ (hyperbola (16*k)).filter (fun d => U < d.1 ∧ U < d.2),
      a d.1 * b d.2 * window k ξ (d.1*d.2)) =
    ∑ d ∈ Ioc U (16*k), a d * ∑ i ∈ Ioc U (16*k), b i * window k ξ (d*i) := by
  let D := Ioc U (16*k)
  have he : (hyperbola (16*k)).filter (fun d => U < d.1 ∧ U < d.2) =
      (D ×ˢ D).filter (fun d => d.1*d.2 ≤ 16*k) := by
    ext ⟨d,i⟩
    simp only [mem_filter, mem_hyperbola, D, mem_product, mem_Ioc]
    have hd : 0 < i → d ≤ d*i := fun h => Nat.le_mul_of_pos_right _ h
    have hi : 0 < d → i ≤ d*i := fun h => Nat.le_mul_of_pos_left _ h
    omega
  rw [he, sum_filter, sum_product]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  dsimp only
  split_ifs with h
  · rw [mul_assoc]
  · simp [window,h]

theorem typeII (g : Good k U H ξ) :
    ‖∑ d ∈ (hyperbola (16*k)).filter (fun d => U < d.1 ∧ U < d.2),
      (typeIICoefficient U d.1 : ℂ) * (Λ d.2 : ℂ) * window k ξ (d.1*d.2)‖ ≤
      32*k/H := by
  let a : ℕ → ℂ := fun d => (typeIICoefficient U d : ℂ)
  let b : ℕ → ℂ := fun i => (Λ i:ℂ)
  rw [rectangle k U ξ a b]
  refine energy_bound g a b (window k ξ) ?_ ?_ (weight_kernel g)
  · intro d hd
    have h := mem_Ioc.mp hd
    rw [show a d = (typeIICoefficient U d : ℂ) by rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_typeIICoefficient_le_divisors_card U d).trans
      (g.htau d (mem_Ioc.mpr ⟨by omega,h.2⟩))
  · intro i hi
    rw [show b i = (Λ i:ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (log_envelope g (mem_Ioc.mp hi).2)

theorem weighted_estimate (g : Good k U H ξ) :
    ‖∑ n ∈ Ioc (4*k) (16*k), (Λ n:ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ / n)‖
        ≤ 69*k/H := by
  rw [← window_mangoldt]
  refine final_budget g (typeII g)
    (norm_vonMangoldt_sum_le (16*k) U U (window k ξ) (cost k H) (cost k H)
      (fun n _ => window_le k ξ n) ?_ ?_)
  · intro t ht R hR
    obtain ⟨ht, ht'⟩ := mem_Ioc.mp ht
    have h := (le_min_iff.mp ht').1
    exact window_typeI g ht (h.trans (Nat.le_mul_of_pos_right _ (ht.trans_le h))) R hR
  · intro t ht
    obtain ⟨ht, ht'⟩ := mem_Ioc.mp ht
    exact window_typeI g ht (le_min_iff.mp ht').1 _ le_rfl

theorem mangoldtLaw : MangoldtLaw := by
  intro C hC ε hε
  filter_upwards [ready integerLaw hC (69/ε)] with k hk
  intro ξ hξ hξ'
  obtain ⟨U,H,hH,g⟩ := hk
  have hg := g ξ hξ hξ'
  refine (weighted_estimate hg).trans ?_
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one hg.hH
  rw [div_le_iff₀ hh]
  have h := (div_le_iff₀ hε).mp hH
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)]

end Consecutive.Endpoint

end
end
end FileEndpoint

-- Runs.EndpointLow
section FileEndpointLow
section
namespace Consecutive.Endpoint

open Filter Real Consecutive.Ratio

theorem eventually_no_low {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y →
      log ↑(y+l) ≤ C*log k → a * P x k ≠ b * P y l :=
  Consecutive.Ratio.eventually_no_low mangoldtLaw ha hb C hC

end Consecutive.Endpoint
end
end FileEndpointLow

-- Runs.FinalEndpoint
section FileFinalEndpoint
section
namespace Consecutive.Final

open Ratio Filter

theorem polynomialExclusion {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PolynomialExclusion a b := Consecutive.Endpoint.eventually_no_low ha hb

theorem finite_power_range {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 ≤ C) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ C < l ∧ (x : ℝ) ≤ (k : ℝ)^C}.Finite := by
  let r := (↑(⌊C⌋₊+1) : ℝ)
  have h : C < r := by simpa [r] using Nat.lt_floor_add_one C
  have hr : 1 ≤ r := Nat.one_le_cast.mpr (Nat.succ_pos _)
  refine (finite_below_second_length ha hb (polynomialExclusion ha hb)
    r (r-C) hr (sub_pos.mpr h) (sub_le_self _ hC)).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hCl,hx⟩
  have hl' : ⌊C⌋₊ < l := (Nat.floor_lt hC).mpr hCl
  exact ⟨hk,hl,hxy,heq,Nat.cast_le.mpr hl',by simpa only [sub_sub_cancel] using hx⟩

theorem finite_erdos_388_below_four (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 4) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) ∧
      (m₁ : ℝ) ≤ (k₁ : ℝ)^(4-ε)}.Finite := by
  refine (finite_power_range (a:=1) (b:=1) zero_lt_one zero_lt_one (4-ε)
    (sub_nonneg.mpr hε')).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hx⟩
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
  exact ⟨by omega, by omega, hxy, congrArg (fun t : ℕ => 1*t) heq, by linarith, hx⟩

theorem erdos_388_general_of_divisor_estimates (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (fixed : FixedExclusion b) (moving : PairEstimate) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  erdos_388_general_of_laws a b ha hb fixed moving Endpoint.mangoldtLaw

theorem erdos_388_of_divisor_estimates (fixed : FixedExclusion 1) (moving : PairEstimate) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  erdos_388_of_laws fixed moving Endpoint.mangoldtLaw

end Consecutive.Final
end
end FileFinalEndpoint
