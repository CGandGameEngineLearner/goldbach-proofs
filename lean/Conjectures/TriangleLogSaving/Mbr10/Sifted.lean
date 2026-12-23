import Conjectures.TriangleLogSaving.Mbr10.Periodic
import Conjectures.TriangleLogSaving.Mbr19.Weights

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset MBar
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

def ht (K : ℕ) := (K:ℝ)^2

theorem ht_pos {K : ℕ} (hk : 0 < K) : 0 < ht K := by unfold ht; positivity

theorem ht_gt {K : ℕ} (hk : 2 ≤ K) : 1 < ht K := by
  have h : (2:ℝ) ≤ K := by exact_mod_cast hk
  unfold ht
  nlinarith

theorem ht_ge {K : ℕ} (hk : 1 ≤ K) : (K:ℝ) ≤ ht K := by
  have h : (1:ℝ) ≤ K := by exact_mod_cast hk
  unfold ht
  nlinarith

theorem ht_tend : Tendsto ht atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1] with K hK using ht_ge hK

def screened (K : ℕ) (δ : ℝ) :=
  ∃ m : ℕ, 0 < m ∧ log m ≤ δ * log (ht K) ∧
  ∀ (r : ℤ) (u : ℕ → ℝ),
    (∑ i ∈ grid K, ∑ j ∈ grid K, Sieve.screen m r i j * (u i * u j)) ≤
    K * δ * energy K u

theorem often_screened {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ K : ℕ in atTop, screened K δ := by
  obtain ⟨m,hm,h⟩ := Sieve.small_mod (by positivity : 0 < δ^2)
  have hm' := NeZero.pos m
  have htend := (Real.tendsto_log_atTop.comp ht_tend).eventually
    (eventually_ge_atTop (log m / δ))
  obtain ⟨s,hs⟩ := eventually_atTop.1 htend
  rw [frequently_atTop]
  intro t
  let n := (s+t)*m+1
  have hn : 0 < n := by unfold n; positivity
  have : NeZero n := ⟨hn.ne'⟩
  have hc : m.Coprime n := (Nat.coprime_mul_right_add_right m 1 (s+t)).mpr
    (Nat.coprime_one_right m)
  have hu : s+t ≤ m*n := by
    have h1 : s+t ≤ (s+t)*m := Nat.le_mul_of_pos_right _ hm'
    have h2 : n ≤ m*n := Nat.le_mul_of_pos_left _ hm'
    unfold n at *
    omega
  refine ⟨m*n,by omega,m,hm',?_,?_⟩
  · have hh : log m / δ ≤ log (ht (m*n)) := hs (m*n) (by omega)
    linarith [(div_le_iff₀ hδ).mp hh]
  · exact fun r u => Sieve.weighted_screen hc r hδ (h r) u

/-- The von Mangoldt weights at a shift are truncated only above the range
of the compact transform. -/
def truncVM (K i j : ℕ) (r : ℤ) :=
  min (Λ (atShift (i*j) r)) (2*log (ht K))

theorem truncVM_nn {K : ℕ} (hK : 2 ≤ K) (i j : ℕ) (r : ℤ) :
    0 ≤ truncVM K i j r :=
  le_min ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (by norm_num) (log_nonneg (ht_gt hK).le))

theorem truncVM_bound {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m) (i j : ℕ) (r : ℤ) :
    truncVM K i j r ≤ log m + 2 * log (ht K) * Sieve.screen m r i j := by
  have h0 : 0 ≤ log m := log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
  have h1 := log_pos (ht_gt hK)
  have h2 : 0 ≤ Sieve.screen m r i j := Sieve.live_nn _ _
  by_cases hh : 1 ≤ atShift (i*j) r
  · by_cases hc : (atShift (i*j) r).Coprime m
    · have ha := (ZMod.isUnit_iff_coprime _ _).mpr hc
      have hcast : (atShift (i*j) r : ZMod m) = (i:ZMod m)*j+r := by
        have he := congrArg (fun a : ℤ => (a:ZMod m)) (shift_eq hh)
        simpa using he
      rw [hcast] at ha
      rw [Sieve.screen,Sieve.live]
      simp only [ha,↓reduceIte,mul_one]
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans ((Sieve.small_factor hm hc).trans
        (le_add_of_nonneg_right (by positivity)))
  · have hz : atShift (i*j) r = 0 := by omega
    apply (min_le_left _ _).trans
    rw [hz,ArithmeticFunction.map_zero]
    positivity

theorem weighed_truncVM {K : ℕ} {δ : ℝ} (hK : 2 ≤ K) (h : screened K δ)
    (u : ℕ → ℝ) (hu : ∀ i ∈ grid K, 0 ≤ u i) (r : ℤ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, truncVM K i j r * (u i * u j)) ≤
    3 * δ * K * log (ht K) * energy K u := by
  obtain ⟨m,hm,hm',h⟩ := h
  have h0 := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m from hm))
  have h1 := log_pos (ht_gt hK)
  have he := energy_nn K u
  calc
    _ ≤ ∑ i ∈ grid K, ∑ j ∈ grid K,
        (log m * (u i * u j) + (2*log (ht K)) * (Sieve.screen m r i j * (u i * u j))) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_right (truncVM_bound hK hm i j r)
        (mul_nonneg (hu i hi) (hu j hj))).trans_eq (by ring)
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum]
      have hh := mul_le_mul_of_nonneg_left (basic_energy K u) h0
      simp only [←mul_sum] at hh
      have hs := mul_le_mul_of_nonneg_left (h r u) (show 0 ≤ 2 * log (ht K) by positivity)
      have ht := mul_le_mul_of_nonneg_right hm' (show 0 ≤ K * energy K u by positivity)
      linarith

end MBR
end
