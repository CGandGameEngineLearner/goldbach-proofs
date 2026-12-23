import Conjectures.TriangleLogSaving.Mbr10.Approximate

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBarLog
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

open Rounding

theorem loss_aux {x L δ B N : ℝ} (hx : 1 ≤ x) (hL : 0 < L) (hd : 0 < δ)
    (hl : 1 ≤ δ*L) (hb : B ≤ δ^2*L) (hn : 0 ≤ N) (hN : N ≤ B*(x^2*L)) :
    2*(160*N*√N+20*(1+√N)*N+48*x*N) ≤ 496*δ*B*(x^3*L^2) := by
  have hx' : 0 < x := by linarith
  have hu : x ≤ δ*x*L := by linarith only [mul_le_mul_of_nonneg_left hl hx'.le]
  have hv : √N ≤ δ*x*L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,hN.trans ?_⟩
    apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^2*L)).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ 496*(δ*x*L)*N := by
      linarith only [mul_le_mul_of_nonneg_right hv hn,mul_le_mul_of_nonneg_right hu hn,
        mul_le_mul_of_nonneg_right hx hn]
    _ ≤ 496*(δ*x*L)*(B*(x^2*L)) := by gcongr
    _ = _ := by ring

theorem loss {B η : ℝ} (hb : 0 < B) (he : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∀ (ι : Type) (U : Finset ι),
    (U.card:ℝ) ≤ B*(ht K * log (ht K)) →
    2*(160*U.card*√(U.card:ℝ)+penalty U*U.card+48*K*(U.card:ℝ)) ≤ η/2 * target K := by
  let δ := η / (992*B)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : 496*δ*B = η/2 := by unfold δ;field_simp; ring
  have hh := tendsto_log_atTop.comp ht_tend
  filter_upwards [eventually_ge_atTop 2,hh.eventually (eventually_ge_atTop (1/δ)),
    hh.eventually (eventually_ge_atTop (B/δ^2))] with K hk hl hu
  intro ι U hn
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have h₁ : 1 ≤ δ*log (ht K) := (div_le_iff₀' hd).mp hl
  have h₂ : B ≤ δ^2*log (ht K) := (div_le_iff₀' (by positivity : 0 < δ^2)).mp hu
  rw [←hδ]
  exact loss_aux hk' (log_pos (ht_gt hk)) hd h₁ h₂ (Nat.cast_nonneg _) hn


end MBR
end
