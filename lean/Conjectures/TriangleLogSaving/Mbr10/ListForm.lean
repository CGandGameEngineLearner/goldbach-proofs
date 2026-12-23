import Conjectures.TriangleLogSaving.Mbr10.Witness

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

variable {K : ℕ} {ι : Type}

def atIndex (U : Finset ι) (i : Fin U.card) : ι := (U.equivFin.symm i).val

theorem in_set (U : Finset ι) (i : Fin U.card) : atIndex U i ∈ U :=
  (U.equivFin.symm i).property

theorem sum_index {M : Type} [AddCommMonoid M] (U : Finset ι) (v : ι → M) :
    (∑ i : Fin U.card, v (atIndex U i)) = ∑ j ∈ U, v j := by
  rw [Finset.sum_subtype (p:=fun j => j ∈ U) U (fun _ => Iff.rfl) v]
  exact U.equivFin.symm.sum_comp (fun j => v j.val)

def listing (U : Finset ι) (z : ι → ℝ) := fun i => z (atIndex U i)

theorem listing_mult (U : Finset ι) (z : ι → ℝ) (y : ℝ) :
    (univ.filter fun i => listing U z i = y).card =
      (U.filter fun j => z j = y).card := by
  rw [card_filter,card_filter]
  exact sum_index U (fun j => if z j = y then 1 else 0)

theorem phase_one (k : ℕ) (y : ℝ) :
    GammaSketch.E (y*log k) = wave (log k) y := by
  rw [GammaSketch.E,wave,mul_comm Complex.I,mul_comm y]

theorem equal_waves (hk : 2 ≤ K) {U : Finset ι} {x z : ι → ℝ}
    (hm : (∑ i ∈ U, moment K (x i)) = ∑ i ∈ U, moment K (z i))
    (k : ℕ) (h : k ∈ Icc 2 (Nat.sqrt (K^2))) :
    (∑ i, GammaSketch.E (listing U x i*log k)) = ∑ i, GammaSketch.E (listing U z i*log k) := by
  rw [sq,Nat.sqrt_eq] at h
  let j : Freq K := ⟨k,h⟩
  unfold moment at hm
  rw [pairC_sum,pairC_sum] at hm
  have hh := pairC_inj hm j
  rw [←mul_sum,←mul_sum] at hh
  have hn : (((fracFreq j)⁻¹:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (fracFreq_range hk j).1.ne')
  simp only [phase_one,listing]
  rw [sum_index U (fun i => wave (log k) (x i)),sum_index U (fun i => wave (log k) (z i))]
  exact mul_left_cancel₀ hn hh

def gam (T : ℝ) {n : ℕ} (x : Fin n → ℝ) :=
  2 * (∑ i, ∑ j, GammaSketch.K (T^3) (x i) (x j)).re

theorem scaled_entry (K : ℕ) (y v : ℝ) :
    Kernel.entry (ht K) y v = (K:ℝ)^3 * (GammaSketch.K (ht K^3) y v).re := by
  rw [Kernel.entry,Kernel.raw_eq,sqrt_ht,←Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem gam_stat (K : ℕ) (U : Finset ι) (z : ι → ℝ) :
    (K:ℝ)^3 * gam (ht K) (listing U z) = 2 * stat U (ht K) z := by
  have h (i : Fin U.card) :
      (∑ j, GammaSketch.K (ht K^3) (listing U z i) (listing U z j)) =
        ∑ j ∈ U, GammaSketch.K (ht K^3) (listing U z i) (z j) :=
    sum_index U (fun j => GammaSketch.K (ht K^3) (listing U z i) (z j))
  rw [gam,stat]
  simp only [h]
  unfold listing
  rw [sum_index U (fun i => ∑ j ∈ U, GammaSketch.K (ht K^3) (z i) (z j))]
  simp only [scaled_entry,←mul_sum,Complex.re_sum]
  ring

theorem gam_bound (hk : 2 ≤ K) {U : Finset ι} {x z : ι → ℝ} {η : ℝ}
    (h : η/4 * target K ≤ |stat U (ht K) x - stat U (ht K) z|) :
    η/2 * log (ht K)^2 ≤ |gam (ht K) (listing U x) - gam (ht K) (listing U z)| := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  apply le_of_mul_le_mul_left _ (pow_pos hK 3)
  conv_rhs => lhs; rw [←abs_of_pos (pow_pos hK 3)]
  rw [←abs_mul,mul_sub,gam_stat,gam_stat,
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold target at h
  linarith


end MBR
end
