import Conjectures.TriangleLogSaving.Mbr10.BlockLower

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR

abbrev Channels (n : ℕ) := Fin n × Bool

def blockMatrix {ι : Type} {n : ℕ} (A : Form ι) (b : Bool) (rows : Fin n → Finset ι)
    (scale : ℝ) (p q : Channels n) :=
  block A b (rows p.1) (rows q.1) p.2 q.2 / scale

def sizeSq {d : Type} [Fintype d] (A : d → d → ℝ) := ∑ i, ∑ j, A i j ^ 2

theorem channel_card (n : ℕ) : (Fintype.card (Channels n):ℝ) = 2*n := by
  simp [Channels,Fintype.card_prod,mul_comm]

theorem blockMatrix_sq {ι : Type} {n : ℕ} (A : Form ι) (b : Bool) (rows : Fin n → Finset ι)
    (scale : ℝ) : sizeSq (blockMatrix A b rows scale) =
    (∑ i, ∑ r, ∑ j : Bool, ∑ k : Bool, block A b (rows i) (rows r) j k ^ 2) / scale^2 := by
  simp only [sizeSq,blockMatrix,Fintype.sum_prod_type,div_pow,sum_div]
  exact sum_congr rfl fun _ _ => sum_comm

namespace Kernel
open Clusters
variable {ι : Type} {T a B : ℝ} {z : ι → ℝ} {x : ι → Act → ℝ} {D : Finset ι} {n : ℕ}

def gain (a B : ℝ) := gap a ^ 2 / 20 * num B

theorem gain_pos (ha : 0 < a) (ha' : a ≤ 1/1000) (hb : 0 < B) : 0 < gain a B :=
  mul_pos (by have := gap_pos ha ha'; positivity) (num_pos hb)

theorem lower_sq (ha : 0 < a) (ha' : a ≤ 1/1000) (ht : 2 ≤ T) (h : Aligned T a z x D)
    (g : Groups T B (width a) z D n) (b : Bool) :
    (n:ℝ)^2 * ((gap a * log T ^ 2)^2/10) ≤
      ∑ i, ∑ r, ∑ j : Bool, ∑ k : Bool,
        (block (matrix T x) b (g.rows i) (g.rows r) j k)^2 := by
  have hh := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun r _ => block_sq ha ha' ht h g i r b
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq (n:ℝ),mul_assoc] using hh

def scale (K : ℕ) := (K:ℝ) * log (ht K) ^ 2

theorem scale_pos {K : ℕ} (hK : 2 ≤ K) : 0 < scale K := by
  have hl := log_pos (ht_gt hK)
  have hk : 0 < K := by omega
  unfold scale
  positivity

theorem frobenius {K : ℕ} (ha : 0 < a) (ha' : a ≤ 1/1000)
    (hK : 2 ≤ K) (hT : 2 ≤ ht K) (h : Aligned (ht K) a z x D)
    (g : Groups (ht K) B (width a) z D n) (b : Bool) :
    gain a B * (Fintype.card (Channels n):ℝ) ≤
      sizeSq (blockMatrix (matrix (ht K) x) b g.rows (scale K)) := by
  rw [channel_card,blockMatrix_sq,le_div_iff₀ (pow_pos (scale_pos hK) 2)]
  apply le_trans _ (lower_sq ha ha' hT h g b)
  have hh := mul_le_mul_of_nonneg_right g.count
    (show 0 ≤ (n:ℝ) * ((gap a * log (ht K) ^ 2)^2/10) by positivity)
  unfold gain scale ht at *
  linarith

end Kernel
end MBR
end
