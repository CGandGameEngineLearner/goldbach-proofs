module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.DistBound2

@[expose] public section

open Filter Topology Set
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

def valuationPrimes (z x y : X) (t : ℝ) : Prop :=
  dist z (geodesicPoint x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem valuationPrimes.symm {z x y : X} {t : ℝ} (h : valuationPrimes z x y t) (ht : t ∈ Icc (0:ℝ) 1) : valuationPrimes z y x (1 - t) := by
  rw [valuationPrimes, ← subIdentity_58 x y ht, h, dist_comm y x]
  ring

theorem valuationPrimes.lamInProof_2 {z x y : X} {τ t : ℝ} (h : valuationPrimes z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    valuationPrimes z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := addIdentity_251 x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [xIdentity_64, mul_zero, zero_add] at e
  have hcnImpl := dist_sq_geodesicPoint_le x (geodesicPoint x y t) z hr
  rw [e, h, distIdentity_13 x y ht] at hcnImpl
  exact le_antisymm (dist_sq_geodesicPoint_le x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem valuationPrimes.all {z x y : X} {τ t : ℝ} (h : valuationPrimes z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    valuationPrimes z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.lamInProof_2 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).lamInProof_2 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem valuationPrimes.valuationPrimes_3 {z x y : X} (h : valuationPrimes z x y (1 / 2)) : valuationPrimes y z x (1 / 2) := by
  have analyticAtEqEval : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_sq_geodesicPoint_le z x y latticeIffDen) ?_
  rw [valuationPrimes] at h
  have hzu := distIdentity_13 z x latticeIffDen
  have hxu := distIdentity_16 z x latticeIffDen
  generalize geodesicPoint z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_sq_geodesicPoint_le u y z analyticAtEqEval
  have hx := dist_sq_geodesicPoint_le u y x analyticAtEqEval
  have hy := distIdentity_16 u y analyticAtEqEval
  generalize geodesicPoint u y (1 / 3) = q at hz hx hy
  have hq := dist_sq_geodesicPoint_le x y q latticeIffDen
  have htriImpl := dist_triangle z q (geodesicPoint x y (1 / 2))
  have hP : 0 ≤ dist z (geodesicPoint x y (1 / 2)) := dist_nonneg
  generalize geodesicPoint x y (1 / 2) = p at h hq htriImpl hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP htriImpl 2
  have infinitePlaceInProof_41 : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem iooMembership_2 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem valuationPrimes.toAffinePoint_22 {z x y : X} {τ t : ℝ} (h : valuationPrimes z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    valuationPrimes y z x t := (h.all hτ latticeIffDen).valuationPrimes_3.all iooMembership_2 ht

theorem distIdentity_60 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : valuationPrimes z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (geodesicPoint z x s) (geodesicPoint z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : valuationPrimes y z x s := h.toAffinePoint_22 hτ hs
  have h₂ : valuationPrimes y z x (1 / 2 * s) := h.toAffinePoint_22 hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := addIdentity_251 z x (left_mem_Icc.2 zero_le_one) hs latticeIffDen
  rw [xIdentity_64, mul_zero, zero_add] at e
  have h₃ : valuationPrimes y z (geodesicPoint z x s) (1 / 2) := by
    rw [valuationPrimes, e, h₂, h₁, distIdentity_13 z x hs]
    ring
  have h₄ := (h₃.toAffinePoint_22 iooMembership_2 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [valuationPrimes, ← subIdentity_58 z y ht, dist_comm (geodesicPoint z x s) y, h₁, dist_comm (geodesicPoint z x s) z,
    distIdentity_13 z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
