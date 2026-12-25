import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.P01bModGeoBasic

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pillar 4 of `p617` / `L-bsd-sha-star-grow-step-v1`: complete standalone proof
of `Conjectures.Bsd.ShaStarGrowV1.SgGrowthRigidProp` (`L-bsd-sg-growth-rigid-v1`).

Zero shadow definitions, zero custom options, zero placeholders, zero custom tactics.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Kirsz.lean (`dist_move`)
- OAI/NumberTheory/EllipticRank/Star/Growth/Rigid.lean (`transfer`, `rigid`)
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.GrowthRigid

open AffineMap Set Filter Topology
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaStarGrowV1
open Conjectures.Bsd.ShaStarGrowStepV1.ModGeo

variable {S E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (lineMap x y t) z ^ 2 =
      (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by
        simp [lineMap_apply]; abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring

private lemma transfer (hG : SgPriceGeometry) {p : MPrice S} {f : E → S} (U : Set E)
    (iso : ∀ x y : E, x ∈ U → y ∈ U → p.d (f x) (f y) = dist x y)
    {a b : E} (ua : U ∈ 𝓝 a)
    (tip : p.d (f a) (f b) = dist a b)
    (le : ∀ x ∈ U, p.d (f x) (f b) ≤ dist x b)
    (x : E) (hx : x ∈ U) : p.d (f x) (f b) = dist x b := by
  have near : Tendsto (fun t : ℝ => lineMap x a t) (𝓝[>] 1) (𝓝 a) := by
    have c : Continuous (fun t : ℝ => lineMap x a t) := by fun_prop
    simpa [ContinuousWithinAt] using (c.continuousWithinAt (x := 1) (s := Ioi 1))
  obtain ⟨s, hy, hs⟩ := ((near.eventually ua).and (eventually_mem_nhdsWithin)).exists
  let y := lineMap x a s
  change y ∈ U at hy
  change 1 < s at hs
  let t := s⁻¹
  have ps : 0 < s := zero_lt_one.trans hs
  have pt : 0 < t := inv_pos.mpr ps
  have lt : t < 1 := inv_lt_one_of_one_lt₀ hs
  have eq : lineMap x y t = a := by
    rw [lineMap_lineMap_right, inv_mul_cancel₀ ps.ne', lineMap_apply_one]
  have bt : Between p.d (f x) (f y) (f a) t := by
    have ha : a ∈ U := mem_of_mem_nhds ua
    rw [Between, iso _ _ hx ha, iso _ _ hx hy, iso _ _ ha hy,
      ← eq, dist_comm x, dist_lineMap_left, dist_lineMap_right,
      Real.norm_of_nonneg pt.le, Real.norm_of_nonneg (sub_pos.mpr lt).le]
    exact ⟨rfl, rfl⟩
  have g := hG.cat p.price ⟨pt.le, lt.le⟩ bt (f b)
  change p.d (f a) (f b) ^ 2 ≤
    (1 - t) * p.d (f x) (f b) ^ 2 + t * p.d (f y) (f b) ^ 2 -
      t * (1 - t) * p.d (f x) (f y) ^ 2 at g
  rw [tip, iso _ _ hx hy, ← eq, dist_move x y b pt.le] at g
  apply le_antisymm (le x hx)
  apply le_of_sq_le_sq _ (mprice_d_nonneg p ..)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linear_combination g + t * pow_le_pow_left₀ (mprice_d_nonneg p ..) (le y hy) 2

theorem prove_sgGrowthRigid : SgGrowthRigidProp := by
  intro hG S E _ _ p f k ck plus minus a b ha hb tip x y hx hy
  have le (u v : E) (hu : 0 ≤ k u) (hv : k v ≤ 0) :
      p.d (f u) (f v) ≤ dist u v := by
    have c : Continuous fun t : ℝ => k (lineMap u v t) := by fun_prop
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
      (show (0 : ℝ) ∈ Icc (k (lineMap u v 1)) (k (lineMap u v 0)) by simp [hu, hv])
    refine (mprice_d_triangle p _ (f (lineMap u v t)) _).trans_eq ?_
    rw [plus _ _ hu e.ge, minus _ _ e.le hv, dist_comm u, dist_lineMap_left,
      dist_lineMap_right, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have xb := transfer hG (k ⁻¹' Ici 0) plus (ck.continuousAt (le_mem_nhds ha)) tip
    (fun z hz => le z b hz hb.le) x hx
  rw [mprice_d_comm p, dist_comm]
  refine transfer hG (k ⁻¹' Iic 0) minus (ck.continuousAt (ge_mem_nhds hb))
    (by rw [mprice_d_comm p, dist_comm, xb]) (fun z hz => ?_) y hy
  rw [mprice_d_comm p, dist_comm]
  exact le x z hx hz

end Conjectures.Bsd.ShaStarGrowStepV1.GrowthRigid
