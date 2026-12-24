import Conjectures.CenterManuscripts.PlaneHighFiniteness.H35Short
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H23Equation

/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

namespace PlaneHighPort

open IntermediateField Weierstrass
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

set_option maxHeartbeats 1200000 in
theorem complete_square (x y : F) (a b c d e : K)
    (h : y ^ 2 + (algebraMap K F a * (y * x) + (algebraMap K F b * y +
          (algebraMap K F c * x ^ 2 + (algebraMap K F d * x + algebraMap K F e)))) = x ^ 3)
    (hx : Transcendental K x)
    (gen : ∀ S : IntermediateField K F, x ∈ S → y ∈ S → S = ⊤) :
    Covered K F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r := (a ^ 2 / 4 - c) / 3
  let p := a * b / 2 - d - 3 * r ^ 2
  let q := b ^ 2 / 4 - e - r ^ 3 - p * r
  let u := x + algebraMap K F r
  let v := y + (algebraMap K F a * x + algebraMap K F b) / 2
  have hu : Transcendental K u := by
    intro ha
    have ht := IsAlgebraic.sub ha (isAlgebraic_algebraMap (A := F) r)
    exact hx (by simpa only [u, add_sub_cancel_right] using ht)
  apply short_cover u v p q hu
  · simp only [u, v, p, q, r, map_sub, map_div₀, map_mul, map_pow, map_ofNat]
    linear_combination h
  · intro S us vs
    have xs : x ∈ S := by
      simpa only [u, add_sub_cancel_right] using S.sub_mem us (S.algebraMap_mem r)
    apply gen S xs
    have side : (algebraMap K F a * x + algebraMap K F b) / 2 ∈ S :=
      S.div_mem (S.add_mem (S.mul_mem (S.algebraMap_mem a) xs) (S.algebraMap_mem b))
        (by simp)
    simpa only [v, add_sub_cancel_right] using S.sub_mem vs side

private def t11 : Term 2 3 := ⟨(1,1), by decide⟩
private def t10 : Term 2 3 := ⟨(1,0), by decide⟩
private def t02 : Term 2 3 := ⟨(0,2), by decide⟩
private def t01 : Term 2 3 := ⟨(0,1), by decide⟩
private def t00 : Term 2 3 := ⟨(0,0), by decide⟩

private theorem terms : (Finset.univ : Finset (Term 2 3)) = {t11,t10,t02,t01,t00} := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem pair_cover {x y : F} {c : Term 2 3 → K} (h : Weierstrass.IsRoot c x y)
    (hx : Transcendental K x) (gen : K⟮x,y⟯ = ⊤) : Covered K F := by
  apply complete_square x y (c t11) (c t10) (c t02) (c t01) (c t00) _ hx
  · intro S xs ys
    apply top_unique
    rw [← gen]
    apply adjoin_le_iff.mpr
    exact Set.insert_subset xs (Set.singleton_subset_iff.mpr ys)
  · unfold Weierstrass.IsRoot at h
    rw [terms, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simpa [Term.monomial, t11, t10, t02, t01, t00, Algebra.smul_def] using h

end PlaneHighPort
