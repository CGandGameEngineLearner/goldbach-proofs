import Conjectures.Erdos.P388.Part010
import Mathlib.RingTheory.Polynomial.Resultant.Basic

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

-- Runs.RatioSeparation
section FileRatioSeparation
section
namespace Consecutive.Ratio.Transfer

open Polynomial Consecutive.Extrema

variable {f g A B T : ℚ[X]}

theorem dvd_of_separable_roots {K : Type*} [Field K] [Algebra ℚ K] (h : A.Separable)
    (hs : (A.map (algebraMap ℚ K)).Splits)
    (hz : ∀ u ∈ A.rootSet K, aeval u T = 0) : A ∣ T := by
  by_cases ht : T = 0
  · rw [ht]; exact dvd_zero _
  apply (map_dvd_map' (algebraMap ℚ K)).mp
  rw [hs.dvd_iff_roots_le_roots (Polynomial.map_ne_zero h.ne_zero) (Polynomial.map_ne_zero ht),
    Multiset.le_iff_subset (nodup_roots h.map)]
  intro u hu
  change u ∈ T.aroots K
  apply mem_aroots.mpr
  exact ⟨ht, hz u (mem_rootSet.mpr (mem_aroots.mp hu))⟩

noncomputable def imagePoly (B g : ℚ[X]) : ℚ[X] :=
  (B.map C).resultant (g.map C - C X) B.natDegree g.natDegree

theorem imagePoly_zero_iff (hb : B ≠ 0) (hs : (B.map (algebraMap ℚ ℝ)).Splits) (r : ℝ) :
    aeval r (imagePoly B g) = 0 ↔ ∃ v ∈ B.rootSet ℝ, aeval v g = r := by
  let φ := (aeval (R := ℚ) r).toRingHom
  have hm (P : ℚ[X]) : (P.map C).map φ = P.map (algebraMap ℚ ℝ) := by
    rw [Polynomial.map_map]
    have he : φ.comp C = algebraMap ℚ ℝ := by
      ext x
      exact aeval_C r x
    rw [he]
  have hx : φ X = r := aeval_X r
  have hd : (g.map (algebraMap ℚ ℝ) - C r).natDegree ≤ g.natDegree :=
    (natDegree_sub_le _ _).trans (by rw [natDegree_map, natDegree_C, max_eq_left (Nat.zero_le _)])
  have hb' : (B.map (algebraMap ℚ ℝ)).leadingCoeff ^ g.natDegree ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hb))
  change φ (imagePoly B g) = 0 ↔ _
  rw [imagePoly, ← resultant_map_map, hm, Polynomial.map_sub, hm, Polynomial.map_C, hx,
    ← natDegree_map (algebraMap ℚ ℝ) (p := B), resultant_eq_prod_eval _ _ _ hd hs,
    mul_eq_zero, or_iff_right hb', Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [eval_sub, eval_C, eval_map_algebraMap, sub_eq_zero]
  classical
  simp only [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots]

theorem dvd_imagePoly_comp (hb : B.Separable) (hs : (B.map (algebraMap ℚ ℝ)).Splits) :
    B ∣ (imagePoly B g).comp g := by
  apply dvd_of_separable_roots hb hs
  intro v hv
  rw [aeval_comp, imagePoly_zero_iff hb.ne_zero hs]
  exact ⟨v,hv,rfl⟩

theorem separated_factors (s : Slope f g B) :
    ∃ A T : ℚ[X], A.Separable ∧ A ∣ f.derivative ∧ IsCoprime A (T.comp f) ∧
      B ∣ T.comp g ∧ f.natDegree * g.natDegree <
        g.natDegree * A.natDegree + f.natDegree * B.natDegree := by
  let T := imagePoly B g
  let G := gcd f.derivative (T.comp f)
  obtain ⟨A,hA⟩ := (show G ∣ f.derivative from gcd_dvd_left _ _)
  have hAd : A ∣ f.derivative := hA ▸ dvd_mul_left _ _
  have hAs := s.sep_left.of_dvd hAd
  have hc : IsCoprime A (T.comp f) := by
    apply EuclideanDomain.isCoprime_of_dvd (fun h => hAs.ne_zero h.1)
    intro q hq _ hqA hqT
    have hqG : q ∣ G := dvd_gcd (hqA.trans hAd) hqT
    have hq₂ : q*q ∣ f.derivative := by
      rw [hA]
      exact mul_dvd_mul hqG hqA
    exact hq (s.sep_left.squarefree _ hq₂)
  have hu : unmatched f g B ⊆ A.rootSet ℝ := by
    rintro u ⟨hu, huv⟩
    have hg : aeval u G ≠ 0 := by
      intro h
      have ht := aeval_eq_zero_of_dvd_aeval_eq_zero
        (show G ∣ T.comp f from gcd_dvd_right _ _) h
      rw [aeval_comp, imagePoly_zero_iff s.ne s.split] at ht
      obtain ⟨v,hv,he⟩ := ht
      exact huv v hv he.symm
    have hl := (mem_rootSet.mp hu).2
    rw [hA, map_mul] at hl
    exact mem_rootSet.mpr ⟨hAs.ne_zero, (mul_eq_zero.mp hl).resolve_left hg⟩
  have hd := (Set.ncard_le_ncard hu).trans (A.ncard_rootSet_le ℝ)
  refine ⟨A,T,hAs,hAd,hc,dvd_imagePoly_comp s.sep s.split,?_⟩
  exact s.slope.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)

theorem sq_dvd_comp (hs : A.Separable) (hd : A ∣ f.derivative) (ht : A ∣ T.comp f) :
    A^2 ∣ T.comp f := by
  have h : A ∣ (T.comp f).derivative := by
    rw [derivative_comp]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨R,hR⟩ := ht
  rw [hR,derivative_mul] at h
  have h' : A ∣ A.derivative * R := (dvd_add_left (dvd_mul_right _ _)).mp h
  have hcop : IsCoprime A A.derivative := hs
  rw [sq,hR]
  exact mul_dvd_mul_left _ (hcop.dvd_of_dvd_mul_left h')

end Consecutive.Ratio.Transfer
end
end FileRatioSeparation
