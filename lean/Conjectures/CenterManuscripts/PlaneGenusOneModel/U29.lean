import Mathlib
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.VeluStrip
import Conjectures.CenterManuscripts.MazurCardinalityFromOrders
import Conjectures.CenterManuscripts.MazurAllowedOrders
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U42
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U58
import Conjectures.CenterManuscripts.MazurIndependentTorsion
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U40
import Conjectures.CenterManuscripts.MazurElevenModel
import Conjectures.CenterManuscripts.MazurElevenRationalLocus
import Conjectures.CenterManuscripts.MazurThirteenModel
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U36
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.CoreMazurPrime17.
-/
/-!
# CoreMazurPrime17

If a nonsingular short Weierstrass curve over `ℚ` has at least `16` distinct
affine rational torsion points (so `|E(ℚ)[tors]| ≥ 17`), then by the merged
Mazur modules in `Conjectures.CenterManuscripts`, it possesses a rational
torsion point of prime order `p ≥ 17` lying in `NagellLutz.shortTorsionList`.
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts
open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

theorem exists_prime_torsion_ge_17 (A B : ℚ) (hΔ : VeluStrip.shortDisc A B ≠ 0)
    (hlen : 16 ≤ (shortTorsionList A B).dedup.length) :
    ∃ (x y : ℚ) (hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x y) (p : ℕ),
      (x, y) ∈ shortTorsionList A B ∧
      p.Prime ∧ 17 ≤ p ∧
      addOrderOf (WeierstrassCurve.Affine.Point.some x y hns :
        (VeluStrip.shortCurve A B).toAffine.Point) = p := by
  classical
  let E : WeierstrassCurve ℚ := VeluStrip.shortCurve A B
  haveI hE : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    rw [show E.Δ = VeluStrip.shortDisc A B from VeluStrip.shortCurve_Δ A B]
    exact hΔ
  haveI : ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B } : WeierstrassCurve ℚ).IsElliptic := hE
  let T : Set E.toAffine.Point := {P | ∃ n : ℕ, 0 < n ∧ n • P = 0}
  have hTfin : T.Finite := by
    let f : ℚ × ℚ → E.toAffine.Point := fun q =>
      if h : E.toAffine.Nonsingular q.1 q.2 then .some q.1 q.2 h else 0
    refine ((((shortTorsionList A B).toFinset.image f |> insert (0 : E.toAffine.Point)) :
      Finset E.toAffine.Point).finite_toSet).subset ?_
    intro P hP
    cases P with
    | zero => exact Finset.mem_coe.mpr (Finset.mem_insert_self 0 _)
    | some x y hns =>
      have hmem : (x, y) ∈ shortTorsionList A B := (mem_shortTorsionList_iff A B x y).mpr ⟨hns, hP⟩
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image]
      right; refine ⟨(x, y), List.mem_toFinset.mpr hmem, ?_⟩
      simp [f, hns]
  have hTcard_ge : 17 ≤ T.ncard := by
    let xs := (shortTorsionList A B).dedup
    let f : ℚ × ℚ → E.toAffine.Point := fun q =>
      if h : E.toAffine.Nonsingular q.1 q.2 then .some q.1 q.2 h else 0
    have hmemT : ∀ q ∈ xs, f q ∈ T ∧ f q ≠ 0 := by
      intro q hq
      have hq' : q ∈ shortTorsionList A B := List.mem_dedup.mp hq
      obtain ⟨hns, n, hn, hmul⟩ := (mem_shortTorsionList_iff A B q.1 q.2).mp hq'
      have hns' : E.toAffine.Nonsingular q.1 q.2 := hns
      simp only [f, dif_pos hns']
      exact ⟨⟨n, hn, hmul⟩, WeierstrassCurve.Affine.Point.some_ne_zero hns'⟩
    have hinj : Set.InjOn f (xs.toFinset : Set (ℚ × ℚ)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁ ∈ shortTorsionList A B := List.mem_dedup.mp (List.mem_toFinset.mp hq₁)
      have h2 : q₂ ∈ shortTorsionList A B := List.mem_dedup.mp (List.mem_toFinset.mp hq₂)
      obtain ⟨hn1, _⟩ := (mem_shortTorsionList_iff A B q₁.1 q₁.2).mp h1
      obtain ⟨hn2, _⟩ := (mem_shortTorsionList_iff A B q₂.1 q₂.2).mp h2
      have hn1' : E.toAffine.Nonsingular q₁.1 q₁.2 := hn1
      have hn2' : E.toAffine.Nonsingular q₂.1 q₂.2 := hn2
      simp only [f, dif_pos hn1', dif_pos hn2', WeierstrassCurve.Affine.Point.some.injEq] at heq
      exact Prod.ext heq.1 heq.2
    let Simg : Finset E.toAffine.Point := xs.toFinset.image f
    have hSimg_card : Simg.card = xs.length := by
      rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    have h0not : (0 : E.toAffine.Point) ∉ Simg := by
      intro h0
      obtain ⟨q, hq, hfq⟩ := Finset.mem_image.mp h0
      exact (hmemT q (List.mem_toFinset.mp hq)).2 hfq
    have hsub : ((insert (0 : E.toAffine.Point) Simg : Finset E.toAffine.Point) : Set E.toAffine.Point) ⊆ T := by
      intro P hP
      rw [Finset.coe_insert, Set.mem_insert_iff] at hP
      rcases hP with hP0 | hPS
      · rw [hP0]; exact ⟨1, by decide, one_nsmul 0⟩
      · rw [Finset.mem_coe, Finset.mem_image] at hPS
        obtain ⟨q, hq, hqeq⟩ := hPS
        rw [← hqeq]; exact (hmemT q (List.mem_toFinset.mp hq)).1
    have hle := Set.ncard_le_ncard hsub hTfin
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem h0not, hSimg_card] at hle
    exact (Nat.succ_le_succ hlen).trans hle
  have hnot_le7 : ¬ ∀ P : E.toAffine.Point, (addOrderOf P).Prime → addOrderOf P ≤ 7 := by
    intro hle7
    have hord := MazurAllowedOrders E hle7
      (Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzCompositeExclusions E)
      (Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRemainingOrders E)
    have hExc : ∀ n ∈ ([10, 12] : List ℕ),
        ∀ f : (ZMod 2 × ZMod n) →+ E.toAffine.Point, ¬ Function.Injective f := by
      intro n hn f hf
      have hEeq : E.map (algebraMap ℚ ℚ) = E := by
        rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]
      let e := WeierstrassCurve.Affine.Point.equivOfEq hEeq.symm
      let g : (ZMod 2 × ZMod n) →+ (E.map (algebraMap ℚ ℚ)).toAffine.Point :=
        e.toAddMonoidHom.comp f
      have hg : Function.Injective g := e.injective.comp hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact MazurTorsion.forbidsEmbedding_zmod_two_prod_ten E g hg
      · exact MazurTorsion.forbidsEmbedding_zmod_two_prod_twelve E g hg
    have hle16 : T.ncard ≤ 16 := MazurCardinalityFromOrders E hTfin hord (MazurIndependentTorsion E) hExc
    exact absurd (hTcard_ge.trans hle16) (by decide)
  push Not at hnot_le7
  obtain ⟨P, hPprime, hPgt7⟩ := hnot_le7
  have hP17 : 17 ≤ addOrderOf P := by
    by_contra hlt
    have hval : addOrderOf P = 11 ∨ addOrderOf P = 13 := by
      have : addOrderOf P = 8 ∨ addOrderOf P = 9 ∨ addOrderOf P = 10 ∨ addOrderOf P = 11 ∨
          addOrderOf P = 12 ∨ addOrderOf P = 13 ∨ addOrderOf P = 14 ∨ addOrderOf P = 15 ∨
          addOrderOf P = 16 := by omega
      rcases this with h | h | h | h | h | h | h | h | h
      · rw [h] at hPprime; norm_num at hPprime
      · rw [h] at hPprime; norm_num at hPprime
      · rw [h] at hPprime; norm_num at hPprime
      · exact Or.inl h
      · rw [h] at hPprime; norm_num at hPprime
      · exact Or.inr h
      · rw [h] at hPprime; norm_num at hPprime
      · rw [h] at hPprime; norm_num at hPprime
      · rw [h] at hPprime; norm_num at hPprime
    rcases hval with h11 | h13
    · obtain ⟨x, y, heq, hx0, hx1⟩ := MazurElevenModel E P h11
      exact (MazurElevenRationalLocus x y heq).elim hx0 hx1
    · obtain ⟨x, y, heq, hx0, hx1⟩ := MazurThirteenModel E P h13
      exact (Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzThirteenRationalLocus x y heq).elim hx0 hx1
  cases P with
  | zero =>
    rw [show (WeierstrassCurve.Affine.Point.zero : E.toAffine.Point) = 0 from rfl,
      addOrderOf_zero] at hPprime
    exact (Nat.not_prime_one hPprime).elim
  | some x y hns =>
    refine ⟨x, y, hns, addOrderOf (.some x y hns : E.toAffine.Point), ?_, hPprime, hP17, rfl⟩
    exact (mem_shortTorsionList_iff A B x y).mpr
      ⟨hns, addOrderOf (.some x y hns : E.toAffine.Point), hPprime.pos, addOrderOf_nsmul_eq_zero _⟩

end CoreHilbert
