import Conjectures.CenterManuscripts.FieldFactorLoci

/-
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57fdf6320bb86ad60f11aeaa27f0b838432827a4/lean/Conjectures/CenterManuscripts/FieldSystemWitness.lean
Adjusted module names and imports. The shared definitions come from FieldSystemVerification.
High genus proof uses lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Copyright 2026 Anthropic, PBC.
See the root file for the license and full notices.
-/

namespace FieldSysCommon
section Canonical
open Computable Polynomial
noncomputable section
variable {K : Type} [Field K] [NumberField K] (a : K)

lemma pol_onto (p : Polynomial ℚ) : ∃ v, pol v = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol, h]⟩
  obtain ⟨v, hv⟩ := pol_onto p.divX
  exact ⟨p.coeff 0 :: v, by rw [pol_cons, hv, add_comm, Polynomial.divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt h

lemma val_onto (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Function.Surjective (val a) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p, rfl⟩ := ha x
  obtain ⟨v, rfl⟩ := pol_onto p
  exact ⟨v, rfl⟩

def witTest (lS : A × List P) (xy : A × A) : Bool :=
  verifySys (lS.1, lS.2, xy.1, xy.2)

lemma witTestC : Computable₂ witTest :=
  (verifySysC.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂

end
end Canonical

end FieldSysCommon

theorem FieldCurve.witness : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × List P →. (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X.Nonempty → ∃ v ∈ f (l,S), (val a v.1,val a v.2) ∈ X) := by
  classical
  obtain ⟨s, hs_rec, hs_spec⟩ := FieldSysCommon.search FieldSysCommon.witTestC
  refine ⟨s, hs_rec, ?_⟩
  intro K _ _ a l hvalid S
  dsimp only
  rintro ⟨⟨x0, y0⟩, hmem⟩
  obtain ⟨u, rfl⟩ := FieldSysCommon.val_onto a hvalid.2 x0
  obtain ⟨v, rfl⟩ := FieldSysCommon.val_onto a hvalid.2 y0
  have htrue : FieldSysCommon.witTest (l, S) (u, v) = true := by
    simp only [FieldSysCommon.witTest, FieldSysCommon.verifySys, List.all_eq_true]
    intro p hp
    exact (FieldSysCommon.evalZero_iff a hvalid.1 p u v).mpr (hmem p hp)
  obtain ⟨⟨u', v'⟩, hmem_s, htrue'⟩ := hs_spec (l, S) ⟨(u, v), htrue⟩
  refine ⟨(u', v'), hmem_s, ?_⟩
  intro p hp
  simp only [FieldSysCommon.witTest, FieldSysCommon.verifySys, List.all_eq_true] at htrue'
  exact (FieldSysCommon.evalZero_iff a hvalid.1 p u' v').mp (htrue' p hp)
