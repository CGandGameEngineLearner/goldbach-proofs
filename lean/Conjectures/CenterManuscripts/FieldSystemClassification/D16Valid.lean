import Conjectures.CenterManuscripts.FieldSystemClassification.F07RankFromPlane

/-
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57fdf6320bb86ad60f11aeaa27f0b838432827a4/lean/Conjectures/CenterManuscripts/FieldValidityTest.lean
Adjusted module names and imports. The shared definitions come from FieldSystemVerification.
High genus proof uses lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Copyright 2026 Anthropic, PBC.
See the root file for the license and full notices.
-/

theorem FieldCurve.legal : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A → Bool, Computable f ∧ ∀ l, (f l = true ↔ ∃ (K : Type) (inst : Field K) (nf : NumberField K) (a : K), valid a l)) := by
  intro A P pol valid val Z
  obtain ⟨f,cf,hf⟩ := RankPlane.legal_algorithm
  refine ⟨f,cf,fun l => (hf l).trans ⟨RankPlane.realization l, ?_⟩⟩
  rintro ⟨K,inst,nf,a,ha⟩
  exact @RankPlane.legal_of K inst nf a l ha
