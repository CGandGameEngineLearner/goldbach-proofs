import Conjectures.CenterManuscripts.FujiiCriticalExponent.Endpoint

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: OriginalLimits, new frozen-statement proof
-/

theorem Conjectures.CenterManuscripts.FujiiCriticalExponent : (by
  classical
  exact let c := fun p : ℕ => if p.Prime ∧ 2 < p then ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) else 0; let S := fun (a x : ℝ) => ∑' p : ℕ, c p * Real.exp (-(((p:ℝ)*x)^a)); let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ); let R := ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2; R → ∃ b : ℝ, 0 < b ∧ b < 45 ∧ ∀ a : ℝ, 0 < a → ((Filter.Tendsto (S a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot ↔ a ≤ b) ∧ (a ≤ b → ∀ x : ℝ, 0 < x → S a x < 0) ∧ (b < a → ∀ M δ : ℝ, 0 < δ → (∃ x ∈ Set.Ioo 0 δ, M < S a x) ∧ ∃ y ∈ Set.Ioo 0 δ, S a y < -M))) := by
  change Fujii.RH4 → _
  intro hRH
  simp_rw [Fujii.original_scale]
  exact Fujii.critical_inverse hRH
