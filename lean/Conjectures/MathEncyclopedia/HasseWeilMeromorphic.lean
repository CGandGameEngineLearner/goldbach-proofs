import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Stage
-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.MathEncyclopedia.HasseWeilMeromorphic :
    (by
  classical
  exact
    ∀ (K : Type*) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) := by
  exact HWContinuation.continuation
