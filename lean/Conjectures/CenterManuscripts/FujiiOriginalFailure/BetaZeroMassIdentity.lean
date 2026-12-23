import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassGBLinnikMajorAnalyticCompletedZeros
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaPositive
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExplicitFormulaBridge

/-
Parts adapt the linnik-69-slab reference proof by JiangZhexin, Goldbach Proofs d55dbbb417bb4e5f3a36f8401180c1a0057e90f9.
Hadamard library copyright Nicholas Bulka.
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex
open GBLinnikMajorAnalyticCompletedZeros.Primitive
namespace Fujii
theorem completion_fe {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (s : ℂ) :
    completion χ (1-s) = χ.rootNumber * completion χ⁻¹ s := by
  unfold completion
  rw [hp.completedLFunction_one_sub]
  have hQ : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have he : (q:ℂ)^((1-s)/2) * (q:ℂ)^(s-1/2) = (q:ℂ)^(s/2) := by
    rw [← cpow_add _ _ hQ]
    congr 1
    ring
  calc
    _ = ((q:ℂ)^((1-s)/2) * (q:ℂ)^(s-1/2)) *
        χ.rootNumber * (χ⁻¹).completedLFunction s := by ring
    _ = _ := by rw [he]; ring

abbrev betaCompletion := completion chi4

lemma betaCompletion_reflect (s : ℂ) : betaCompletion (1-s) = chi4.rootNumber * betaCompletion s := by
  have hi : chi4⁻¹ = chi4 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
  have he := completion_fe chi4 ExplicitFormulaBridge.chi4_isPrimitive s
  rw [hi] at he
  exact he


end Fujii
