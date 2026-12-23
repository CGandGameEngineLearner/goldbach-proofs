import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroResidues

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real
namespace Fujii.EffectiveAssembly
def squareMean (a : ℝ) : ℝ := Gamma (1 + 1 / (2 * a))


theorem squareMean_eq_gamma_div {a : ℝ} (ha : 0 < a) :
    squareMean a = Gamma (1 / (2 * a)) / (2 * a) := by
  have hs : 0 < 1 / (2 * a) := by positivity
  rw [squareMean, add_comm, Gamma_add_one hs.ne']
  ring

def oscillation (a y : ℝ) : ℝ :=
  -(∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) * (Complex.Gamma (ρ.val / (a : ℂ)) / (a : ℂ)) *
      Complex.exp (Complex.I * (ρ.val.im : ℂ) * (y : ℂ))).re


end Fujii.EffectiveAssembly
