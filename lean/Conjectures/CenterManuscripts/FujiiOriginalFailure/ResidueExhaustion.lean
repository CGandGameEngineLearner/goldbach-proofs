import Conjectures.CenterManuscripts.FujiiOriginalFailure.ShiftRectangle

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Filter Set Complex
open scoped Topology BigOperators
namespace Fujii


theorem tendsto_stripZerosIn {ι : Type*} {l : Filter ι} {b t : ι → ℝ}
    (hb : Tendsto b l atBot) (ht : Tendsto t l atTop) :
    Tendsto (fun i ↦ stripZerosIn (b i) (t i)) l atTop := by
  classical
  apply tendsto_atTop.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => exact .of_forall fun _ ↦ Finset.empty_subset _
  | insert ρ s _ ih =>
    filter_upwards [ih, hb.eventually_le_atBot ρ.val.im, ht.eventually_ge_atTop ρ.val.im] with i hi hlo hhi
    exact Finset.insert_subset (mem_stripZerosIn.mpr ⟨hlo, hhi⟩) hi


theorem tendsto_shiftedResidues (hRH : RH4) {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : u < 1/2) (y : ℝ) {ι : Type*} {l : Filter ι} {b t : ι → ℝ}
    (hb : Tendsto b l atBot) (ht : Tendsto t l atTop) :
    Tendsto (fun i ↦ ∑ ρ ∈ stripZerosIn (b i) (t i), shiftedResidue a r u y ρ)
      l (𝓝 (∑' ρ, shiftedResidue a r u y ρ)) := by
  have h : Summable (fun ρ ↦ ‖shiftedResidue a r u y ρ‖) := shifted_mellin_residues_absSummable hRH ha hr hu y
  exact h.of_norm.hasSum.comp (tendsto_stripZerosIn hb ht)


theorem tsum_shiftedResidue_eq_wave (hRH : RH4) (a r u y : ℝ) :
    ∑' ρ, shiftedResidue a r u y ρ = -Complex.exp (((1/2-u : ℝ) : ℂ)*y) * zeroWave a r (1/2-u) y := by
  rw [zeroWave, ← tsum_mul_left]
  apply tsum_congr
  intro ρ
  have he : ρ.val - (u : ℂ) = vertical (1/2-u) ρ.val.im := Complex.ext
    (by simp [re_stripZero hRH ρ]) (by simp)
  rw [shiftedResidue, he]
  have hexp : vertical (1/2-u) ρ.val.im * y = ((1/2-u : ℝ) : ℂ)*y + I*(ρ.val.im:ℂ)*y := by unfold vertical; ring
  rw [hexp, Complex.exp_add]; ring

end Fujii
