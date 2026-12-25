import Conjectures.Cuts.Refute88fc595bf73f151211950368.Recovery
import Conjectures.Cuts.Refute88fc595bf73f151211950368.DenseChecks

/- SPDX-License-Identifier: Apache-2.0
Pass from the erased set of cuts to an erased row index, and use the
recovery argument for the two signals and the checked rank certificate. -/

namespace KC03Frame
open Finset
open Puncture (I)
open scoped Classical

theorem robust :
    let good := fun (A : Finset ℕ) (w : ℕ → ℝ) =>
      (∀ x ∈ A, 0 ≤ w x) ∧ 3 ≤ (A.filter fun x => 0 < w x).card
    let sq := fun (A U : Finset ℕ) (w : ℕ → ℝ) =>
      (∑ x ∈ A, if x ∈ U then -w x else w x)^2
    ∀ E ∈ I.image R, ∀ w v : ℕ → ℝ, good D w → good D v →
      (∀ U ∈ (I.image R).erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i := by
  intro good sq E hE w v hw hv he
  obtain ⟨e,heI,rfl⟩ := mem_image.mp hE
  have obs : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2 := by
    intro i hi hne
    have hi' : R i ∈ (I.image R).erase (R e) :=
      mem_erase.mpr ⟨fun eq => hne (distinct hi heI eq),mem_image_of_mem R hi⟩
    rw [← readout,← readout]
    exact he _ hi'
  have scene := make_scene hw.1 hv.1 hw.2 obs
  have zero := recover rootPass heI scene
  intro i hi
  exact sub_eq_zero.mp (zero i hi)

end KC03Frame
