
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Recovery
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.DenseChecks

/- SPDX-License-Identifier: Apache-2.0
The erased element of the image has a unique row index. The remaining
squared readings give the hypotheses of the two recovery arguments. -/

namespace KCOneFrame
open Finset
open Puncture (I)

noncomputable section
open scoped Classical

lemma robust :
    ∀ E ∈ I.image R, ∀ w v : ℕ → ℝ,
      ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card) →
      ((∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card) →
      (∀ U ∈ (I.image R).erase E,
        (∑ x ∈ D, if x ∈ U then -w x else w x)^2 =
        (∑ x ∈ D, if x ∈ U then -v x else v x)^2) → ∀ x ∈ D, w x = v x := by
  intro E hE w v hw hv he x hx
  obtain ⟨e,heI,rfl⟩ := mem_image.mp hE
  have readings (i : ℕ) (hi : i ∈ I) (ne : i ≠ e) :
      score w i ^ 2 = score v i ^ 2 := by
    have h : R i ∈ (I.image R).erase (R e) :=
      mem_erase.mpr ⟨fun eq => ne (distinct hi heI eq),mem_image_of_mem R hi⟩
    rw [← readout, ← readout]
    exact he _ h
  have scene := make_scene hw.1 hv.1 hw.2 readings
  exact sub_eq_zero.mp (recover (fun {a} ha => rootPass (i := a) ha) heI scene x hx)

end
end KCOneFrame
