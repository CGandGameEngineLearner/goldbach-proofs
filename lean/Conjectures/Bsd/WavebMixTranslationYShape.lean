import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixTranslationYShape :
    (∀ {a d : ℕ} (p : Fin d → Conjectures.Bsd.MegaC14C15.Mix.Post a) (w A : ℚ) (n : ℕ), Conjectures.Bsd.MegaC14C15.Translation.va = 6 ∧ (∀ j : Fin d, Conjectures.Bsd.MegaC14C15.Translation.y j = 8 * j.val + 4) ∧ Function.Injective (Conjectures.Bsd.MegaC14C15.Translation.y : Fin d → ℕ) ∧ (Conjectures.Bsd.MegaC14C15.Translation.Y d).card = d ∧ (n ∈ Conjectures.Bsd.MegaC14C15.Translation.Y d ↔ ∃ j : Fin d, n = 8 * j.val + 4) ∧ (Conjectures.Bsd.MegaC14C15.Translation.shape p w A).Y = Conjectures.Bsd.MegaC14C15.Translation.Y d ∧ (Conjectures.Bsd.MegaC14C15.Translation.shape p w A).Z = (Conjectures.Bsd.MegaC14C15.Mix.frames p).mark ∧ (∀ i : ℕ, (Conjectures.Bsd.MegaC14C15.Translation.shape p w A).a i = (w : ℝ)) ∧ (∀ i : ℕ, (Conjectures.Bsd.MegaC14C15.Translation.shape p w A).c i = (A : ℝ)) ∧ Conjectures.Bsd.MegaC14C15.Cones.Shape.axes (Conjectures.Bsd.MegaC14C15.Translation.shape p w A) = (Conjectures.Bsd.MegaC14C15.Translation.Y d).disjSum (Conjectures.Bsd.MegaC14C15.Mix.frames p).mark ∧ (∀ i : Fin a, Conjectures.Bsd.MegaC14C15.Translation.PostsOK p i → Conjectures.Bsd.MegaC14C15.Mix.Spread p ∧ ∀ j : Fin d, (p j).lane.1 = i) ∧ ∀ j : Fin d, Conjectures.Bsd.MegaC14C15.Translation.mate p (Conjectures.Bsd.MegaC14C15.Translation.y j) = (p j).z) := by
  intro a d p w A n
  have hy : ∀ j : Fin d, Translation.y j = 8 * j.val + 4 :=
    fun j => rfl
  have hinj : Function.Injective (Translation.y : Fin d → ℕ) := by
    intro j k h
    rw [hy j, hy k] at h
    have : j.val = k.val := by omega
    exact Fin.ext this
  refine ⟨rfl, hy, hinj, ?_, ?_, rfl, rfl, fun i => rfl, fun i => rfl,
    rfl, fun i h => ⟨h.spread, fun j => h.dir j⟩, ?_⟩
  · show (Finset.univ.image Translation.y).card = d
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  · constructor
    · intro hn
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn
      exact ⟨j, by rw [← hj, hy j]⟩
    · rintro ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hy j⟩
  · intro j
    show Function.extend Translation.y (fun j => (p j).z) _
      (Translation.y j) = (p j).z
    exact hinj.extend_apply _ _ j
