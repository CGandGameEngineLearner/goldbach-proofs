import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X I K : Type} {s : Finset S} {L : Layout S X} {T : I → X → K}

lemma singleAt [Zero K] (h : s.Nonempty) (b : IsBlock s L T) (x : X) (i j : I) :
    T i x ≠ 0 → T j x ≠ 0 → i = j := by
  obtain ⟨a,ha⟩ := h
  exact b a ha i j x x (L.refl a x)

lemma evalAt [AddCommMonoid K] [Fintype I] (h : s.Nonempty) (b : IsBlock s L T)
    (x : X) (i : I) (hi : T i x ≠ 0) : (∑ j, T j) x = T i x := by
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  exact fun j hji => Classical.byContradiction fun hj => hji (singleAt h b x _ _ hj hi)

theorem Conjectures.Bsd.ShaAvStarIsblockApi : (((∀ {S X I : Type} (s : Finset S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : I → X → ℚ), s.Nonempty → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → ∀ (x : X) (i j : I), T i x ≠ 0 → T j x ≠ 0 → i = j) ∧ (∀ {S X I : Type} [Fintype I] (s : Finset S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : I → X → ℚ), s.Nonempty → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → ∀ (x : X) (i : I), T i x ≠ 0 → (∑ j, T j) x = T i x) ∧ (∀ {S X I : Type} [Fintype I] (s : Finset S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : I → X → ℚ), s.Nonempty → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → ((∑ i, T i) = 0 ↔ ∀ i, T i = 0)) ∧ (∀ {S X Y I : Type} (s : Finset S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (T : I → X → ℚ) (U : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s (L.prod M) (fun i => Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul (T i) U)) ∧ (∀ {S X I : Type} (s : Finset S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : I → X → ℚ) (g : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L (fun i x => g x * T i x)) ∧ (∀ {S X I : Type} [Subsingleton I] (s : Finset S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : I → X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T))) := by
  refine ⟨fun s L T h b => singleAt h b, fun s L T h b => evalAt h b, ?_, ?_, ?_, ?_⟩
  · intro S X I _ s L T h b
    constructor
    · intro hz i
      funext x
      by_contra hi
      exact hi ((evalAt h b x i hi).symm.trans (by rw [hz]))
    · intro hz
      simp [hz]
  · intro S X Y I s L M T U b a ha i j x y h hi hj
    exact b a ha i j _ _ h.1 (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)
  · intro S X I s L T g b a ha i j x y h hi hj
    exact b a ha i j x y h (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  · intro S X I _ s L T a ha i j x y h hi hj
    exact Subsingleton.elim _ _
