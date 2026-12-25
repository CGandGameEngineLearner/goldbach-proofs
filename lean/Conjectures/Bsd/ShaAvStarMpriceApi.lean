import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarComparisonZeroLeft

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarMpriceApi : ((∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a : S), p.d a a = 0) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.d a b = p.d b a) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), 0 ≤ p.d a b) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (c : ℚ), c ≠ 0 → ∀ (T : X → ℚ), p.val L (c • T) = p.val L T) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : X → ℚ), p.val L (-T) = p.val L T) ∧ (∀ {S I : Type} [Finite I] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) {X Y : Type} [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (u : Y → ℚ), p.price.val (L.map f) 0 ≤ p.price.val (M.map f) u) ∧ (∀ {S I : Type} [Finite I] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) {X Y : Type} [Finite X] [Finite Y] {L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X} {t : X → ℚ} {M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y} {u : Y → ℚ}, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M u L t → p.price.val (L.map f) t = p.price.val (M.map f) u)) := by
  have hdself : ∀ {S : Type} (p : MPrice S) (a : S), p.d a a = 0 := by
    intro S p a
    classical
    unfold MPrice.d Price.d
    rw [Finset.pair_eq_singleton]
    exact p.price.width_singleton a
  have hdsymm : ∀ {S : Type} (p : MPrice S) (a b : S), p.d a b = p.d b a := by
    intro S p a b
    classical
    unfold MPrice.d Price.d
    rw [Finset.pair_comm]
  have hdnonneg : ∀ {S : Type} (p : MPrice S) (a b : S), 0 ≤ p.d a b := by
    intro S p a b
    unfold MPrice.d Price.d
    exact p.price.width_nonneg _ ⟨a, by simp⟩
  have hsmul : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (c : ℚ), c ≠ 0 →
      ∀ (T : X → ℚ), p.val L (c • T) = p.val L T := by
    intro S X _ W p L c hc T
    have h1 : trivAV ℚ c = 1 := by simp [trivAV, hc]
    rw [p.val_smul, h1]
    simp [logBot]
  have hneg : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (T : X → ℚ),
      p.val L (-T) = p.val L T := by
    intro S X _ W p L T
    rw [← neg_one_smul ℚ T]
    exact hsmul p L (-1) (by norm_num) T
  have hzero : ∀ {S X Y : Type} (L : Layout S X) (M : Layout S Y) (u : Y → ℚ),
      Comparison L 0 M u :=
    Conjectures.Bsd.ShaAvStarComparisonZeroLeft.2.2
  have hzerole : ∀ {S I : Type} [Finite I] (p : MPrice S) (f : I → S)
      {X Y : Type} [Finite X] [Finite Y] (L : Layout I X) (M : Layout I Y)
      (u : Y → ℚ), p.price.val (L.map f) 0 ≤ p.price.val (M.map f) u := by
    intro S I _ p f X Y _ _ L M u
    exact p.preserves f (hzero L M u)
  have heq : ∀ {S I : Type} [Finite I] (p : MPrice S) (f : I → S)
      {X Y : Type} [Finite X] [Finite Y] {L : Layout I X} {t : X → ℚ}
      {M : Layout I Y} {u : Y → ℚ}, Comparison L t M u →
      Comparison M u L t → p.price.val (L.map f) t = p.price.val (M.map f) u := by
    intro S I _ p f X Y _ _ L t M u h1 h2
    exact le_antisymm (p.preserves f h1) (p.preserves f h2)
  exact ⟨hdself, hdsymm, hdnonneg, hsmul, hneg, hzerole, heq⟩
