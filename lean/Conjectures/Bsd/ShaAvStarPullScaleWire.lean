import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureWireVal
import Conjectures.Bsd.ShaAvStarMpricePullScale
import Conjectures.Bsd.ShaAvStarDTriangle

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarPullScaleWire : ((∀ {S S' X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S') (f : S → S') (a : ℝ), 0 < a → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = a * p.d (f x) (f y)) ∧ (∀ x y : S, q.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = ((a * p.d (f x) (f y) * Real.log (Fintype.card X : ℝ)) : WithBot ℝ)) ∧ (∀ x y : S, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real q.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = a * p.d (f x) (f y) * Real.log 2) ∧ (∀ x y z : S, q.d x z ≤ q.d x y + q.d y z)) ∧ (∀ {S X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = p.d x y) ∧ (∀ x y : S, q.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = ((p.d x y * Real.log (Fintype.card X : ℝ)) : WithBot ℝ)) ∧ (∀ {Y : Type} [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (t : Y → ℚ), q.price.val L t = p.price.val L t)) ∧ (∀ {S S' S'' X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S'') (f : S → S') (g : S' → S''), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = p.d (g (f x)) (g (f y))) ∧ (∀ x y : S, q.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = ((p.d (g (f x)) (g (f y)) * Real.log (Fintype.card X : ℝ)) : WithBot ℝ))) ∧ (∀ {S S' X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S') (c : S'), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = 0) ∧ (∀ x y : S, q.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = 0) ∧ (∀ x y : S, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real q.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = 0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S S' X _ _ p f a ha
    obtain ⟨q, hqd, -⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePullScale.1 p f a ha
    refine ⟨q, hqd, fun x y => ?_, fun x y => ?_,
      fun x y z => Conjectures.Bsd.ShaAvStarDTriangle.1 q x y z⟩
    · rw [Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 q x y, hqd x y]
      simp only [← WithBot.coe_mul, mul_assoc]
    · have h := Conjectures.Bsd.ShaAvStarPureWireVal.2.2.2
        (X := Fin 2) q x y
      rw [hqd x y] at h
      simpa using h
  · intro S X _ _ p
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePullScale.2.1 p
    refine ⟨q, hqd, fun x y => ?_, hqv⟩
    rw [Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 q x y, hqd x y]
  · intro S S' S'' X _ _ p f g
    obtain ⟨q, hqd, -⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePullScale.2.2.1 p f g
    refine ⟨q, hqd, fun x y => ?_⟩
    rw [Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 q x y, hqd x y]
  · intro S S' X _ _ p c
    obtain ⟨q, hqd, -⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePullScale.2.2.2 p c
    refine ⟨q, hqd, fun x y => ?_, fun x y => ?_⟩
    · rw [Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 q x y, hqd x y]
      simp
    · have h := Conjectures.Bsd.ShaAvStarPureWireVal.2.2.2
        (X := Fin 2) q x y
      rw [hqd x y] at h
      simpa using h
