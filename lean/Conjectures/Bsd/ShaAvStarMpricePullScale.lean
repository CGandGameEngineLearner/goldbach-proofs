import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMpricePull
import Conjectures.Bsd.ShaAvStarMpriceScale
import Conjectures.Bsd.ShaAvStarValRespectsBridge
import Conjectures.Bsd.ShaAvStarMpriceApi

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarMpricePullScale : ((∀ {S S' : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S') (f : S → S') (a : ℝ), 0 < a → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = a * p.d (f x) (f y)) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), q.price.val L t = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot a (p.price.val (L.map f) t))) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = p.d x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), q.price.val L t = p.price.val L t)) ∧ (∀ {S S' S'' : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S'') (f : S → S') (g : S' → S''), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = p.d (g (f x)) (g (f y))) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), q.price.val L t = p.price.val ((L.map f).map g) t)) ∧ (∀ {S S' : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S') (c : S'), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ x y : S, q.d x y = 0) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun _ => c)) t))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S S' p f a ha
    obtain ⟨q0, hd, hv⟩ := Conjectures.Bsd.ShaAvStarMpricePull p f
    obtain ⟨q, hd2, hv2⟩ := Conjectures.Bsd.ShaAvStarMpriceScale q0 a ha
    refine ⟨q, fun x y => ?_, fun L t => ?_⟩
    · rw [hd2 x y, hd x y]
    · rw [hv2 L t, hv L t]
  · intro S p
    obtain ⟨q, hd, hv⟩ := Conjectures.Bsd.ShaAvStarMpricePull p id
    refine ⟨q, fun x y => hd x y, fun L t => ?_⟩
    rw [hv L t, Conjectures.Bsd.ShaAvStarValRespectsBridge.1 L]
  · intro S S' S'' p f g
    obtain ⟨q, hd, hv⟩ := Conjectures.Bsd.ShaAvStarMpricePull p (g ∘ f)
    refine ⟨q, fun x y => hd x y, fun L t => ?_⟩
    rw [hv L t, ← Conjectures.Bsd.ShaAvStarValRespectsBridge.2.1 L f g]
  · intro S S' p c
    obtain ⟨q, hd, hv⟩ := Conjectures.Bsd.ShaAvStarMpricePull p (fun _ => c)
    refine ⟨q, fun x y => ?_, fun L t => hv L t⟩
    rw [hd x y]
    exact Conjectures.Bsd.ShaAvStarMpriceApi.1 p c
