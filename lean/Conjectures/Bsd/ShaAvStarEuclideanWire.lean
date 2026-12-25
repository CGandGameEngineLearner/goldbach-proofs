import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureWireVal
import Conjectures.Bsd.ShaAvStarMpricePull

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanWire : ((∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E, p.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = ((dist x y * Real.log (Fintype.card X : ℝ)) : WithBot ℝ)) ∧ (∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) = dist x y * Real.log (Fintype.card X : ℝ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ v : E, ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => x + v)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ a : ℝ, ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = |a| * dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => a • x)) t)) ∧ (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice F), (∀ x y : F, p.d x y = dist x y) → ∀ f : E → F, (∀ x y : E, dist (f x) (f y) = dist x y) → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map f) t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E X _ _ _ _ p hd x y
    rw [Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 p x y, hd x y]
  · intro E X _ _ _ _ p hd x y
    rw [Conjectures.Bsd.ShaAvStarPureWireVal.2.2.2 p x y, hd x y]
  · intro E _ _ p hd v
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun x => x + v)
    refine ⟨q, fun x y => ?_, hqv⟩
    rw [hqd x y, hd (x + v) (y + v), dist_add_right]
  · intro E _ _ p hd a
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun x => a • x)
    refine ⟨q, fun x y => ?_, hqv⟩
    rw [hqd x y, hd (a • x) (a • y), dist_eq_norm, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_eq_abs]
  · intro E F _ _ _ _ p hd f hf
    obtain ⟨q, hqd, hqv⟩ := Conjectures.Bsd.ShaAvStarMpricePull p f
    refine ⟨q, fun x y => ?_, hqv⟩
    rw [hqd x y, hd (f x) (f y), hf x y]
