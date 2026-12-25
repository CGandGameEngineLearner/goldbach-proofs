import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMpricePull

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanAffine : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v : E) (a : ℝ), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = |a| * dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => v + a • x)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v : E) (a : ℝ), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = |a| * dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => v - a • x)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v e : E) (a : ℝ), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice ℝ, (∀ s t : ℝ, q.d s t = |a| * ‖e‖ * dist s t) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout ℝ X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun s => v + (a * s) • e)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v w : E) (a b : ℝ), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = |a * b| * dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => v + a • (w + b • x))) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v : E) (a : ℝ), |a| = 1 → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => v + a • x)) t))) := by
  have haffine : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v : E) (a : ℝ),
      ∃ q : MPrice E, (∀ x y : E, q.d x y = |a| * dist x y) ∧
        (∀ {X : Type} [Finite X] (L : Layout E X) (t : X → ℚ),
          q.price.val L t = p.price.val (L.map (fun x => v + a • x)) t) := by
    intro E _ _ p hd v a
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun x => v + a • x)
    refine ⟨q, fun x y => ?_, hqv⟩
    rw [hqd x y, hd, dist_eq_norm, dist_eq_norm]
    have e1 : (v + a • x) - (v + a • y) = a • (x - y) := by module
    rw [e1, norm_smul, Real.norm_eq_abs]
  refine ⟨haffine, ?_, ?_, ?_, ?_⟩
  · intro E _ _ p hd v a
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun x => v - a • x)
    refine ⟨q, fun x y => ?_, hqv⟩
    rw [hqd x y, hd, dist_eq_norm, dist_eq_norm]
    have e1 : (v - a • x) - (v - a • y) = -(a • (x - y)) := by module
    rw [e1, norm_neg, norm_smul, Real.norm_eq_abs]
  · intro E _ _ p hd v e a
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun s : ℝ => v + (a * s) • e)
    refine ⟨q, fun s t => ?_, hqv⟩
    rw [hqd s t, hd, dist_eq_norm, dist_eq_norm]
    have e1 : (v + (a * s) • e) - (v + (a * t) • e) =
        (a * (s - t)) • e := by module
    rw [e1, norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    ring
  · intro E _ _ p hd v w a b
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun x => v + a • (w + b • x))
    refine ⟨q, fun x y => ?_, hqv⟩
    rw [hqd x y, hd, dist_eq_norm, dist_eq_norm]
    have e1 : (v + a • (w + b • x)) - (v + a • (w + b • y)) =
        (a * b) • (x - y) := by module
    rw [e1, norm_smul, Real.norm_eq_abs]
  · intro E _ _ p hd v a ha
    obtain ⟨q, hqd, hqv⟩ := haffine p hd v a
    refine ⟨q, fun x y => by rw [hqd x y, ha, one_mul], hqv⟩
