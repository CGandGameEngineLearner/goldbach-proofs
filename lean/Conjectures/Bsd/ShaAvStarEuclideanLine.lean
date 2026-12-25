import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire
import Conjectures.Bsd.ShaAvStarMpricePull

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanLine : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ e : E, ‖e‖ = 1 → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice ℝ, (∀ s t : ℝ, q.d s t = dist s t) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout ℝ X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun s => s • e)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (v e : E), ‖e‖ = 1 → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice ℝ, (∀ s t : ℝ, q.d s t = dist s t) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout ℝ X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun s => v + s • e)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (c : ℝ) (e : E), ‖e‖ = 1 → ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice ℝ, (∀ s t : ℝ, q.d s t = |c| * dist s t) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout ℝ X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun s => (c * s) • e)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ {ι : Type} (f : ι → E), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice ι, (∀ i j : ι, q.d i j = dist (f i) (f j)) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout ι X) (t : X → ℚ), q.price.val L t = p.price.val (L.map f) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ e : E, ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice ℝ, (∀ s t : ℝ, q.d s t = ‖e‖ * dist s t) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout ℝ X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun s => s • e)) t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ p hd e he
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarEuclideanWire.2.2.2.2 p hd (fun s : ℝ => s • e)
        (by
          intro s t
          rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one,
            Real.norm_eq_abs])
    exact ⟨q, hqd, hqv⟩
  · intro E _ _ p hd v e he
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarEuclideanWire.2.2.2.2 p hd
        (fun s : ℝ => v + s • e)
        (by
          intro s t
          rw [dist_eq_norm, dist_eq_norm]
          have e1 : (v + s • e) - (v + t • e) = (s - t) • e := by module
          rw [e1, norm_smul, he, mul_one, Real.norm_eq_abs])
    exact ⟨q, hqd, hqv⟩
  · intro E _ _ p hd c e he
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun s : ℝ => (c * s) • e)
    refine ⟨q, fun s t => ?_, hqv⟩
    rw [hqd s t, hd, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, he,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hce : c * s - c * t = c * (s - t) := by ring
    rw [hce, abs_mul]
  · intro E _ _ p hd ι f
    obtain ⟨q, hqd, hqv⟩ := Conjectures.Bsd.ShaAvStarMpricePull p f
    exact ⟨q, fun i j => by rw [hqd i j, hd], hqv⟩
  · intro E _ _ p hd e
    obtain ⟨q, hqd, hqv⟩ :=
      Conjectures.Bsd.ShaAvStarMpricePull p (fun s : ℝ => s • e)
    refine ⟨q, fun s t => ?_, hqv⟩
    rw [hqd s t, hd, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, mul_comm]
