import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanReverseTriangle : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), |dist a c - dist c b| ≤ dist a b ∧ |p.d a c - p.d c b| ≤ p.d a b ∧ dist a b ≤ dist a c + dist c b) := by
  intro E _ _ p hd a b c
  have h1 := dist_triangle a b c
  have h2 := dist_triangle c a b
  have h3 := dist_triangle a c b
  rw [dist_comm b c] at h1
  rw [dist_comm c a] at h2
  have hle : |dist a c - dist c b| ≤ dist a b := by
    rw [abs_le]
    constructor <;> linarith [h1, h2]
  exact ⟨hle, by simp only [hd]; exact hle, h3⟩
