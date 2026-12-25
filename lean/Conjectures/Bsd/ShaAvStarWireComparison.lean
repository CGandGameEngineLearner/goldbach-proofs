import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureWireVal
import Conjectures.Bsd.ShaAvStarValRespectsBridge

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarWireComparison : ((∀ {S : Type} [Finite S] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c d : S), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c d (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) → p.d a b ≤ p.d c d) ∧ (∀ {S : Type} [Finite S] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c d : S), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c d (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c d (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) → p.d a b = p.d c d) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.d a b = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) / Real.log 2) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.d a b = 0 ↔ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = 0)) := by
  classical
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle : ∀ {S : Type} [Finite S] (p : MPrice S) (a b c d : S),
      Comparison (Layout.wire a b (Fin 2)) (wire (Fin 2) ℚ)
        (Layout.wire c d (Fin 2)) (wire (Fin 2) ℚ) → p.d a b ≤ p.d c d := by
    intro S _ p a b c d h
    have hval := Conjectures.Bsd.ShaAvStarValRespectsBridge.2.2.1 p h
    have hwire := Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 (X := Fin 2) p
    rw [hwire a b, hwire c d] at hval
    simp only [Fintype.card_fin, Nat.cast_ofNat, ← WithBot.coe_mul] at hval
    have hle' : p.d a b * Real.log 2 ≤ p.d c d * Real.log 2 :=
      WithBot.coe_le_coe.mp hval
    exact le_of_mul_le_mul_right hle' hlog
  have hreal : ∀ {S : Type} (p : MPrice S) (a b : S),
      FlexPrice.real p.price.toFlexPrice (Layout.wire a b (Fin 2))
        (wire (Fin 2) ℚ) = p.d a b * Real.log 2 := by
    intro S p a b
    have h := Conjectures.Bsd.ShaAvStarPureWireVal.2.2.2 (X := Fin 2) p a b
    simpa using h
  refine ⟨hle, ?_, ?_, ?_⟩
  · intro S _ p a b c d h1 h2
    exact le_antisymm (hle p a b c d h1) (hle p c d a b h2)
  · intro S p a b
    rw [hreal p a b]
    field_simp
  · intro S p a b
    rw [hreal p a b, mul_eq_zero]
    simp [hlog.ne']
