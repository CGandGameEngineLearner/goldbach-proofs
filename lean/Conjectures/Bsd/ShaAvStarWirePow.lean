import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureWireVal
import Conjectures.Bsd.ShaAvStarValComapTpow
import Conjectures.Bsd.ShaAvStarValRespectsBridge

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarWirePow : ((∀ {S X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S) (m : ℕ), p.price.val ((Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b X).pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) m) = (((m : ℝ) * p.d a b * Real.log (Fintype.card X : ℝ)) : WithBot ℝ)) ∧ (∀ {S X : Type} [Fintype X] [Nonempty X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S) (m : ℕ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice ((Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b X).pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) m) = (m : ℝ) * (p.d a b * Real.log (Fintype.card X : ℝ))) ∧ (∀ {S X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c d : S), p.price.val ((Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b X).prod (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c d Y)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire Y ℚ)) = ((p.d a b * Real.log (Fintype.card X : ℝ) + p.d c d * Real.log (Fintype.card Y : ℝ)) : WithBot ℝ)) ∧ (∀ {S : Type} [Finite S] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c d : S) (m : ℕ), 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison ((Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire a b (Fin 2)).pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) m) ((Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c d (Fin 2)).pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) m) → p.d a b ≤ p.d c d)) := by
  classical
  have hpow : ∀ {S X : Type} [Fintype X] [Nonempty X] (p : MPrice S)
      (a b : S) (m : ℕ), p.price.val ((Layout.wire a b X).pow m)
        (tpow (wire X ℚ) m) =
        (((m : ℝ) * p.d a b * Real.log (Fintype.card X : ℝ)) : WithBot ℝ) := by
    intro S X _ _ p a b m
    rw [Conjectures.Bsd.ShaAvStarValComapTpow.2.1 p.price
      (Layout.wire a b X) (wire X ℚ) m,
      Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 p a b]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ih]
      simp only [← WithBot.coe_mul, ← WithBot.coe_add]
      congr 1
      push_cast
      ring
  refine ⟨hpow, ?_, ?_, ?_⟩
  · intro S X _ _ p a b m
    unfold FlexPrice.real
    rw [hpow p a b m]
    simp [mul_assoc]
  · intro S X Y _ _ _ _ p a b c d
    rw [p.price.val_tmul, Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 p a b,
      Conjectures.Bsd.ShaAvStarPureWireVal.2.2.1 p c d]
  · intro S _ p a b c d m hm h
    have hval := Conjectures.Bsd.ShaAvStarValRespectsBridge.2.2.1 p h
    rw [hpow p a b m, hpow p c d m] at hval
    simp only [Fintype.card_fin, Nat.cast_ofNat, ← WithBot.coe_mul] at hval
    have hle' : (m : ℝ) * p.d a b * Real.log 2 ≤
        (m : ℝ) * p.d c d * Real.log 2 := WithBot.coe_le_coe.mp hval
    have hpos : (0 : ℝ) < (m : ℝ) * Real.log 2 :=
      mul_pos (by exact_mod_cast hm) (Real.log_pos (by norm_num))
    have hle'' : p.d a b * ((m : ℝ) * Real.log 2) ≤
        p.d c d * ((m : ℝ) * Real.log 2) := by
      have := hle'
      ring_nf at this ⊢
      linarith
    exact le_of_mul_le_mul_right hle'' hpos
