import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Filter

theorem Conjectures.Bsd.ShaAvStarComparisonZeroLeft : ((∀ {S X : Type} (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L 0) ∧ (∀ {S X Y : Type} (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L 0 M u) ∧ (∀ {S X Y : Type} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L 0 M u)) := by
  have hmix : ∀ {S X : Type} (k r : ℕ) (L : Layout S X), Mixture k r L 0 := by
    intro S X k r L
    exact ⟨Empty, inferInstance, fun i => i.elim, by simp,
      fun i => i.elim, fun x => by simp⟩
  have happ : ∀ {S X Y : Type} (b k r : ℕ) (L : Layout S X) (M : Layout S Y)
      (u : Y → ℚ), Approx b k r L 0 M u := by
    intro S X Y b k r L M u
    refine ⟨0, hmix k r _, fun x => ?_⟩
    have happly : applyK (0 : X × Y → ℚ) u x = 0 := by simp [applyK]
    rw [Pi.zero_apply, happly, sub_self]
    refine ⟨0, ?_⟩
    simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero]
    positivity
  have hcomp : ∀ {S X Y : Type} (L : Layout S X) (M : Layout S Y) (u : Y → ℚ),
      Comparison L 0 M u := by
    intro S X Y L M u c _hc
    refine ⟨0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have htpow : tpow (0 : X → ℚ) n = 0 := by
      funext x
      rw [tpow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (Pi.zero_apply _)
    rw [htpow]
    exact happ (c * n) (0 * n) (n / c) (L.pow n) (M.pow n) (tpow u n)
  exact ⟨hmix, happ, hcomp⟩
