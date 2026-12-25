import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarValScaleApi : ((∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (c : ℚ) (t : X → ℚ), c ≠ 0 → p.val L (c • t) = p.val L t) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), p.val L (-t) = p.val L t) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (c : ℚ) (t : X → ℚ), c ≠ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L (c • t) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L t) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L (-t) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L t) ∧ (∀ {S X Y : Type} [Finite X] [Finite Y] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (c : ℚ) (t : X → ℚ) (u : Y → ℚ), c ≠ 0 → p.val (L.prod N) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul (c • t) u) = p.val (L.prod N) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t u)) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (c : ℚ) (t : X → ℚ), c ≠ 0 → (p.val L (c • t) ≤ 0 ↔ p.val L t ≤ 0))) := by
  have hval_smul : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (c : ℚ) (t : X → ℚ),
      c ≠ 0 → p.val L (c • t) = p.val L t := by
    intro S X _ W p L c t hc
    rw [p.val_smul]
    have hv : trivAV ℚ c = 1 := by simp [trivAV, hc]
    rw [hv]
    have hlog : logBot (1 : ℝ) = 0 := by simp [logBot]
    rw [hlog, zero_add]
  have hval_neg : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (t : X → ℚ),
      p.val L (-t) = p.val L t := by
    intro S X _ W p L t
    have hneg : (-t) = (-1 : ℚ) • t := by
      funext x
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hneg]
    exact hval_smul p L (-1) t (by norm_num)
  have hreal_smul : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (c : ℚ) (t : X → ℚ),
      c ≠ 0 → FlexPrice.real p.toFlexPrice L (c • t) =
        FlexPrice.real p.toFlexPrice L t := by
    intro S X _ W p L c t hc
    unfold FlexPrice.real
    rw [hval_smul p L c t hc]
  have hreal_neg : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (t : X → ℚ),
      FlexPrice.real p.toFlexPrice L (-t) =
        FlexPrice.real p.toFlexPrice L t := by
    intro S X _ W p L t
    unfold FlexPrice.real
    rw [hval_neg p L t]
  have hval_tmul_smul : ∀ {S X Y : Type} [Finite X] [Finite Y]
      {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) (L : Layout S X)
      (N : Layout S Y) (c : ℚ) (t : X → ℚ) (u : Y → ℚ), c ≠ 0 →
      p.val (L.prod N) (tmul (c • t) u) =
        p.val (L.prod N) (tmul t u) := by
    intro S X Y _ _ W p L N c t u hc
    have htmul : tmul (c • t) u = c • tmul t u := by
      funext q
      simp only [tmul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [htmul]
    exact hval_smul p (L.prod N) c (tmul t u) hc
  have hval_smul_le : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (c : ℚ) (t : X → ℚ),
      c ≠ 0 → (p.val L (c • t) ≤ 0 ↔ p.val L t ≤ 0) := by
    intro S X _ W p L c t hc
    rw [hval_smul p L c t hc]
  exact ⟨hval_smul, hval_neg, hreal_smul, hreal_neg, hval_tmul_smul,
    hval_smul_le⟩
