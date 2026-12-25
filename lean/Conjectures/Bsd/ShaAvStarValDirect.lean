import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarSoftBounds
import Conjectures.Bsd.ShaAvStarPureVal

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarValDirect : ((∀ {S X I : Type} [Finite X] [Fintype I] [Nonempty I] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) {s : Finset S} {L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X} {T : I → X → ℚ}, s.Nonempty → L.supp ⊆ s → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T → (Finset.univ.sup fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) ∧ p.val L (∑ i, T i) ≤ (Finset.univ.sup fun i => p.val L (T i)) + ((W s * Real.log (Fintype.card I : ℝ)) : WithBot ℝ)) ∧ (∀ {S X Y : Type} [Finite X] [Finite Y] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (t : X → ℚ) (u : Y → ℚ), p.val (L.prod N) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t u) = ⊥ ↔ t = 0 ∨ u = 0) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (c : ℚ) (t : X → ℚ), p.val L (c • t) = ⊥ ↔ c = 0 ∨ t = 0) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L 0 = 0) ∧ (∀ {S X Y : Type} [Finite X] [Finite Y] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (t : X → ℚ) (u : Y → ℚ), t ≠ 0 → u ≠ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice (L.prod N) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t u) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L t + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice N u) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), L.Pure t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L t ≤ 0)) := by
  have hsup_le_soft : ∀ {I : Type} [Fintype I] {w : ℝ}, 0 ≤ w →
      ∀ (c : I → WithBot ℝ), Finset.univ.sup c ≤ soft w c :=
    Conjectures.Bsd.ShaAvStarSoftBounds.2.2.1
  have hsoft_le : ∀ {I : Type} [Fintype I] [Nonempty I] {w : ℝ}, 0 ≤ w →
      ∀ (c : I → WithBot ℝ), soft w c ≤
        Finset.univ.sup c +
          ((w * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) :=
    Conjectures.Bsd.ShaAvStarSoftBounds.2.2.2.2
  have hpure_val : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (t : X → ℚ),
      L.Pure t → p.val L t ≤ 0 :=
    Conjectures.Bsd.ShaAvStarPureVal.2.1
  have hdirect : ∀ {S X I : Type} [Finite X] [Fintype I] [Nonempty I]
      {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) {s : Finset S}
      {L : Layout S X} {T : I → X → ℚ}, s.Nonempty → L.supp ⊆ s →
      IsBlock s L T →
      (Finset.univ.sup fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) ∧
        p.val L (∑ i, T i) ≤ (Finset.univ.sup fun i => p.val L (T i)) +
          ((W s * Real.log (Fintype.card I : ℝ)) : WithBot ℝ) := by
    intro S X I _ _ _ W p s L T hs hL hT
    rw [p.direct hs hL hT]
    exact ⟨hsup_le_soft (p.width_nonneg s hs) _,
      hsoft_le (p.width_nonneg s hs) _⟩
  have htmul_bot : ∀ {S X Y : Type} [Finite X] [Finite Y]
      {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) (L : Layout S X)
      (N : Layout S Y) (t : X → ℚ) (u : Y → ℚ),
      p.val (L.prod N) (tmul t u) = ⊥ ↔ t = 0 ∨ u = 0 := by
    intro S X Y _ _ W p L N t u
    rw [p.val_tmul]
    constructor
    · intro h
      by_cases ht : p.val L t = ⊥
      · exact Or.inl (p.val_eq_bot.mp ht)
      · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp ht
        by_cases hu : p.val N u = ⊥
        · exact Or.inr (p.val_eq_bot.mp hu)
        · obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hu
          rw [← ha, ← hb, ← WithBot.coe_add] at h
          simp at h
    · rintro (rfl | rfl)
      · rw [p.val_eq_bot.mpr rfl]
        simp
      · rw [p.val_eq_bot.mpr rfl]
        simp
  have hsmul_bot : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (c : ℚ) (t : X → ℚ),
      p.val L (c • t) = ⊥ ↔ c = 0 ∨ t = 0 := by
    intro S X _ W p L c t
    rw [p.val_smul]
    by_cases hc : c = 0
    · subst hc
      have hv : trivAV ℚ (0 : ℚ) = 0 := by simp [trivAV]
      rw [hv]
      simp [logBot]
    · have hv : trivAV ℚ c = 1 := by simp [trivAV, hc]
      rw [hv]
      have hlog : logBot (1 : ℝ) = 0 := by simp [logBot]
      rw [hlog, zero_add]
      constructor
      · intro h
        exact Or.inr (p.val_eq_bot.mp h)
      · rintro (h | h)
        · exact absurd h hc
        · exact p.val_eq_bot.mpr h
  have hreal_zero : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X),
      FlexPrice.real p.toFlexPrice L 0 = 0 := by
    intro S X _ W p L
    unfold FlexPrice.real
    rw [p.val_eq_bot.mpr rfl]
    rfl
  have hreal_tmul : ∀ {S X Y : Type} [Finite X] [Finite Y]
      {W : Finset S → ℝ} (p : Price W (trivAV ℚ)) (L : Layout S X)
      (N : Layout S Y) (t : X → ℚ) (u : Y → ℚ), t ≠ 0 → u ≠ 0 →
      FlexPrice.real p.toFlexPrice (L.prod N) (tmul t u) =
        FlexPrice.real p.toFlexPrice L t +
          FlexPrice.real p.toFlexPrice N u := by
    intro S X Y _ _ W p L N t u ht hu
    have hvt : p.val L t ≠ ⊥ := fun h => ht (p.val_eq_bot.mp h)
    have hvu : p.val N u ≠ ⊥ := fun h => hu (p.val_eq_bot.mp h)
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hvt
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hvu
    unfold FlexPrice.real
    rw [p.val_tmul, ← ha, ← hb, ← WithBot.coe_add]
    rfl
  have hreal_pure : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (t : X → ℚ),
      L.Pure t → FlexPrice.real p.toFlexPrice L t ≤ 0 := by
    intro S X _ W p L t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [hreal_zero p L]
    · have hv : p.val L t ≠ ⊥ := fun h => ht0 (p.val_eq_bot.mp h)
      obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hv
      have hle : p.val L t ≤ 0 := hpure_val p L t ht
      rw [← ha] at hle
      have ha0 : a ≤ 0 := by
        have h0 : ((0 : ℝ) : WithBot ℝ) = 0 := by simp
        rw [← h0, WithBot.coe_le_coe] at hle
        exact hle
      unfold FlexPrice.real
      rw [← ha]
      exact ha0
  exact ⟨hdirect, htmul_bot, hsmul_bot, hreal_zero, hreal_tmul, hreal_pure⟩
