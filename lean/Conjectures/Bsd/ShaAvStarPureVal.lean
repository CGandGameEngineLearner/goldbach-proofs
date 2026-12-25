import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarPureVal : ((∀ {S : Type} {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)), p.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) = 0) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (T : X → ℚ), L.Pure T → p.val L T ≤ 0) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X), p.val L 0 = ⊥)) := by
  have hconst : ∀ {S : Type} {W : Finset S → ℝ} (p : Price W (trivAV ℚ)),
      p.val (Layout.subsingle S PUnit) (fun _ => 1) = 0 := by
    intro S W p
    set L0 : Layout S PUnit := Layout.subsingle S PUnit with hL0
    set T0 : PUnit → ℚ := fun _ => 1 with hT0
    have hpureconst : ∀ {X Y : Type} (A : Layout S X) (B : Layout S Y),
        (A.prod B).Pure (fun _ : X × Y => (1 : ℚ)) := by
      intro X Y A B
      exact ⟨∅, 1, fun _ _ => 1, fun i x y _ => rfl, fun x => by simp⟩
    have hle1 : p.val (L0.prod L0) (tmul T0 T0) ≤ p.val L0 T0 := by
      apply p.mono_kernel (f := fun _ : PUnit × (PUnit × PUnit) => (1 : ℚ))
      · exact hpureconst L0 (L0.prod L0)
      · intro i
        by_cases h : (1 : ℚ) = 0 <;> simp [trivAV, h]
      · intro y
        simp [tmul, hT0]
    have hle2 : p.val L0 T0 ≤ p.val (L0.prod L0) (tmul T0 T0) := by
      apply p.mono_kernel (f := fun _ : (PUnit × PUnit) × PUnit => (1 : ℚ))
      · exact hpureconst (L0.prod L0) L0
      · intro i
        by_cases h : (1 : ℚ) = 0 <;> simp [trivAV, h]
      · intro y
        simp [tmul, hT0]
    rw [p.val_tmul] at hle1 hle2
    have hne : p.val L0 T0 ≠ ⊥ := by
      intro hbot
      have h := p.val_eq_bot.mp hbot
      have := congrFun h PUnit.unit
      simp [hT0] at this
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hr] at hle1 hle2
    have hr0 : r = 0 := by
      have h1 : r + r ≤ r := by exact_mod_cast hle1
      have h2 : r ≤ r + r := by exact_mod_cast hle2
      linarith
    rw [← hr, hr0]
    rfl
  have hpurele : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (T : X → ℚ),
      L.Pure T → p.val L T ≤ 0 := by
    intro S X _ W p L T hT
    obtain ⟨s, c, g, hg, hT'⟩ := hT
    have hle : p.val L T ≤
        p.val (Layout.subsingle S PUnit) (fun _ => (1 : ℚ)) := by
      apply p.mono_kernel (f := fun q : PUnit × X => T q.2)
      · exact ⟨s, c, fun i q => g i q.2,
          fun i x y hrel => hg i x.2 y.2 hrel.2, fun q => hT' q.2⟩
      · intro i
        by_cases h : T i.2 = 0 <;> simp [trivAV, h]
      · intro y
        simp
    rw [hconst p] at hle
    exact hle
  have hzero : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X), p.val L 0 = ⊥ := by
    intro S X _ W p L
    exact p.val_eq_bot.mpr rfl
  exact ⟨hconst, hpurele, hzero⟩
