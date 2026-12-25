import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarParamMono : ((∀ {S X : Type} (k k' : ℕ), k ≤ k' → ∀ (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k' L t) ∧ (∀ {S X : Type} (k k' r r' : ℕ), k ≤ k' → r ≤ r' → ∀ (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k' r' L t) ∧ (∀ {S X Y : Type} (b k k' r r' : ℕ), k ≤ k' → r ≤ r' → ∀ (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k' r' L t M u)) := by
  have hpure : ∀ {S X : Type} (k k' : ℕ), k ≤ k' → ∀ (L : Layout S X) (t : X → ℚ),
      Pure k L t → Pure k' L t := by
    intro S X k k' hk L t h
    obtain ⟨f, hat, hsmall, hprod⟩ := h
    refine ⟨f, hat, fun s x => ?_, hprod⟩
    obtain ⟨habs, a, ha⟩ := hsmall s x
    refine ⟨habs.trans (pow_le_pow_right₀ (by norm_num) hk),
      a * 2 ^ (k' - k), ?_⟩
    have hpow : (2 : ℚ) ^ k' = (2 : ℚ) ^ k * (2 : ℚ) ^ (k' - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hpow, ← mul_assoc, ha]
    push_cast
    ring
  have hmix : ∀ {S X : Type} (k k' r r' : ℕ), k ≤ k' → r ≤ r' →
      ∀ (L : Layout S X) (t : X → ℚ), Mixture k r L t → Mixture k' r' L t := by
    intro S X k k' r r' hk hr L t h
    obtain ⟨I, inst, z, hcard, hz, hsum⟩ := h
    exact ⟨I, inst, z,
      hcard.trans (Nat.pow_le_pow_right (by norm_num) hr),
      fun i => hpure k k' hk L (z i) (hz i), hsum⟩
  refine ⟨hpure, hmix, ?_⟩
  intro S X Y b k k' r r' hk hr L t M u h
  obtain ⟨f, hf, herr⟩ := h
  exact ⟨f, hmix k k' r r' hk hr (L.prod M) f hf, herr⟩
