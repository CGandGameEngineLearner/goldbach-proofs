import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

open Conjectures.Bsd.ShaAvArenaV2

theorem Conjectures.Bsd.ShaAvArenaTagHoriz : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + (∑ i, ((b : ℤ) * e i) • q i) + z) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q₁ q₂ : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u), Conjectures.Bsd.ShaAvArenaV2.horizV (q₁ + q₂) x = Conjectures.Bsd.ShaAvArenaV2.horizV q₁ x + Conjectures.Bsd.ShaAvArenaV2.horizV q₂ x) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q 0 x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + z) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV 0 e x z b = z ∧ Conjectures.Bsd.ShaAvArenaV2.horizV (0 : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) x = 0) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, |e i| ≤ 1) ∧ ∃ i, e i ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u q e x z b
    simp only [tagV, horizV, add_smul, Finset.sum_add_distrib]
  · intro u q₁ q₂ x
    simp [horizV, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro u q x z b
    simp [tagV, horizV]
  · intro u e x z b
    simp [tagV, horizV]
  · intro u e he
    refine ⟨he.1, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he.2
    exact ⟨i, by simpa using hi⟩
