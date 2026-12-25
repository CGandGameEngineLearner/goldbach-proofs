import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagHoriz

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaTagShift : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q₁ q₂ : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV (q₁ + q₂) e x z b = Conjectures.Bsd.ShaAvArenaV2.tagV q₁ e x z b + Conjectures.Bsd.ShaAvArenaV2.horizV q₂ x + (∑ i, ((b : ℤ) * e i) • q₂ i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q (-e) x z b + Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + Conjectures.Bsd.ShaAvArenaV2.horizV q x + (z + z)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z w : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q e x (z + w) b = Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b + w) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u), Conjectures.Bsd.ShaAvArenaV2.horizV (-q) x = -Conjectures.Bsd.ShaAvArenaV2.horizV q x ∧ Conjectures.Bsd.ShaAvArenaV2.horizV (q + q) x = Conjectures.Bsd.ShaAvArenaV2.horizV q x + Conjectures.Bsd.ShaAvArenaV2.horizV q x) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV (-e) ∧ (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) ∧ (∑ i, |e i|) ≤ (u.d : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u q₁ q₂ e x z b
    rw [Conjectures.Bsd.ShaAvArenaTagHoriz.1 (q₁ + q₂) e x z b,
      Conjectures.Bsd.ShaAvArenaTagHoriz.1 q₁ e x z b,
      Conjectures.Bsd.ShaAvArenaTagHoriz.2.1 q₁ q₂ x]
    have hsum : (∑ i, ((b : ℤ) * e i) • (q₁ + q₂) i) =
        (∑ i, ((b : ℤ) * e i) • q₁ i) + (∑ i, ((b : ℤ) * e i) • q₂ i) := by
      simp [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [hsum]
    abel
  · intro u q e x z b
    rw [Conjectures.Bsd.ShaAvArenaTagHoriz.1 q (-e) x z b,
      Conjectures.Bsd.ShaAvArenaTagHoriz.1 q e x z b]
    have hsum : (∑ i, ((b : ℤ) * (-e) i) • q i) =
        -(∑ i, ((b : ℤ) * e i) • q i) := by
      simp [Pi.neg_apply, mul_neg, neg_smul, Finset.sum_neg_distrib]
    rw [hsum]
    abel
  · intro u q e x z w b
    rw [Conjectures.Bsd.ShaAvArenaTagHoriz.1 q e x (z + w) b,
      Conjectures.Bsd.ShaAvArenaTagHoriz.1 q e x z b]
    abel
  · intro u q x
    refine ⟨?_, Conjectures.Bsd.ShaAvArenaTagHoriz.2.1 q q x⟩
    simp [horizV, Pi.neg_apply, neg_smul, smul_neg, Finset.sum_neg_distrib]
  · intro u e he
    refine ⟨⟨fun i => by simpa using he.1 i, ?_⟩, fun i => ?_, ?_⟩
    · intro h
      apply he.2
      funext i
      have hi := congrFun h i
      simpa using hi
    · have h := abs_le.mp (he.1 i)
      omega
    · calc (∑ i, |e i|) ≤ ∑ _i : Fin u.d, (1 : ℤ) :=
            Finset.sum_le_sum (fun i _ => he.1 i)
        _ = (u.d : ℤ) := by simp
