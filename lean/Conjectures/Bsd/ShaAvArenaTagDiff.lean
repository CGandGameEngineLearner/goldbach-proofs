import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagHoriz

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Bsd.ShaAvArenaTagDiff : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z z' : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b - Conjectures.Bsd.ShaAvArenaV2.tagV q e x z' b = z - z' ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b - Conjectures.Bsd.ShaAvArenaV2.tagV q (-e) x z b = (2 : ℤ) • (∑ i, ((b : ℤ) * e i) • q i) ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b + Conjectures.Bsd.ShaAvArenaV2.tagV q (-e) x z' b = (2 : ℤ) • Conjectures.Bsd.ShaAvArenaV2.horizV q x + z + z') ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e f : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q (e - f) x z b = Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b - (∑ i, ((b : ℤ) * f i) • q i) ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q (e + f) x z b = Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b + (∑ i, ((b : ℤ) * f i) • q i) ∧ ((b : ℤ) = 0 → Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + z)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.horizV (-q) x = -Conjectures.Bsd.ShaAvArenaV2.horizV q x ∧ Conjectures.Bsd.ShaAvArenaV2.tagV (-q) e x z b = -Conjectures.Bsd.ShaAvArenaV2.horizV q x - (∑ i, ((b : ℤ) * e i) • q i) + z ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b + Conjectures.Bsd.ShaAvArenaV2.tagV (-q) e x (-z) b = 0))) := by
  obtain ⟨tag,add,_,zero,_⟩ := Conjectures.Bsd.ShaAvArenaTagHoriz
  refine ⟨?_,?_,?_⟩
  · intro u q e x z z' b
    simp only [tag,Pi.neg_apply,mul_neg,neg_smul,Finset.sum_neg_distrib,two_zsmul]
    exact ⟨by abel,by abel,by abel⟩
  · intro u q e f x z b
    simp only [tag,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,sub_smul,add_smul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
    refine ⟨by abel,by abel,fun h => ?_⟩
    simp [h]
  intro u q e x z b
  have neg : horizV (-q) x = -horizV q x := by
    apply eq_neg_of_add_eq_zero_left
    rw [←add,neg_add_cancel]
    exact (zero e x z b).2
  refine ⟨neg,?_⟩
  simp only [tag,neg,Pi.neg_apply,smul_neg,Finset.sum_neg_distrib]
  exact ⟨by abel,by abel⟩
