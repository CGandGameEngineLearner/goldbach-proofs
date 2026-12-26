import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Cuts.Refute08598c8b7387a23054cda1c7 : ¬ ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 3 * (3 + (e i).natAbs) = 9 + 3 * (e i).natAbs ∧ Nat.choose (3 + (e i).natAbs) 2 = 3 + 2 * (e i).natAbs) ∧ (∑ i, ((3 * (3 + (e i).natAbs) : ℕ) : ℝ)) = 9 * (u.d : ℝ) + 3 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro claim
  obtain ⟨Y,hY⟩ := exists_nat_gt (max (Real.exp 1e100) (stepsAux 1 : ℝ))
  obtain ⟨t,ht⟩ := exists_nat_gt (max (Real.exp 1e100) ((Y : ℝ) ^ (1e-8 : ℝ)⁻¹))
  have he := (max_lt_iff.mp hY).1.le
  have hs : stepsAux 1 ≤ Y := by exact_mod_cast (max_lt_iff.mp hY).2.le
  have hpow : (Y : ℝ) ≤ (t : ℝ) ^ (1e-8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) (max_lt_iff.mp ht).2.le
      (by norm_num : (0:ℝ) ≤ 1e-8)
    rwa [← Real.rpow_mul (by positivity),inv_mul_cancel₀ (by norm_num : (1e-8:ℝ) ≠ 0),Real.rpow_one] at h
  let u : ParamV := ⟨⟨t,(max_lt_iff.mp ht).1.le⟩,1,Y,t,by decide,(mul_one t).symm,he,hpow,hs⟩
  have hdim : 0 < u.d := pow_pos (by decide : 0 < (2:ℕ)) _
  let i : Fin u.d := ⟨0,hdim⟩
  let e : Fin u.d → ℤ := fun _ => 1
  have edge : Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e := by
    refine ⟨fun _ => by simp [e],fun k => ?_⟩
    have bad : (1 : ℤ) = 0 := congrFun k i
    exact one_ne_zero bad
  have bad := ((claim edge).1 i).2
  exact (by decide : ¬ Nat.choose (3+1) 2 = 3+2*1) bad
