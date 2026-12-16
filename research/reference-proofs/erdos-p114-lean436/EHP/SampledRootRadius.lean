module

public import EHP.SampledUnitRootBound
public import EHP.SampledScaling
public import EHP.WeightedRootSimilarity

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem root_energy_le_sampled_unit_of_degree {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hm : 2≤m) (hdeg : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    weightedRootEnergy ξ (fun _ => 1)≤
      sampledLineDeficit p k ψ+ENNReal.ofReal (sampledErrorBound m k) := by
  subst m
  exact root_energy_le_sampled_unit p hp hm hc ξ hξ hunit k hk ψ

theorem weightedRootEnergy_constant (m : ℕ) (a : ℂ) :
    weightedRootEnergy (fun _ : Fin m => a) (fun _ => 1)=0 := by
  have he (z : ℂ) : weightedRootDefect (fun _ : Fin m => a) (fun _ => 1) z=0 := by
    simp [weightedRootDefect,nsmul_eq_mul]
  simp only [weightedRootEnergy,he,ENNReal.ofReal_zero,lintegral_zero,mul_zero]

theorem root_energy_le_sampled_radius (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (R : ℝ) (hR : 0≤R)
    (hbound : ∀ j, ‖ξ j‖≤R) (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    weightedRootEnergy ξ (fun _ => 1)≤
      sampledLineDeficit p k ψ+ENNReal.ofReal (R*sampledErrorBound p.natDegree k) := by
  rcases hR.eq_or_lt with hR | hR
  · have hzero : ξ=fun _ => 0 := by
      funext j
      exact norm_eq_zero.mp (le_antisymm (by simpa only [← hR] using hbound j) (norm_nonneg _))
    rw [hzero,weightedRootEnergy_constant]
    exact zero_le
  · let q := p.scaleRoots ((R⁻¹:ℝ):ℂ)
    let η := fun j : Fin p.natDegree => ((R⁻¹:ℝ):ℂ)*ξ j
    have hs : ((R⁻¹:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne')
    have hq : q.Monic := (monic_scaleRoots_iff _).mpr hp
    have hd : q.natDegree=p.natDegree := natDegree_scaleRoots _ _
    have hη : (List.ofFn η : Multiset ℂ)=q.roots := root_enumeration_scaleRoots p ξ hξ _ hs
    have hηunit : ∀ j, ‖η j‖≤1 := by
      intro j
      dsimp only [η]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hR).le]
      calc
        _ ≤ R⁻¹*R := mul_le_mul_of_nonneg_left (hbound j) (inv_pos.mpr hR).le
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hh := root_energy_le_sampled_unit_of_degree q hq hn hd
      (centered_scaleRoots p hc _) η hη hηunit k hk ψ
    dsimp only [q,η] at hh
    rw [weightedRootEnergy_positive_scale ξ (fun _ => 1) R⁻¹ (inv_pos.mpr hR),
      sampledLineDeficit_scaleRoots_positive p R⁻¹ (inv_pos.mpr hR)] at hh
    have he : ENNReal.ofReal R*ENNReal.ofReal R⁻¹=1 := by
      rw [← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one]
    have hmul : ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*weightedRootEnergy ξ (fun _ => 1))≤
        ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*sampledLineDeficit p k ψ+
          ENNReal.ofReal (sampledErrorBound p.natDegree k)) := by gcongr
    simpa only [mul_add,← mul_assoc,he,one_mul,← ENNReal.ofReal_mul hR.le] using hmul

end EHP
