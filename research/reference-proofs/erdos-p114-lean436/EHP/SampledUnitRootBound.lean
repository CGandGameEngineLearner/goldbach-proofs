module

public import EHP.SampledSourceDiskLimit
public import EHP.SampledDiskError
public import EHP.RootEnergyExhaustion

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

def sampledErrorBound (m k : ℕ) : ℝ :=
  2*Real.pi*(m:ℝ)*
    (1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi+
      4*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
        ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/
        (2*((m+k:ℕ):ℝ)-1)*(95/117:ℝ)^(m+k))

theorem sampledErrorBound_nonneg (m k : ℕ) (hm : 0<m) (hk : 0<k) :
    0≤sampledErrorBound m k := by
  have hα := sampledSine_upper_error_nonneg k hk
  have hβ := sampledSine_lower_error_nonneg k hk
  have hmk : (1:ℝ)≤((m+k:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤m+k)
  have hd : 0<2*((m+k:ℕ):ℝ)-1 := by linarith
  unfold sampledErrorBound
  positivity

theorem sampled_root_energy_disk_bound_of_error (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (k : ℕ) (hk : 0<k) (ψ T K : ℝ) (hT : 0<T)
    (herr : (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤ K) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
      2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+
        K := by
  have hroot := root_energy_disk_bound p hp.ne_zero ξ hξ T hT
  have hi := sampled_density_integrable p hp.ne_zero k hk ψ T hT
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 T hT
  have he : (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi))=
      (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))-
      (2/Real.pi)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hV.mul_const _),integral_mul_const,mul_comm]
  rw [he] at herr
  have hcalc (a b c d K : ℝ) (h₁ : a≤d-b/Real.pi)
      (h₂ : (1/2:ℝ)*(c-2/Real.pi*b)≤K) : a≤d-(1/2:ℝ)*c+K := by
    ring_nf at h₁ h₂ ⊢
    linarith
  exact hcalc _ _ _ _ _ hroot herr

theorem sampled_root_energy_disk_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ T : ℝ) (hT : 2≤T) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
      2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+
        sampledErrorBound p.natDegree k := by
  apply sampled_root_energy_disk_bound_of_error p hp ξ hξ k hk ψ T _ (by linarith)
  exact sampled_disk_error_bound p hp hn ξ hξ hunit k hk ψ T hT

theorem root_energy_le_of_sampled_disk_bounds (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ K : ℝ)
    (hKdisk : ∀ T : ℝ, 2≤T →
      (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
        2*(p.natDegree:ℝ)*T - (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T,
          ‖p.derivative.eval z/p.eval z‖ * sampledSine k
            (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))+K) :
    weightedRootEnergy ξ (fun _ => 1) ≤
      ENNReal.ofReal ((sampledLineDeficit p k ψ).toReal+K) ∧
      0 ≤ (sampledLineDeficit p k ψ).toReal+K := by
  let D := (sampledLineDeficit p k ψ).toReal
  have hlim := (sampled_source_disk_limit p hp hn hc ξ hξ hunit k hk ψ).add_const K
  have hR (R : ℝ) (hR : 0<R) :
      (∫ z in closedBall (0:ℂ) R, rootTriangleDefect ξ z)/Real.pi≤D+K := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (max 2 R)] with T hT
    have h2T : 2≤T := (le_max_left _ _).trans hT
    have hRT : R≤T := (le_max_right _ _).trans hT
    have hi := rootTriangleDefect_integrable_disk ξ 0 T (by linarith)
    have hm := setIntegral_mono_set hi
      (Eventually.of_forall (fun z => rootTriangleDefect_nonneg ξ z))
      (Eventually.of_forall (closedBall_subset_closedBall hRT))
    exact (div_le_div_of_nonneg_right hm Real.pi_pos.le).trans
      (hKdisk T h2T)
  have hnon : 0 ≤ ∫ z in closedBall (0:ℂ) 1, rootTriangleDefect ξ z :=
    integral_nonneg (fun z => rootTriangleDefect_nonneg ξ z)
  exact ⟨weightedRootEnergy_le_of_disk_bounds ξ (D+K) hR,
    (div_nonneg hnon Real.pi_pos.le).trans (hR 1 zero_lt_one)⟩

theorem root_energy_le_sampled_unit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    weightedRootEnergy ξ (fun _ => 1) ≤
      sampledLineDeficit p k ψ+ENNReal.ofReal (sampledErrorBound p.natDegree k) := by
  have hfin := (sampled_target_truncation_limit p hp (by omega) hc k hk ψ).1
  have hh := (root_energy_le_of_sampled_disk_bounds p hp hn hc ξ hξ hunit k hk ψ
    (sampledErrorBound p.natDegree k)
    (sampled_root_energy_disk_bound p hp (by omega) ξ hξ hunit k hk ψ)).1
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (sampledErrorBound_nonneg _ _ (by omega) hk),
    ENNReal.ofReal_toReal hfin.ne] at hh

end EHP
