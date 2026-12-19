module

public import EHP.PowerCutoffError
public import EHP.PolynomialSublevelBound

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric Finset

namespace EHP

theorem centered_cutoff_shell (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ T : ℝ, B≤T → ∀ z : ℂ,
      ¬ (‖p.eval z‖≤T^p.natDegree ↔ ‖z‖≤T) → |‖z‖-T|≤A/T := by
  classical
  let C : ℝ := 1+∑ j ∈ range p.natDegree, ‖p.coeff j‖
  have hC : 0<C := by dsimp [C]; positivity
  have hcoeff (j : ℕ) (hj : j<p.natDegree) : ‖p.coeff j‖≤C := by
    have hh := single_le_sum (fun i hi => norm_nonneg (p.coeff i)) (mem_range.mpr hj)
    dsimp [C]
    linarith
  have hcompact := (isCompact_closedBall (0:ℂ) 1).image p.continuous
  obtain ⟨B,hB,hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  let A : ℝ := ((p.natDegree:ℝ)-1)*C
  have hnR : (2:ℝ)≤p.natDegree := by exact_mod_cast hn
  have hA : 0<A := mul_pos (by linarith) hC
  refine ⟨A,max 2 (B+1),hA,by positivity,?_⟩
  intro T hT z hz
  have hT2 : 2≤T := (le_max_left _ _).trans hT
  have hBT : B+1≤T := (le_max_right _ _).trans hT
  have hTpow : T≤T^p.natDegree := by
    have hh := pow_le_pow_right₀ (by linarith : 1≤T) (by omega : 1≤p.natDegree)
    simpa only [pow_one] using hh
  have hz1 : 1<‖z‖ := by
    by_contra h
    have hzle : ‖z‖≤1 := le_of_not_gt h
    have hnorm : ‖p.eval z‖≤B := hbound _ ⟨z,by simpa only [mem_closedBall,dist_zero_right] using hzle,rfl⟩
    apply hz
    constructor
    · intro _
      linarith
    · intro _
      exact hnorm.trans (by linarith)
  have he : |‖p.eval z‖-‖z‖^p.natDegree|≤A*‖z‖^(p.natDegree-2) := by
    have hh := (centered_polynomial_tail_bounds p hp hn hc C hC.le hcoeff z hz1.le).1
    have hnorm := abs_norm_sub_norm_le (p.eval z) (z^p.natDegree)
    rw [norm_pow] at hnorm
    exact hnorm.trans hh
  apply power_cutoff_radius_error p.natDegree hn A ‖z‖ T ‖p.eval z‖
    (by linarith) (by linarith) he
  by_cases hpz : ‖p.eval z‖≤T^p.natDegree
  · left
    refine ⟨hpz,?_⟩
    by_contra ht
    apply hz
    exact ⟨fun _ => le_of_not_ge ht,fun _ => hpz⟩
  · right
    refine ⟨(lt_of_not_ge hpz).le,?_⟩
    by_contra ht
    apply hz
    exact ⟨fun h => (hpz h).elim,fun h => (ht h).elim⟩

end EHP
