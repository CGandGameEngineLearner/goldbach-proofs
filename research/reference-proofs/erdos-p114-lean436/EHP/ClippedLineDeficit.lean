module

public import EHP.AffineCrofton
public import EHP.ClippedCircleLengthConvergence

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate

namespace EHP

theorem lineThroughZero_clip_eq_segment (a : ℂ) (ha : ‖a‖ = 1)
    (R : ℝ) :
    circleThroughZero a 0 ∩ closedBall 0 R =
      (fun s : ℝ => conj a * (s : ℂ)) '' Icc (-R) R := by
  have hmul : a * conj a = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, ha]
    norm_num
  have hmul' : conj a * a = 1 := by rw [mul_comm]; exact hmul
  ext w
  constructor
  · rintro ⟨hw, hR⟩
    have him : (a * w).im = 0 := by
      change (0 : ℝ) * ‖w‖ ^ 2 = 2 * (a * w).im at hw
      linarith
    have hre : ((a * w).re : ℂ) = a * w :=
      Complex.ext rfl (by simp only [ofReal_im, him])
    refine ⟨(a * w).re, ?_, ?_⟩
    · apply abs_le.mp
      calc
        |(a * w).re| ≤ ‖a * w‖ := abs_re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, ha, one_mul]
        _ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR
    · dsimp only
      rw [hre, ← mul_assoc, hmul', one_mul]
  · rintro ⟨s, hs, rfl⟩
    constructor
    · change (0 : ℝ) * ‖conj a * (s : ℂ)‖ ^ 2 = 2 * (a * (conj a * (s : ℂ))).im
      rw [← mul_assoc, hmul, one_mul, ofReal_im]
      ring
    · simpa only [mem_closedBall, dist_zero_right, norm_mul, norm_conj, ha,
        one_mul, norm_real, Real.norm_eq_abs] using abs_le.mpr hs

theorem clippedCircle_zero_eq_affineLineTruncation (p : ℂ[X])
    (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    clippedCircleInverse p a 0 (R ^ p.natDegree) = affineLineTruncation p 0 (conj a) R := by
  have he : clippedCircleInverse p a 0 (R ^ p.natDegree) =
      p.eval ⁻¹' (circleThroughZero a 0 ∩ closedBall 0 (R ^ p.natDegree)) := by
    ext z
    simp only [clippedCircleInverse, mem_ofPred_eq, mem_preimage, mem_inter_iff,
      mem_closedBall, dist_zero_right]
  rw [he, lineThroughZero_clip_eq_segment a ha]
  simp only [affineLineTruncation, zero_add]

theorem clippedCircle_zero_length_lt_top (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree)) < ⊤ := by
  rw [clippedCircle_zero_eq_affineLineTruncation p a ha]
  obtain ⟨q, _, hdeg, hlen⟩ := normalize_affine_line p hp hn 0 (conj a) (by simpa using ha)
  rw [← hlen R]
  exact inverse_line_segment_length_lt_top q (by simpa only [hdeg] using hn) _ _

/-- The difference of clipped line lengths tends to the difference of
the actual target-truncation deficits; all constants cancel exactly. -/
theorem tendsto_clippedLine_length_difference (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 0 < p.natDegree) (hd : q.natDegree = p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) :
    Tendsto (fun R : ℝ =>
      (μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree))).toReal -
      (μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a) - affineLineDeficit q 0 (conj a))) := by
  have Hp := tendsto_affineLineDeficit p hp hn 0 (conj a) (by simpa using ha)
  have Hq := tendsto_affineLineDeficit q hq (by rwa [hd]) 0 (conj a) (by simpa using ha)
  have H := Hp.sub Hq
  apply H.congr'
  apply Eventually.of_forall
  intro R
  dsimp only
  have heq : clippedCircleInverse q a 0 (R ^ p.natDegree) =
      affineLineTruncation q 0 (conj a) R := by
    rw [← hd]
    exact clippedCircle_zero_eq_affineLineTruncation q a ha R
  rw [heq, clippedCircle_zero_eq_affineLineTruncation p a ha, hd]
  ring

end EHP
