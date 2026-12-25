module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def distInProof_2 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem bIdentity_6 {n : X} {b : ℝ} (h : Tendsto (distInProof_2 γ n) atTop (𝓝 b)) : limUnderAtTop γ n = b := h.limUnder_eq

theorem distEqGt {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    limUnderAtTop (fun t => g (γ t)) (g n) = limUnderAtTop γ n := by
  simp only [limUnderAtTop, hg.dist_eq]

theorem tendstoGeAtTop_2 (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem lamEqZero (γ : ℝ≥0 → X) : limUnderAtTop γ (γ 0) = 0 :=
  bIdentity_6 (tendsto_const_nhds.congr fun t => by rw [distInProof_2, sub_self, zero_div])

theorem distSelfZeroMulGt (p : X) : DistLimUnderCondition (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem valueEqZero_333 (p n : X) : limUnderAtTop (fun _ => p) n = 0 :=
  bIdentity_6 ((tendstoGeAtTop_2 (-dist n p ^ 2)).congr fun t => by simp [distInProof_2])

theorem DistLimUnderCondition.distIdentity_46 (h : DistLimUnderCondition γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [IsCompleteCAT0 X]

theorem DistLimUnderCondition.plusTransLeEq (h : DistLimUnderCondition γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = geodesicPoint (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_sq_geodesicPoint_le (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.distIdentity_46, h.distIdentity_46, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem DistLimUnderCondition.antitoneOnGeDist (h : DistLimUnderCondition γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_sq_geodesicPoint_le (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.plusTransLeEq hst ht, h.distIdentity_46] at cn
  simp only [distInProof_2, h.distIdentity_46, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [IsCompleteCAT0 X] in
theorem DistLimUnderCondition.distBound_219 (h : DistLimUnderCondition γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have triImpl := dist_triangle n (γ 0) (γ t)
  rw [h.distIdentity_46] at triImpl
  have sq := pow_le_pow_left₀ dist_nonneg triImpl 2
  rw [distInProof_2, h.distIdentity_46, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem DistLimUnderCondition.distBound_217 (h : DistLimUnderCondition γ c) (n : X) : Tendsto (distInProof_2 γ n) atTop (𝓝 (limUnderAtTop γ n)) ∧
    ∀ t, 0 < t → limUnderAtTop γ n ≤ distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.antitoneOnGeDist n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.distBound_219 n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (distInProof_2 γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendstoGeAtTop_2 (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [bIdentity_6 lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.antitoneOnGeDist n ht (ht.trans_le hs) hs

theorem DistLimUnderCondition.tendstoDist (h : DistLimUnderCondition γ c) (n : X) : Tendsto (distInProof_2 γ n) atTop (𝓝 (limUnderAtTop γ n)) :=
  (h.distBound_217 n).1

theorem DistLimUnderCondition.distBound_127 (h : DistLimUnderCondition γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * limUnderAtTop γ n := by
  have := (h.distBound_217 n).2 1 one_pos
  rw [distInProof_2, h.distIdentity_46, NNReal.coe_one] at this
  linarith

theorem DistLimUnderCondition.subLeDist_30 (h : DistLimUnderCondition γ c) (h' : DistLimUnderCondition γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (limUnderAtTop γ n - limUnderAtTop γ' n) - (limUnderAtTop γ n' - limUnderAtTop γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendstoDist n).sub (h'.tendstoDist n)).sub
    ((h.tendstoDist n').sub (h'.tendstoDist n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := distBound_4 n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [distInProof_2, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem DistLimUnderCondition.subLeDist_24 (h : DistLimUnderCondition γ c) (h' : DistLimUnderCondition γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(limUnderAtTop γ n - limUnderAtTop γ' n) - (limUnderAtTop γ n' - limUnderAtTop γ' n')| ≤ D * dist n n' := by
  have h₁ := h.subLeDist_30 h' hD n n'
  have h₂ := h.subLeDist_30 h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem DistLimUnderCondition.subLeDist_11 (h : DistLimUnderCondition γ c) (n n' : X) : |limUnderAtTop γ n - limUnderAtTop γ n'| ≤ c * dist n n' := by
  simpa only [valueEqZero_333, sub_zero] using h.subLeDist_24 (distSelfZeroMulGt (γ 0))
    (fun t => by rw [dist_comm, h.distIdentity_46]) n n'

theorem DistLimUnderCondition.continuousGt_3 (h : DistLimUnderCondition γ c) : Continuous (limUnderAtTop γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.subLeDist_11 n n').continuous

theorem DistLimUnderCondition.mulIdentity_315 (h : DistLimUnderCondition γ c) (ξ : ℝ≥0) (n : X) : limUnderAtTop (fun t => γ (t * ξ)) n = ξ * limUnderAtTop γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, valueEqZero_333, NNReal.coe_zero, zero_mul]
  have hAevalIffEval : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hAevalIffEval
  refine bIdentity_6 ((((h.tendstoDist n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [distInProof_2, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end IsCompleteCAT0
end ArithmeticProofFramework
