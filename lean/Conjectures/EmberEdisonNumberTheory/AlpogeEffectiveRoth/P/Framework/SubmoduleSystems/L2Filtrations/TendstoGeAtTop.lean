module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem monotoneId : PrimesPminLogPminData id := ⟨monotone_id, 1, fun a => by simp⟩

theorem maxGt_4 (A : ℝ≥0) : PrimesPminLogPminData fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem lipschitzWithGtMax_2 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem maxIdentity_43 (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem addMemIcc_3 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem addGt_91 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : PrimesPminLogPminData fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := addMemIcc_3 hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem distEqIntegral (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x : L2Filtration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.rankMeasure := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [dist_sq_eq_integral_sq_sub, measureIdentity_10, measureIdentity_12, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem distEqIntegral_5 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.rankMeasure := by
  simpa only [monotoneIdEqX, id_eq] using distEqIntegral id φ monotoneId h x

theorem lipschitzWithInProof_4 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : L2Filtration L → L2Filtration L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_sq_eq_integral_sq_sub, dist_sq_eq_integral_sq_sub, measureIdentity_10, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((memLpGtMeasure x y).sub (memLpGtMeasure_2 x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem lipschitzWithGtLam (A : ℝ≥0) : LipschitzWith 1 (truncate A : L2Filtration L → L2Filtration L) := by
  rw [show (truncate A : L2Filtration L → L2Filtration L) = comp _ (maxGt_4 A) from funext (stepIdentityLeMaxLeftEq A _)]
  exact lipschitzWithInProof_4 _ (lipschitzWithGtMax_2 A)

theorem distEqMax (A : ℝ≥0) (x : L2Filtration L) : dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure := by
  rw [stepIdentityLeMaxLeftEq A (maxGt_4 A), distEqIntegral_5]
  simp only [maxIdentity_43]

theorem dLeReal {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem distLeMul {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) : dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) := by
  rw [inlBoundIdentity hδ (addGt_91 hδ θ), ← rankMeasure_univ x]
  refine dLeReal hδ.le (distEqIntegral_5 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := addMemIcc_3 hδ θ a
  rwa [abs_of_nonneg h₁]

theorem distLeMul_4 {x y : L2Filtration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.shift δ) (h₂ : y ≤ x.shift δ) :
    dist x y ≤ δ * √(totalRank L) := by
  have up := addBound_217 h₁
  have down := addBound_217 h₂
  rw [measureIdentity_8 x y] at down
  rw [← measureIdentity_5 x y]
  refine dLeReal hδ (dist_sq_eq_integral_sq_sub x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendstoGeAtTop (x : L2Filtration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.rankMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (memLpInProof x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← distEqMax, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
