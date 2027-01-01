import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.CubeMaximal

noncomputable section
namespace FTOD

open Filter Finset MeasureTheory
open scoped Classical

lemma cube_avg_comm (f : Z → ℝ) (M N : ℕ) :
    avg (avg f M) N 0 = avg (avg f N) M 0 := by
  simp only [avg,zero_add,← sum_div]
  rw [sum_comm, div_right_comm]
  simp only [add_comm]

lemma cube_avg_abs (f : Z → ℝ) (x : ℝ) (M : ℕ) :
    |avg f M 0 - x| ≤ avg (fun z => |f z - x|) M 0 := by
  rw [cube_avg_eq,cube_avg_eq]
  have hp : 0 < ((M:ℝ)+1)^3 := by positivity
  have he : avg f M 0 - x = (∑ z ∈ cube M 0, (f z - x)) / ((M:ℝ)+1)^3 := by
    rw [cube_avg_eq,sum_sub_distrib,sum_const,nsmul_eq_mul,cube_card]
    push_cast
    field_simp
  rw [← cube_avg_eq f,he,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le

lemma cube_avg_le (f : Z → ℝ) (x : ℝ) (M : ℕ) (z : Z)
    (h : ∀ u ∈ cube M z, f u ≤ x) :
    avg f M z ≤ x := by
  rw [cube_avg_eq,div_le_iff₀ (by positivity)]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,cube_card]
  push_cast
  exact le_of_eq (mul_comm _ _)

private lemma cube_sum_diff (f : Z → ℝ) (h : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {U V W : Finset Z} (hu : U ⊆ W) (hv : V ⊆ W) :
    (∑ z ∈ U, f z) - (∑ z ∈ V, f z) ≤ (W.card:ℝ) - V.card := by
  have ha := sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => (h x).1)
  have hb : ∑ z ∈ W \ V, f z ≤ ∑ _ ∈ W \ V, (1:ℝ) :=
    sum_le_sum (fun x _ => (h x).2)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hv,
    Nat.cast_sub (card_le_card hv)] at hb
  linarith only [ha,hb,sum_sdiff (f:=f) hv]

def cubeLoss (M N : ℕ) : ℝ :=
  (1 + (M:ℝ)/((N:ℝ)+1))^3 - 1

lemma cubeLoss_zero (M : ℕ) : Tendsto (cubeLoss M) atTop (nhds 0) := by
  have hs : Tendsto (fun N : ℕ => (M:ℝ) / ((N:ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  unfold cubeLoss
  simpa using (((hs.const_add 1).pow 3).sub_const 1)

lemma cube_avg_shift {f : Z → ℝ} (h : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {z : Z} {M : ℕ} (hz : z ∈ cube M 0) (N : ℕ) :
    |avg f N z - avg f N 0| ≤ cubeLoss M N := by
  have hu : cube N z ⊆ cube (M+N) 0 := cube_inside hz le_rfl
  have hv : cube N 0 ⊆ cube (M+N) 0 := cube_inside (cube_center 0 M) le_rfl
  have h₁ := cube_sum_diff f h hu hv
  have h₂ := cube_sum_diff f h hv hu
  simp only [cube_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h₁ h₂
  have hd : 0 < ((N:ℝ)+1)^3 := by positivity
  have he : cubeLoss M N = (((M:ℝ)+N+1)^3 - ((N:ℝ)+1)^3) / ((N:ℝ)+1)^3 := by
    unfold cubeLoss
    field_simp
    ring
  rw [cube_avg_eq,cube_avg_eq,← sub_div,abs_div,abs_of_pos hd,he]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨h₁,h₂⟩) hd.le

lemma cube_avg_compare {f : Z → ℝ} (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (x : ℝ) (M N : ℕ) :
    |avg f N 0 - x| ≤ cubeLoss M N + avg (fun z => |avg f M z - x|) N 0 := by
  refine (abs_sub_le _ (avg (avg f M) N 0) _).trans (add_le_add ?_ (cube_avg_abs _ _ _))
  rw [cube_avg_comm,abs_sub_comm]
  refine (cube_avg_abs _ _ _).trans ?_
  exact cube_avg_le _ _ _ _ (fun _ hz => cube_avg_shift hf hz N)

variable {Ω : Type*} [MeasurableSpace Ω]

def cubeDeviation (f : Ω → Z → ℝ) (x : ℝ) (M : ℕ) (ω : Ω) (z : Z) :=
  |avg (f ω) M z - x|

theorem cube_avg_integrable (μ : Measure Ω) {f : Ω → Z → ℝ}
    (hint : ∀ z, Integrable (fun ω => f ω z) μ) (M : ℕ) (z : Z) :
    Integrable (fun ω => avg (f ω) M z) μ := by
  unfold avg
  exact (integrable_finsetSum _ (fun u _ => hint (z + Cub M u))).div_const _

lemma cube_dev_measurable {f : Ω → Z → ℝ} (hm : ∀ z, Measurable (fun ω => f ω z))
    (x : ℝ) (M : ℕ) (z : Z) : Measurable (fun ω => cubeDeviation f x M ω z) :=
  ((cube_avg_measurable hm M z).sub_const x).abs

lemma cube_dev_integrable (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Z → ℝ}
    (hint : ∀ z, Integrable (fun ω => f ω z) μ) (x : ℝ) (M : ℕ) (z : Z) :
    Integrable (fun ω => cubeDeviation f x M ω z) μ :=
  ((cube_avg_integrable μ hint M z).sub (integrable_const x)).abs

lemma cube_dev_ae (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Z → ℝ) (x : ℝ)
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hmeas : ∀ z, Measurable (fun ω => f ω z))
    (hmean : ∀ M z, (∫ ω, cubeDeviation f x M ω z ∂μ) = ∫ ω, cubeDeviation f x M ω 0 ∂μ)
    (hprob : ∀ M a R z, μ (cubeEventUpTo (cubeDeviation f x M) a R z) =
      μ (cubeEventUpTo (cubeDeviation f x M) a R 0))
    (hlim : Tendsto (fun M => ∫ ω, |avg (f ω) M 0 - x| ∂μ) atTop (nhds 0))
    (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∃ M : ℕ, ∀ N : ℕ, avg (cubeDeviation f x M ω) N 0 ≤ a := by
  let S := {ω | ¬ ∃ M : ℕ, ∀ N : ℕ, avg (cubeDeviation f x M ω) N 0 ≤ a}
  have hsub (M : ℕ) : S ⊆ cubeEvent (cubeDeviation f x M) a 0 := by
    intro ω hω
    by_contra h
    exact hω ⟨M,fun N => le_of_not_gt (fun hN => h ⟨N,hN⟩)⟩
  have hbound (M : ℕ) : (μ S).toReal ≤ 27 * (∫ ω, |avg (f ω) M 0 - x| ∂μ) / a :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hsub M))).trans
      (cubeMaximal μ _ a ha (fun _ _ => abs_nonneg _) (cube_dev_integrable μ hint x M)
        (cube_dev_measurable hmeas x M) (hmean M) (hprob M a))
  have hzero : (μ S).toReal ≤ 0 := by
    simpa only [mul_zero, zero_div] using ge_of_tendsto' ((hlim.const_mul 27).div_const a) hbound
  apply ae_iff.mpr
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hzero ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top μ S)

theorem cubeLimit (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Z → ℝ) (x : ℝ)
    (hf : ∀ ω z, 0 ≤ f ω z ∧ f ω z ≤ 1)
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hmeas : ∀ z, Measurable (fun ω => f ω z))
    (hmean : ∀ M z, (∫ ω, cubeDeviation f x M ω z ∂μ) = ∫ ω, cubeDeviation f x M ω 0 ∂μ)
    (hprob : ∀ M a R z, μ (cubeEventUpTo (cubeDeviation f x M) a R z) =
      μ (cubeEventUpTo (cubeDeviation f x M) a R 0))
    (hlim : Tendsto (fun M => ∫ ω, |avg (f ω) M 0 - x| ∂μ) atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => avg (f ω) N 0) atTop (nhds x) := by
  have hu : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ,
      avg (cubeDeviation f x M ω) N 0 ≤ 1/((k:ℝ)+1) :=
    ae_all_iff.mpr (fun k =>
      cube_dev_ae μ f x hint hmeas hmean hprob hlim _ (by positivity))
  filter_upwards [hu] with ω hω
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (half_pos hε)).exists
  obtain ⟨M,hM⟩ := hω k
  filter_upwards [(cubeLoss_zero M).eventually_lt_const (half_pos hε)] with N hN
  rw [Real.dist_eq]
  refine (cube_avg_compare (hf ω) x M N).trans_lt ?_
  exact (add_lt_add hN ((hM N).trans_lt hk)).trans_eq (add_halves ε)

end FTOD

end

noncomputable section
namespace FTOD

open Filter Finset MeasureTheory
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω]

lemma cube_integral_avg (μ : Measure Ω) {f : Ω → Z → ℝ} {x : ℝ}
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hval : ∀ z, (∫ ω, f ω z ∂μ) = x) (M : ℕ) (z : Z) :
    (∫ ω, avg (f ω) M z ∂μ) = x := by
  simp only [cube_avg_eq]
  rw [integral_div,integral_finsetSum _ (fun i _ => hint i)]
  simp only [hval,sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  field_simp

private lemma cube_abs_positive (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) {x : ℝ} (hx : (∫ ω, g ω ∂μ) = x) :
    (∫ ω, |g ω - x| ∂μ) = 2 * ∫ ω, max (g ω - x) 0 ∂μ := by
  have hd : Integrable (fun ω => g ω - x) μ := hg.sub (integrable_const x)
  have hp : Integrable (fun ω => max (g ω - x) 0) μ := hd.pos_part
  have he (ω : Ω) : |g ω - x| = 2 * max (g ω - x) 0 - (g ω - x) := by
    rcases le_total (g ω - x) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]
      ring
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
  simp only [he]
  rw [integral_sub (hp.const_mul (2:ℝ)) hd, integral_const_mul,integral_sub hg
    (integrable_const x), hx,integral_const,probReal_univ,one_smul,sub_self,sub_zero]

theorem cubeMean (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Z → ℝ) (x : ℝ)
    (hf : ∀ ω z, 0 ≤ f ω z ∧ f ω z ≤ 1)
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hmeas : ∀ z, Measurable (fun ω => f ω z))
    (hval : ∀ z, (∫ ω, f ω z ∂μ) = x)
    (hupper : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, avg (f ω) M 0 ≤ x+ε) :
    Tendsto (fun M => ∫ ω, |avg (f ω) M 0 - x| ∂μ) atTop (nhds 0) := by
  let p := fun (M : ℕ) (ω : Ω) => max (avg (f ω) M 0 - x) 0
  have hme (M : ℕ) : AEStronglyMeasurable (p M) μ :=
    (((cube_avg_measurable hmeas M 0).sub_const x).max measurable_const).aestronglyMeasurable
  have hb (M : ℕ) : ∀ᵐ ω ∂μ, ‖p M ω‖ ≤ 1+|x| := by
    refine Eventually.of_forall fun ω => ?_
    have hu := cube_avg_le (f ω) 1 M 0 (fun z _ => (hf ω z).2)
    rw [Real.norm_of_nonneg (le_max_right _ 0 : 0 ≤ p M ω)]
    exact max_le (by linarith only [hu,neg_le_abs x]) (by positivity)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun M => p M ω) atTop (nhds 0) := by
    filter_upwards [hupper] with ω hω
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [hω _ (half_pos hε)] with M hM
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ 0 : 0 ≤ p M ω)]
    exact max_lt (by linarith only [hM,hε]) hε
  have hh := tendsto_integral_of_dominated_convergence (F:=p) (f:=fun _ => (0:ℝ))
    (fun _ => 1+|x|) hme (integrable_const _) hb hlim
  rw [integral_zero] at hh
  have he (M : ℕ) : (∫ ω, |avg (f ω) M 0 - x| ∂μ) = 2 * ∫ ω, p M ω ∂μ :=
    cube_abs_positive μ (cube_avg_integrable μ hint M 0) (cube_integral_avg μ hint hval M 0)
  simp_rw [he]
  simpa only [mul_zero] using hh.const_mul 2

end FTOD

end
