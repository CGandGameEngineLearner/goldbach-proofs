import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkBase
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l r : ℕ} {β : ℝ}

lemma volP (d l : ℕ) : (0:ℝ) < V d l := by exact_mod_cast V_pos d l

lemma volInf (hd : 3 ≤ d) : Tendsto (fun l : ℕ => (V d l : ℝ)) atTop atTop := by
  have h : Tendsto (fun l : ℕ => ((l+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  simpa only [V, Nat.cast_pow, Function.comp_def] using
    (tendsto_pow_atTop (by omega : d ≠ 0)).comp h

lemma zInf : Tendsto Z_fn atTop atTop := by
  have h := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_id))
  apply tendsto_atTop_mono' atTop _ (h.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  exact (eventually_ge_atTop _).mono fun _ hx => Z_fn_ge_half_sqrt_log hx

lemma phiZero (hd : 3 ≤ d) : Tendsto (Φ_fn d) atTop (𝓝 0) := by
  have hp : 0 < (d:ℝ) - 2 := by exact sub_pos.mpr (by exact_mod_cast show 2 < d by omega)
  unfold Φ_fn
  simpa [Φ_fn, Function.comp_def, neg_sub] using (tendsto_rpow_neg_atTop hp).comp zInf

lemma slowZero (C A : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ l, 0 < u l) :
    Tendsto (fun l => C * (Real.log (Real.log (1 / u l))) ^ A / Real.log (1 / u l))
      atTop (𝓝 0) := by
  have huv : Tendsto u atTop (𝓝[>] 0) := tendsto_inf.mpr
    ⟨hu,tendsto_principal.mpr (Eventually.of_forall hp)⟩
  have hv : Tendsto (fun l => Real.log (1 / u l)) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp huv)
  have h := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  simpa only [Real.rpow_one, Function.comp_def, mul_div_assoc, mul_zero] using (h.comp hv).const_mul C

def HitSmall (d : ℕ) (β : ℝ) : Prop :=
  ∀ (n m : ℕ → ℕ), Tendsto n atTop atTop → (∀ l, n l ≤ m l) →
     Tendsto (fun l => (m l : ℝ) / V d l) atTop (𝓝 0) →
     ∀ x y : ∀ l, X d l, Tendsto (fun l => avg d l β (fun σ =>
       if hasFirstHit d l σ (x l) (y l) (n l) (m l) then (1:ℝ) else 0)) atTop (𝓝 0)

lemma hits (hd : 3 ≤ d) : ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β → HitSmall d β := by
  obtain ⟨b,hb,h⟩ :=
    Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30.avg_firstHit_uniform_Q30 hd
  refine ⟨b,hb,?_⟩
  intro β hβ n m hn hnm hm x y
  obtain ⟨C,A,δ,hC,hA,hδ,_,ht⟩ := h (β+1) (by linarith)
  let u (l : ℕ) := Φ_fn d (n l:ℝ) + (m l:ℝ) / V d l
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,Function.comp_def,zero_add] using (((phiZero hd).comp (tendsto_natCast_atTop_atTop.comp hn)).add hm)
  have hp (l) : 0 < u l := add_pos_of_pos_of_nonneg (Φ_fn_pos _ (by positivity)) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (slowZero C A hu hp)
  · exact Eventually.of_forall fun l => avg_nonneg _ _ (by linarith : 0 ≤ β)
      fun σ => by split <;> norm_num
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hu.eventually (gt_mem_nhds hδ),
    hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with l hl lu lv
  have hmV : m l ≤ V d l := by exact_mod_cast ((div_lt_iff₀ (volP d l)).mp lv |>.trans_eq (one_mul _)).le
  exact ht β hβ (by linarith) l (n l) (m l) hl (hnm l) hmV lu (x l) (y l)

lemma kInf (hd : 3 ≤ d) : Tendsto (k_param d) atTop atTop := by
  have h : Tendsto (fun l => c_rk d * Z_fn (V d l : ℝ)) atTop atTop :=
    (zInf.comp (volInf hd)).const_mul_atTop (c_rk_pos hd)
  apply tendsto_atTop_mono (fun l => le_max_right _ _)
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (div_pos (sub_pos.mpr (by exact_mod_cast show 2 < d by omega)) (by positivity))).comp h)

lemma aInf : Tendsto a_loc atTop atTop := by
  apply tendsto_atTop_mono (fun l => le_max_right _ _)
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    (tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop))

end
end Mark783
