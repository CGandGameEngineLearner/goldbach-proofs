import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1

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

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset

variable {d l r k R : ℕ}

def pin (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l) : ℝ :=
  ∑ i, ∑ n : Fin (a_loc l + 1), ∑ j, if d0 σ (root i) n.val = T j then 1 else 0

lemma pin_nn (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l) :
    0 ≤ pin root σ T := by
  unfold pin
  positivity

lemma pin_one {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
    (i : Fin r) {n : ℕ} (hn : n ≤ a_loc l) (h : d0 σ (root i) n ∈ Set.range T) :
    1 ≤ pin root σ T := by
  obtain ⟨j,hj⟩ := h
  unfold pin
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity)
    (mem_univ (⟨n,Nat.lt_succ_of_le hn⟩ : Fin (a_loc l+1))))
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ j))
  rw [ite_eq_left hj.symm]

private lemma pin_sum (root : Fin r → X d l) (σ : Perm (X d l))
    (t : BoxInj d l R k) :
    ∑ z : X d l, pin root σ (shiftedCut t z) = (r : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) * k := by
  have hone (a b : X d l) : (∑ z : X d l, if a = b + z then (1:ℝ) else 0) = 1 := by
    simp [← sub_eq_iff_eq_add']
  unfold pin shiftedCut
  rw [sum_comm]
  simp_rw [show ∀ i : Fin r, (∑ z : X d l, ∑ n : Fin (a_loc l+1), ∑ j : Fin k,
      if d0 σ (root i) n.val = (t j).val + z then (1:ℝ) else 0) =
      ((a_loc l+1 : ℕ):ℝ) * k from by
    intro i
    rw [sum_comm]
    have h (n : Fin (a_loc l+1)) : (∑ z : X d l, ∑ j : Fin k,
        if d0 σ (root i) n.val = (t j).val + z then (1:ℝ) else 0) = k := by
      rw [sum_comm]
      simp only [hone, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

lemma pin_le {β M P c : ℝ} {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (root : Fin r → X d l) :
    boxCutAvg d l (r_param d l) (k_param d l) (fun z t =>
      avg d l β (fun σ => pin root σ (shiftedCut t z))) ≤ (r:ℝ) / k_param d l := by
  have hz (t : BoxInj d l (r_param d l) (k_param d l)) :
      (∑ z : X d l, avg d l β (fun σ => pin root σ (shiftedCut t z))) =
      (r:ℝ) * ((a_loc l+1 : ℕ):ℝ) * k_param d l := by
    rw [← avg_sum d l β univ (fun z σ => pin root σ (shiftedCut t z))]
    simp_rw [pin_sum, avg_const]
  have hb : (0:ℝ) < Fintype.card (BoxInj d l (r_param d l) (k_param d l)) :=
    Nat.cast_pos.mpr (card_boxInj_pos sp.hr_le sp.hkr)
  unfold boxCutAvg boxInjAvg
  rw [← mul_sum, sum_comm]
  simp_rw [hz]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc (1 / (Fintype.card _ : ℝ)),
    one_div_mul_cancel hb.ne', one_mul]
  convert mul_le_mul_of_nonneg_left sp.hcut_ovl (Nat.cast_nonneg (α := ℝ) r) using 1 <;> ring

end
end Mark783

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

variable {d l r k : ℕ} {β η : ℝ}

def med (root : Fin r → X d l) (s m : ℕ) (σ : Perm (X d l)) :=
  ∑ i : Fin r, ∑ j : Fin r,
    if hasFirstHit d l σ (root i) (root j) s m then (1:ℝ) else 0

lemma med_nn (root : Fin r → X d l) (s m : ℕ) (σ : Perm (X d l)) :
    0 ≤ med root s m σ := by
  unfold med
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> norm_num

lemma med_one {root : Fin r → X d l} {s m : ℕ} {σ : Perm (X d l)}
    (i : Fin r) (hs : s < gap root σ i) (hm : gap root σ i ≤ m) :
    1 ≤ med root s m σ := by
  obtain ⟨-, -, ⟨j,hj⟩,hmin⟩ := gap_spec root σ i
  have h : hasFirstHit d l σ (root i) (root j) s m :=
    ⟨_,hs.le,hm,hj,fun t ht ht' => hmin t ht ht' j⟩
  unfold med
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => by positivity) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun a _ => by positivity) (mem_univ j))
  rw [ite_eq_left h]

lemma med_zero (h : HitSmall d β) (root : ∀ l, Fin r → X d l)
    {s m : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hle : ∀ l, s l ≤ m l)
    (hm : Tendsto (fun l => (m l:ℝ) / V d l) atTop (𝓝 0)) :
    Tendsto (fun l => avg d l β (med (root l) (s l) (m l))) atTop (𝓝 0) := by
  unfold med
  simp only [avg_sum]
  have hx (i j : Fin r) := h s m hs hle hm (fun l => root l i) (fun l => root l j)
  simpa only [sum_const_zero] using tendsto_finsetSum univ
    (fun i _ => tendsto_finsetSum univ fun j _ => hx i j)

lemma floor_ratio {b : ℕ → ℝ} (hb : ∀ l, 0 < b l) (hb' : Tendsto b atTop atTop) (d : ℕ) :
    Tendsto (fun l => (⌊(V d l:ℝ) / b l⌋₊:ℝ) / V d l) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hb') (fun l => by positivity) ?_
  intro l
  rw [div_le_iff₀ (volP d l), div_mul_eq_mul_div, one_mul]
  exact Nat.floor_le (div_nonneg (volP d l).le (hb l).le)

lemma eta_zero (hd : 3 ≤ d) (h : HitSmall d β)
    (hη : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η)) :
    Tendsto (fun l => eta_L d l β) atTop (𝓝 η) := by
  let m (l : ℕ) := ⌊Real.sqrt (V d l:ℝ)⌋₊
  have hle (l : ℕ) : l+3 ≤ m l := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < l+3 by omega) (by omega : 2 ≤ d))
  have hm : Tendsto (fun l => (m l:ℝ)/V d l) atTop (𝓝 0) := by
    have hh := floor_ratio (fun l => Real.sqrt_pos.mpr (volP d l))
      (Real.tendsto_sqrt_atTop.comp (volInf hd)) d
    apply hh.congr
    intro l
    have ht := Real.sqrt_pos.mpr (volP d l)
    have he : (V d l:ℝ) / Real.sqrt (V d l:ℝ) = Real.sqrt (V d l:ℝ) :=
      (div_eq_iff ht.ne').mpr (Real.mul_self_sqrt (volP d l).le).symm
    change (⌊(V d l:ℝ) / Real.sqrt (V d l:ℝ)⌋₊:ℝ) / V d l = _
    rw [he]
  have ht := h (fun l => l+3) m (tendsto_add_atTop_nat 3) hle hm (fun _ => 0) (fun _ => 0)
  have hh := hη.sub ht
  rw [sub_zero] at hh
  apply hh.congr
  intro l
  unfold eta_L pLong
  rw [← avg_sub]
  congr 1
  funext σ
  rw [hasFirstHit_self_iff _ _ (by omega)]
  have hml := hle l
  unfold m at hml ⊢
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

end
end Mark783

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

variable {d l r k m : ℕ} {β η : ℝ}
variable {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I : ℝ}
  {g : (Fin r → Fin r → ℕ) → ℝ}

def obs (root : Fin r → X d l) (s : ℕ) (a b : Fin m → Fin r) (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (I : ℝ) (g : (Fin r → Fin r → ℕ) → ℝ)
    (σ : Perm (X d l)) := g (J root s σ) * err root s a b τ f I σ

lemma obs_le (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    {s : ℕ} (σ : Perm (X d l)) : |obs root s a b τ f I g σ| ≤ 2 := by
  unfold obs err
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ?_
  split
  · refine (abs_sub _ _).trans ?_
    split
    · exact (add_le_add (hf _ _) hI).trans (by norm_num)
    · rw [abs_zero,zero_add]; exact hI.trans (by norm_num)
  norm_num

lemma obs_diff (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    {s cut n : ℕ} (hsc : s ≤ cut) (hcn : cut ≤ n) (σ : Perm (X d l)) :
    |obs root cut a b τ f I g σ - obs root s a b τ f I g σ| ≤ 4 * med root s n σ := by
  by_cases h : ∃ i, s < gap root σ i ∧ gap root σ i ≤ cut
  · obtain ⟨i,hi,hj⟩ := h
    refine (abs_sub _ _).trans ((add_le_add (obs_le hf hI hg σ) (obs_le hf hI hg σ)).trans ?_)
    linarith only [med_one i hi (hj.trans hcn)]
  have hh (i : Fin r) : (gap root σ i ≤ cut) ↔ gap root σ i ≤ s :=
    ⟨fun hc => le_of_not_gt fun hi => h ⟨i,hi,hc⟩, fun hs => hs.trans hsc⟩
  have hJ : J root cut σ = J root s σ := by funext i j; simp only [J,hh]
  have he : event root cut a b σ ↔ event root s a b σ := by
    simp only [event, hJ, ← not_le, hh]
  unfold obs err
  simp only [hJ,he, sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (med_nn _ _ _ _)

lemma reduce_cut (hb : 0 ≤ β) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    {s cut n : ℕ} (hsc : s ≤ cut) (hcn : cut ≤ n) :
    |avg d l β (obs root cut a b τ f I g)| ≤ 4 * avg d l β (med root s n) +
        |avg d l β (obs root s a b τ f I g)| := by
  rw [← sub_le_iff_le_add]
  refine (le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans ?_)
  rw [← avg_sub, ← avg_mul_const]
  exact (avg_abs_le d l hb _).trans (avg_mono _ _ _ hb _ _ (obs_diff hf hI hg hsc hcn))

lemma unif_le_two (F : Perm (Fin k) → ℝ) (h : ∀ σ, |F σ| ≤ 2) :
    |unifK k F| ≤ 2 := by
  rw [abs_le]
  exact ⟨(unifK_const k (-2)).symm.le.trans (unifK_mono (fun π => (abs_le.mp (h π)).1)),
    (unifK_mono (fun π => (abs_le.mp (h π)).2)).trans (unifK_const k 2).le⟩

lemma int_le (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (v : α → ℝ) (h : ∀ x, |v x| ≤ 1) : |∫ x, v x ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := v) (C := (1:ℝ))
    (Eventually.of_forall fun x => by simpa using h x)

lemma ideal_le {Θ W : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} {P : Θ → ℕ → ℝ} (hf : ∀ x y, |f x y| ≤ 1) :
    |(∫ w, ∫ θ, f (fun i => η*q w i.castSucc)
      (fun j => η*q w (Fin.last m)*P θ j) ∂ν ∂κ) / (m.factorial:ℝ)| ≤ 1 := by
  rw [abs_div, Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos m)).trans
    (int_le _ _ _ fun w => int_le _ _ _ fun θ => hf _ _)

end
end Mark783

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

variable {d l r k m : ℕ} {β η ε L I : ℝ}
variable {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
  {g : (Fin r → Fin r → ℕ) → ℝ}

def scale (k : ℕ) : ℝ := Real.sqrt (Real.sqrt (k:ℝ))

lemma scale_pos (d l : ℕ) : 0 < scale (k_param d l) := by
  have hk := k_param_ge_16 d l
  unfold scale
  have hp : 0 < k_param d l := by omega
  positivity

def size (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :=
  Real.sqrt (∑ j, (segWeight σ T hT j)^2)

def loss (m : ℕ) (ε L η : ℝ) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) :=
  2*ε + L * ((2*(m:ℝ)+12) * size σ T hT + maxUncut σ T + |cutMass σ T hT - η|)

lemma loss_nn (he : 0 ≤ ε) (hL : 0 ≤ L) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) : 0 ≤ loss m ε L η σ T hT := by
  unfold loss size maxUncut
  positivity

def Recomb (d l : ℕ) (root : Fin r → X d l) (s : ℕ) (a b : Fin m → Fin r)
    (τ : Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (I ε L η : ℝ) : Prop :=
  ∀ {σ : Perm (X d l)} {T : Fin (k_param d l) → X d l} (hT : Function.Injective T),
    Safe root s σ T → event root s a b σ →
    |unifK (k_param d l) (fun π => err root s a b τ f I (σ * liftPerm T hT π))| ≤
      loss m ε L η σ T hT

lemma safe_obs {s : ℕ} (he : 0 ≤ ε) (hL : 0 ≤ L) (hg : ∀ j, |g j| ≤ 1)
    (H : Recomb d l root s a b τ f I ε L η)
    {σ : Perm (X d l)} {T : Fin (k_param d l) → X d l} (hT : Function.Injective T)
    (h : Safe root s σ T) :
    |unifK (k_param d l) (fun π => obs root s a b τ f I g (σ * liftPerm T hT π))| ≤
      loss m ε L η σ T hT := by
  unfold obs
  simp only [safe_J hT h, unifK_smul, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans
  by_cases hh : event root s a b σ
  · exact H hT h hh
  · simp only [err, safe_event hT h, hh, ↓reduceIte, unifK_const, abs_zero]
    exact loss_nn he hL _ _ _

lemma tail_large {s n : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (hk : 0 < scale k)
    (hn : ⌊(V d l:ℝ) / scale k⌋₊ ≤ n) (i : Fin r) (hi : s < gap root σ i)
    (h : ∀ t : ℕ, t < gap root σ i → d0 σ (root i) t ∉ Set.range T) :
    1 ≤ med root s n σ + scale k * (maxUncut σ T + size σ T hT) := by
  by_cases ht : gap root σ i ≤ n
  · exact le_add_of_le_of_nonneg (med_one i hi ht) (by unfold maxUncut size; positivity)
  apply le_add_of_nonneg_of_le (med_nn _ _ _ _)
  have hh := Nat.lt_of_floor_lt (lt_of_le_of_lt hn (lt_of_not_ge ht))
  have hb : (V d l:ℝ) ≤ (gap root σ i:ℝ) * scale k := ((div_lt_iff₀ hk).mp hh).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_no_cut σ T hT i h) hk.le)
  rw [← mul_div_assoc, le_div_iff₀ (volP d l), one_mul, mul_comm]
  exact hb

def recon (β : ℝ) (F : Perm (X d l) → ℝ) : ℝ :=
  boxCutAvg d l (r_param d l) (k_param d l) (fun z t => avg d l β (fun σ =>
    unifK (k_param d l) (fun π => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π))))

lemma recon_eq (β : ℝ) (F : Perm (X d l) → ℝ) :
    recon β F = boxCutAvg d l (r_param d l) (k_param d l) (fun z t => unifK (k_param d l) (fun π =>
      avg d l β (fun σ => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π)))) := by
  unfold recon unifK
  simp only [avg_mul_const, avg_sum]

lemma reconnect {M P c : ℝ} {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (F : Perm (X d l) → ℝ) (hF : ∀ σ, |F σ| ≤ 2) :
    |avg d l β F| ≤ 6 / Real.sqrt (k_param d l:ℝ) + |recon β F| := by
  have ht : |recon β (fun σ => 2⁻¹ * F σ) - avg d l β (fun σ => 2⁻¹ * F σ)| ≤
      3 / Real.sqrt (k_param d l:ℝ) := by
    rw [recon_eq]
    exact sp.hQ25 (fun σ => 2⁻¹ * F σ) fun σ => by
      rw [abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]; linarith [hF σ]
  have he : recon β (fun σ => 2⁻¹ * F σ) = 2⁻¹ * recon β F := by
    unfold recon
    simp only [unifK_smul, avg_mul_const, boxCutAvg_smul]
  rw [he, avg_mul_const, ← mul_sub, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
    div_eq_mul_inv] at ht
  have hh := abs_abs_sub_abs_le (recon β F) (avg d l β F)
  rw [div_eq_mul_inv]
  linarith only [ht, (abs_le.mp hh).1]

end
end Mark783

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

variable {d l r k m s n : ℕ} {β η ε L I M P c : ℝ}
variable {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
  {g : (Fin r → Fin r → ℕ) → ℝ}

def cost (root : Fin r → X d l) (s n m : ℕ) (ε L η β : ℝ) (σ : Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :=
  loss m ε L (eta_L d l β) σ T hT + L * |eta_L d l β - η| +
    2 * (pin root σ T + (med root s n σ + scale k * (maxUncut σ T + size σ T hT)))

lemma pointwise (he : 0 ≤ ε) (hL : 0 ≤ L) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (hg : ∀ j, |g j| ≤ 1) (H : Recomb d l root s a b τ f I ε L η)
    (hs : s ≤ a_loc l) (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n)
    (σ : Perm (X d l)) (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) :
    |unifK (k_param d l) (fun π => obs root s a b τ f I g (σ * liftPerm T hT π))| ≤
      cost root s n m ε L η β σ T hT := by
  unfold cost
  have hsc := scale_pos d l
  have htail : 0 ≤ med root s n σ + scale (k_param d l) * (maxUncut σ T + size σ T hT) :=
    le_add_of_le_of_nonneg (med_nn _ _ _ _) (by unfold maxUncut size; positivity)
  by_cases h : Safe root s σ T
  · refine (safe_obs he hL hg H hT h).trans (le_add_of_le_of_nonneg ?_
      (mul_nonneg (by norm_num) (add_nonneg (pin_nn _ _ _) htail)))
    unfold loss
    conv_rhs => rw [add_assoc, ← mul_add, add_assoc _ (|cutMass σ T hT - eta_L d l β|)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (abs_sub_le _ _ _)) hL)
  refine (unif_le_two _ (fun π => obs_le hf hI hg _)).trans
    (le_add_of_nonneg_of_le (add_nonneg (loss_nn he hL _ _ _) (by positivity)) ?_)
  apply le_mul_of_one_le_right (by norm_num)
  unfold Safe at h
  rcases not_and_or.mp h with h|h
  · push Not at h
    obtain ⟨i,t,ht,hit⟩ := h
    exact le_add_of_le_of_nonneg (pin_one i (ht.trans hs) hit) htail
  · push Not at h
    obtain ⟨i,hi,nohit⟩ := h
    exact le_add_of_nonneg_of_le (pin_nn _ _ _) (tail_large hT hsc hn i hi nohit)

def total (m r k : ℕ) (ε L P bias medium : ℝ) :=
  2*ε + L * ((2*(m:ℝ)+12) * (P / Real.sqrt (k:ℝ)) +
    P / Real.sqrt (k:ℝ) + P / Real.sqrt (k:ℝ)) + L * bias +
    2 * ((r:ℝ) / k + (medium + scale k * (P / Real.sqrt (k:ℝ) + P / Real.sqrt (k:ℝ))))

lemma cost_bound {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hL : 0 ≤ L) :
    boxCutAvg d l (r_param d l) (k_param d l) (fun z t => avg d l β (fun σ =>
      cost root s n m ε L η β σ (shiftedCut t z) (shiftedCut_injective t z))) ≤
    total m r (k_param d l) ε L P |eta_L d l β - η| (avg d l β (med root s n)) := by
  have hp := pin_le sp root
  have hu := sp.huncut
  have hw := sp.hsqrt_wsq
  have hm := sp.hmass
  have hk := scale_pos d l
  unfold cost loss size total
  simp only [avg_add, avg_mul_const, avg_const, boxCutAvg_add, boxCutAvg_smul,
    boxCutAvg_const sp.hr_le sp.hkr]
  refine add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) hu) hm) hL)) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hp (add_le_add le_rfl
       (mul_le_mul_of_nonneg_left (add_le_add hu hw) hk.le))) (by norm_num))

lemma finite_bound {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (hβ : 0 ≤ β) (he : 0 ≤ ε) (hL : 0 ≤ L) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (hg : ∀ j, |g j| ≤ 1) (H : Recomb d l root s a b τ f I ε L η)
    {cut : ℕ} (hs : s ≤ a_loc l) (hsc : s ≤ cut) (hcn : cut ≤ n)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n) :
    |avg d l β (obs root cut a b τ f I g)| ≤
      4 * avg d l β (med root s n) + (6 / Real.sqrt (k_param d l:ℝ) +
        total m r (k_param d l) ε L P |eta_L d l β - η| (avg d l β (med root s n))) := by
  refine (reduce_cut hβ hf hI hg hsc hcn).trans (add_le_add le_rfl
    ((reconnect sp _ (obs_le hf hI hg)).trans (add_le_add le_rfl ?_)))
  unfold recon
  refine (boxCutAvg_abs_le _).trans (le_trans ?_ (cost_bound sp hL))
  exact boxCutAvg_mono fun z t => (avg_abs_le _ _ hβ _).trans
    (avg_mono d l β hβ _ _ fun σ => pointwise he hL hf hI hg H hs hn σ _ _)

end
end Mark783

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

variable {d l r m : ℕ} {β η ε L I M P c : ℝ}

lemma sc_inf (hd : 3 ≤ d) : Tendsto (fun l => scale (k_param d l)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (kInf hd)))

lemma sc_term (hd : 3 ≤ d) (P : ℝ) :
    Tendsto (fun l => scale (k_param d l) *
      (P / Real.sqrt (k_param d l:ℝ) + P / Real.sqrt (k_param d l:ℝ))) atTop (𝓝 0) := by
  apply ((tendsto_const_nhds (x := P+P)).div_atTop (sc_inf hd)).congr
  intro l
  have hp := scale_pos d l
  have he : scale (k_param d l) ^ 2 = Real.sqrt (k_param d l:ℝ) :=
    Real.sq_sqrt (by positivity)
  change (P+P)/scale (k_param d l) = _
  rw [← he]
  field_simp

lemma total_limit (hd : 3 ≤ d) (m r : ℕ) (ε L P : ℝ) {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun l => 4 * v l + (6 / Real.sqrt (k_param d l:ℝ) +
      total m r (k_param d l) ε L P (u l) (v l))) atTop (𝓝 (2*ε)) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  have hr := (tendsto_const_nhds (x := (r:ℝ))).div_atTop hk
  have hq := Real.tendsto_sqrt_atTop.comp hk
  have hx := (tendsto_const_nhds (x := P)).div_atTop hq
  have hh := (tendsto_const_nhds (x := (6:ℝ))).div_atTop hq
  have h₁ := ((((hx.const_mul (2*(m:ℝ)+12)).add hx).add hx).const_mul L).const_add (2*ε)
  have h₂ := (hr.add (hv.add (sc_term hd P))).const_mul 2
  simpa only [total, Function.comp_def, mul_zero, add_zero, zero_add] using
    (hv.const_mul 4).add (hh.add ((h₁.add (hu.const_mul L)).add h₂))

def small (cut : ℕ → ℕ) (l : ℕ) := min (cut l) (a_loc l)
def large (d : ℕ) (cut : ℕ → ℕ) (l : ℕ) :=
  cut l + ⌊(V d l:ℝ) / scale (k_param d l)⌋₊

lemma medium_limit (hd : 3 ≤ d) (h : HitSmall d β) (root : ∀ l, Fin r → X d l)
    {cut : ℕ → ℕ} (hc : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ) / V d l) atTop (𝓝 0)) :
    Tendsto (fun l => avg d l β (med (root l) (small cut l) (large d cut l))) atTop (𝓝 0) := by
  apply med_zero h root
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hc.eventually (eventually_ge_atTop b),
      aInf.eventually (eventually_ge_atTop b)] with l h₁ h₂ using le_min h₁ h₂
  · exact fun l => le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  · simpa only [large, Nat.cast_add, add_div, zero_add] using
      hcv.add (floor_ratio (scale_pos d) (sc_inf hd) d)

lemma finish (hd : 3 ≤ d) (hβ : 0 ≤ β) (h : HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    (hη : Tendsto (fun l => avg d l β
      (fun σ => if l+3 ≤ len d l σ 0 then (1:ℝ) else 0)) atTop (𝓝 η))
    {a b : Fin m → Fin r} {root : ∀ l, Fin r → X d l}
    {cut : ℕ → ℕ} (hc : Tendsto cut atTop atTop)
    (hcv : Tendsto (fun l => (cut l:ℝ) / V d l) atTop (𝓝 0))
    {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) {g : ℕ → (Fin r → Fin r → ℕ) → ℝ} (hg : ∀ l j, |g l j| ≤ 1)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ l in atTop, Recomb d l (root l) (small cut l) a b τ f I ε L η) :
    Tendsto (fun l => avg d l β (obs (root l) (cut l) a b τ f I (g l))) atTop (𝓝 0) := by
  have hu : Tendsto (fun l => |eta_L d l β - η|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((eta_zero hd h hη).sub_const η).abs
  have hv := medium_limit hd h root hc hcv
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have he : 0 < δ / 4 := by positivity
  obtain ⟨B,hB,hR'⟩ := hR _ he
  have hll := total_limit hd m r (δ/4) B P hu hv
  filter_upwards [sp,hR',hll.eventually (gt_mem_nhds (by linarith : 2*(δ/4) < δ))]
    with l hl hr hh
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (finite_bound hl hβ he.le hB hf hI (hg l) hr (min_le_right _ _)
    (min_le_left _ _) (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hh

end
end Mark783
