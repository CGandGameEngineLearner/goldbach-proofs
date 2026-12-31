import Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach Proofs contributors, Conjectures.EdgePublic.TothHiddenClockThreshold.
Consolidated MarkBase MarkLimits MarkSafe MarkMedium MarkTesting MarkLoss MarkPin MarkExpected MarkAsymptotic MarkPosition Scales and removed unused dependencies to avoid conflicting namespace declarations.
-/

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)

variable {d l k r m : ℕ}

def d0 (σ : Perm (X d l)) (x : X d l) (j : ℕ) :=
  Nat.iterate (σ : X d l → X d l) j x

def gap (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :=
  ((List.range (V d l+1)).filter (fun k => decide (0 < k ∧
    ∃ j, d0 σ (root i) k = root j))).headD 0

def ends (root : Fin r → X d l) (σ : Perm (X d l)) (i j : Fin r) :=
  d0 σ (root i) (gap root σ i) = root j

def J (root : Fin r → X d l) (cut : ℕ) (σ : Perm (X d l)) (i j : Fin r) :=
  if gap root σ i ≤ cut ∧ ends root σ i j then gap root σ i else 0

def event (root : Fin r → X d l) (cut : ℕ) (a b : Fin m → Fin r) (σ : Perm (X d l)) :=
  (∀ i, cut < gap root σ i ↔ ∃ u, a u = i) ∧
  (∀ j, (∀ i, J root cut σ i j = 0) ↔ ∃ u, b u = j)

def residual (root : Fin r → X d l) (σ : Perm (X d l)) (n : ℕ) :=
  let cnt := fun k : ℕ => ∑ x : X d l, if k ≤ len d l σ x ∧
    (∀ j : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ root j)
    then (1:ℝ)/len d l σ x else 0
  ((((Finset.range (V d l+1)).filter (fun k => (n:ℝ) < cnt k)).sup id:ℕ):ℝ)/V d l

def err (root : Fin r → X d l) (cut : ℕ) (a b : Fin m → Fin r)
    (τ : Perm (Fin m)) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (ideal : ℝ) (σ : Perm (X d l)) :=
  if event root cut a b σ then
    (if ∀ i, ends root σ (a i) (b (τ i)) then
      f (fun i => (gap root σ (a i):ℝ)/V d l) (residual root σ) else 0) - ideal else 0

def Safe (root : Fin r → X d l) (cut : ℕ) (σ : Perm (X d l)) (T : Fin k → X d l) : Prop :=
  (∀ i t, t ≤ cut → d0 σ (root i) t ∉ Set.range T) ∧
  (∀ i, cut < gap root σ i → ∃ t, t < gap root σ i ∧ d0 σ (root i) t ∈ Set.range T)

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
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

lemma gap_spec (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    1 ≤ gap root σ i ∧ gap root σ i ≤ len d l σ (root i) ∧
    (∃ j : Fin r, d0 σ (root i) (gap root σ i) = root j) ∧
    ∀ t : ℕ, 0 < t → t < gap root σ i → ∀ j : Fin r, d0 σ (root i) t ≠ root j := by
  exact outLen_spec σ root i

lemma gap_le (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    gap root σ i ≤ V d l :=
  (gap_spec root σ i).2.1.trans (len_spec d l σ (root i)).2.1

lemma gap_mem (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    (gap root σ i : ℝ)/V d l ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr (by exact_mod_cast gap_le root σ i)⟩

lemma residual_mem (root : Fin r → X d l) (σ : Perm (X d l)) (i : ℕ) :
    residual root σ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold residual
  dsimp only
  refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr (Nat.cast_le.mpr ?_)⟩
  apply Finset.sup_le
  intro j hj
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)

lemma d0_add (σ : Perm (X d l)) (x : X d l) (s t : ℕ) :
    d0 σ x (s+t) = d0 σ (d0 σ x s) t := by
  unfold d0
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma lifted_until {T : Fin k → X d l} (hT : Function.Injective T) (τ : Perm (Fin k))
    {σ : Perm (X d l)} {x : X d l} {t : ℕ}
    (h : ∀ u, u < t → d0 σ x u ∉ Set.range T) :
    d0 (σ * liftPerm T hT τ) x t = d0 σ x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [d0_add, d0_add σ x]
    rw [ih fun u hu => h u (Nat.lt_succ_of_lt hu)]
    change σ (liftPerm T hT τ (d0 σ x t)) = σ (d0 σ x t)
    rw [liftPerm_apply_not_mem hT τ (fun j hj => h t (Nat.lt_succ_self _) ⟨j,hj⟩)]

lemma safe_d {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k))
    (i : Fin r) (t : ℕ) (ht : t ≤ cut) :
    d0 (σ * liftPerm T hT τ) (root i) t = d0 σ (root i) t :=
  lifted_until hT τ fun s hs => h.1 i s (hs.le.trans ht)

lemma gap_agree {root : Fin r → X d l} {cut : ℕ} {σ σ' : Perm (X d l)}
    (i : Fin r) (h : ∀ t ≤ cut, d0 σ' (root i) t = d0 σ (root i) t)
    (hg : gap root σ i ≤ cut) :
    gap root σ' i = gap root σ i := by
  obtain ⟨ha, _, ⟨j,hj⟩, hn⟩ := gap_spec root σ i
  obtain ⟨ha', _, ⟨j',hj'⟩, hn'⟩ := gap_spec root σ' i
  rcases lt_trichotomy (gap root σ' i) (gap root σ i) with hlt | he | hgt
  · exact (hn _ ha' hlt j' ((h _ (hlt.le.trans hg)).symm.trans hj')).elim
  · exact he
  · exact (hn' _ ha hgt j ((h _ hg).trans hj)).elim

lemma safe_short {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k)) (i : Fin r) :
    gap root (σ * liftPerm T hT τ) i ≤ cut ↔ gap root σ i ≤ cut := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact (gap_agree i (fun t ht => (safe_d hT h τ i t ht).symm) hi).trans_le hi
  · exact (gap_agree i (safe_d hT h τ i) hi).trans_le hi

lemma safe_J {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k)) :
    J root cut (σ * liftPerm T hT τ) = J root cut σ := by
  funext i j
  unfold J ends
  simp only [safe_short hT h τ]
  by_cases hi : gap root σ i ≤ cut
  · rw [gap_agree i (safe_d hT h τ i) hi, safe_d hT h τ i _ hi]
    congr 1
  · simp [hi]

lemma safe_event {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (a b : Fin m → Fin r) (τ : Perm (Fin k)) :
    event root cut a b (σ * liftPerm T hT τ) ↔ event root cut a b σ := by
  unfold event
  simp only [safe_J hT h τ, ← not_le, safe_short hT h τ]

lemma seg_sqrt (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) :
    segWeight σ T hT j ≤ Real.sqrt (∑ i : Fin k, (segWeight σ T hT i)^2) :=
  (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (single_le_sum (f := fun i => (segWeight σ T hT i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))))

lemma gap_no_cut {root : Fin r → X d l} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (i : Fin r)
    (h : ∀ t : ℕ, t < gap root σ i → d0 σ (root i) t ∉ Set.range T) :
    (gap root σ i : ℝ) / V d l ≤
       maxUncut σ T + Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) := by
  by_cases hx : ∃ j, T j ∈ cycleFinset σ (root i)
  · have hmem : root i ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
      rw [biUnion_inArc_eq]
      exact mem_filter.mpr ⟨mem_univ _, hx⟩
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
    obtain ⟨u,hu,hu'⟩ := mem_image.mp hj
    have hle := (mem_Icc.mp hu).2
    have hw : d0 σ (root i) (inLen σ T hT j - u) = T j := by
      rw [← hu']
      change d0 σ (d0 σ _ u) _ = _
      rw [← d0_add, Nat.add_sub_of_le hle]
      exact iterate_inLen_eq σ T hT j
    have hlen : gap root σ i ≤ inLen σ T hT j := by
      by_contra! he
      exact h _ (lt_of_le_of_lt (Nat.sub_le _ _) he) ⟨j,hw.symm⟩
    have hg : (gap root σ i : ℝ) / V d l ≤ segWeight σ T hT j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    exact hg.trans ((seg_sqrt σ T hT j).trans
      (le_add_of_nonneg_left (by unfold maxUncut; positivity)))
  · refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
    unfold maxUncut
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    exact (gap_spec root σ i).2.1.trans (le_sup (f := len d l σ) (mem_filter.mpr
      ⟨mem_univ _, fun j hj => hx ⟨j,hj⟩⟩))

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

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ}

def point (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (j : Fin k) (t : ℕ) : X d l :=
  d0 σ (T ((segPerm σ T hT)⁻¹ j)) t

lemma point_last (j : Fin k) :
    point σ T hT j (inLen σ T hT j) = T j := iterate_inLen_eq σ T hT j

lemma point_step (j : Fin k) (t u : ℕ) :
    d0 σ (point σ T hT j t) u = point σ T hT j (t+u) :=
  (d0_add σ _ t u).symm

lemma point_not_cut (j : Fin k) (s : ℕ) (hs : 0 < s) (h : s < inLen σ T hT j) :
    point σ T hT j s ∉ Set.range T := by
  rintro ⟨i,hi⟩
  exact (outLen_spec σ T ((segPerm σ T hT)⁻¹ j)).2.2.2 s hs h i hi.symm

lemma point_mem {j : Fin k} {s : ℕ} (hs : 0 < s) (h : s ≤ inLen σ T hT j) :
    point σ T hT j s ∈ inArc σ T hT j := mem_image.mpr ⟨s, mem_Icc.mpr ⟨hs,h⟩, rfl⟩

def Marked (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) := ∃ i, root i ∈ inArc σ T hT j

def positions (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (j : Fin k) :=
  (Icc 1 (inLen σ T hT j)).filter (fun t => ∃ i, point σ T hT j t = root i)

lemma pos_ne {j : Fin k} (hj : Marked root σ T hT j) :
    (positions root σ T hT j).Nonempty := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨s,hs,hs'⟩ := mem_image.mp hi
  exact ⟨s,mem_filter.mpr ⟨hs,i,hs'⟩⟩

lemma safe_zero (h : Safe root cut σ T) (i : Fin r) : root i ∉ Set.range T :=
  h.1 i 0 (Nat.zero_le _)

lemma point_diff (h : Safe root cut σ T) {j : Fin k} {i : Fin r} {s : ℕ}
    (hs : s ≤ inLen σ T hT j) (hi : point σ T hT j s = root i) :
    cut < inLen σ T hT j - s := by
  by_contra! hw
  apply h.1 i _ hw
  refine ⟨j, ?_⟩
  rw [← hi, point_step, Nat.add_sub_of_le hs, point_last]

lemma point_to_end {j : Fin k} {s : ℕ} (hs : s ≤ inLen σ T hT j) :
    d0 σ (point σ T hT j s) (inLen σ T hT j - s) = T j := by
  rw [point_step, Nat.add_sub_of_le hs, point_last]

lemma long_mem (hT : Function.Injective T) (h : Safe root cut σ T) {i : Fin r}
    (hi : cut < gap root σ i) : ∃ j, root i ∈ inArc σ T hT j := by
  obtain ⟨t,_,j,hj⟩ := h.2 i hi
  have hz : T j ∈ cycleFinset σ (root i) :=
    (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨t,hj.symm⟩
  have hmem : root i ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
    rw [biUnion_inArc_eq]
    exact mem_filter.mpr ⟨mem_univ _, j, hz⟩
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hmem
  exact ⟨x,hx⟩

lemma long_last (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hi : cut < gap root σ i) (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i) :
    inLen σ T hT j - s < gap root σ i := by
  obtain ⟨t,ht,hh⟩ := h.2 i hi
  by_contra! hw
  rw [← hp,point_step] at hh
  exact point_not_cut j (s+t) (by omega) (by omega) hh

lemma last_long (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i)
    (hmax : ∀ t ∈ positions root σ T hT j, t ≤ s) :
    cut < gap root σ i := by
  have hw := point_diff h hu hp
  obtain ⟨ht,_,⟨a,ha⟩,_⟩ := gap_spec root σ i
  by_contra! hg
  rw [← hp,point_step] at ha
  have ht' := hmax _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,a,ha⟩)
  omega

lemma long_unique (hroot : Function.Injective root) (h : Safe root cut σ T)
    {i i' : Fin r} {j : Fin k} (hi : cut < gap root σ i) (hi' : cut < gap root σ i')
    (ha : root i ∈ inArc σ T hT j) (hb : root i' ∈ inArc σ T hT j) :
    i = i' := by
  obtain ⟨s,hs,he⟩ := mem_image.mp ha
  obtain ⟨s',hs',he'⟩ := mem_image.mp hb
  change point σ T hT j s = root i at he
  change point σ T hT j s' = root i' at he'
  obtain ⟨hs,hu⟩ := mem_Icc.mp hs
  obtain ⟨hs',hu'⟩ := mem_Icc.mp hs'
  have hw := long_last h hi hs hu he
  have hw' := long_last h hi' hs' hu' he'
  rcases lt_trichotomy s s' with hh | hh | hh
  · apply False.elim
    apply (gap_spec root σ i).2.2.2 (s'-s) (by omega) (by omega) i'
    rw [← he,point_step,Nat.add_sub_of_le hh.le,he']
  · exact hroot (he.symm.trans ((congrArg _ hh).trans he'))
  · apply False.elim
    apply (gap_spec root σ i').2.2.2 (s-s') (by omega) (by omega) i
    rw [← he',point_step,Nat.add_sub_of_le hh.le,he]

lemma first_long (h : Safe root cut σ T) {i : Fin r} {j : Fin k} {s : ℕ}
    (hs : 0 < s) (hu : s ≤ inLen σ T hT j)
    (hp : point σ T hT j s = root i)
    (hmin : ∀ t ∈ positions root σ T hT j, s ≤ t) :
    ∀ a : Fin r, J root cut σ a i = 0 := by
  intro a
  unfold J
  apply ite_eq_right
  rintro ⟨hle,he⟩
  unfold ends at he
  have hg := (gap_spec root σ a).1
  by_cases hcmp : gap root σ a < s
  · have hw : point σ T hT j (s - gap root σ a) = root a := by
      apply σ.injective.iterate (gap root σ a)
      change d0 σ _ _ = d0 σ _ _
      rw [point_step,Nat.sub_add_cancel hcmp.le,hp,he]
    have ht := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,a,hw⟩)
    omega
  · have hw : d0 σ (root a) (gap root σ a - s) = T ((segPerm σ T hT)⁻¹ j) := by
      apply σ.injective.iterate s
      change d0 σ (d0 σ (root a) _) s = point σ T hT j s
      rw [← d0_add,Nat.sub_add_cancel (le_of_not_gt hcmp),he,hp]
    exact h.1 a _ (by omega : gap root σ a - s ≤ cut) ⟨_, hw.symm⟩

end
end Mark783

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

theorem scales {d : ℕ} (hd : 3 ≤ d) (β : ℝ) {W : ℕ → ℝ} (hp : ∀ l, 0 ≤ W l)
    (hW : Tendsto W atTop (𝓝 0)) :
    ∃ a K R : ℕ → ℕ, Tendsto a atTop atTop ∧ (∀ᶠ l in atTop, a l ≤ a_loc l) ∧
      (∀ᶠ l in atTop, 8 ≤ R l) ∧ (∀ᶠ l in atTop, 1 + (a l+1) * K l < R l) ∧
      Tendsto (fun l => ((2 * R l + 1 : ℕ) : ℝ) ^ d *
        Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K l) atTop (𝓝 0) ∧
      Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0) := by
  let r (j : ℕ) := 2*(j+d)^2
  let P (l j : ℕ) := ((4*r j+1:ℕ):ℝ)^d * W l ≤ 1 / ((j+d:ℕ):ℝ)
  let a (l : ℕ) := Nat.findGreatest (P l) (a_loc l)
  let K (l : ℕ) := a l + d
  let R (l : ℕ) := r (a l)
  have hq (j) : ∀ᶠ l in atTop, j ≤ a_loc l ∧ P l j := by
    have ht := hW.const_mul (((4*r j+1:ℕ):ℝ)^d)
    rw [mul_zero] at ht
    filter_upwards [aInf.eventually (eventually_ge_atTop j),
      ht.eventually (gt_mem_nhds (by have : 0 < j+d := by omega
                                     positivity : (0:ℝ) < 1 / ((j+d:ℕ):ℝ)))]
      with l h₁ h₂ using ⟨h₁,h₂.le⟩
  have ha : Tendsto a atTop atTop := tendsto_atTop.mpr fun j =>
    (hq j).mono fun l h => Nat.le_findGreatest h.1 h.2
  have hk : Tendsto K atTop atTop := tendsto_atTop_mono (fun l => Nat.le_add_right _ _) ha
  have hkp (l) : 3 ≤ K l := hd.trans (Nat.le_add_left _ _)
  refine ⟨a,K,R,ha,Eventually.of_forall fun l => Nat.findGreatest_le _,
    Eventually.of_forall (fun l => ?_),Eventually.of_forall (fun l => ?_),?_,?_⟩
  · change 8 ≤ 2*(K l)^2
    nlinarith [hkp l]
  · change 1 + (a l+1)*K l < 2*(K l)^2
    have h : a l + 1 ≤ K l := by unfold K; omega
    nlinarith [hkp l]
  · have ht := ((tendsto_pow_const_div_const_pow_of_one_lt (2*d)
      (by norm_num : (1:ℝ)<2)).comp hk).const_mul (5^d * Real.exp (2 * (d:ℝ) * β))
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => by positivity)
    intro l
    have he : ((2 * R l + 1 : ℕ) : ℝ) ≤ 5 * (K l:ℝ)^2 := by
      exact_mod_cast (show 2*(2*(K l)^2)+1 ≤ 5*(K l)^2 by nlinarith [hkp l])
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he d) (Real.exp_pos _).le) (by positivity)).trans_eq ?_
    simp only [Function.comp_apply, mul_pow, pow_mul]
    ring
  · have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hk)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun l => mul_nonneg (by positivity) (hp l))
    exact (hq 0).mono fun l h => Nat.findGreatest_spec h.1 h.2

end
end Hide801
