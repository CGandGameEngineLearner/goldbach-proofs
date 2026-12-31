import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IPrefix
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepHop

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology
variable {d l r : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {β s : ℝ} {L : W → Bells d l}

lemma early_tight (hd : 0 < d) (hβ : 0 < β) (hs : 0 ≤ s) (hb : s ≤ β)
    (hL : ∀ w, valid β (L w)) (hm : Readable L)
    (hl : Usha409.countLaw β ρ (fun w => cnt (L w)))
    (root : Fin r → X d l) (K : ℕ) :
    ∃ T : Finset (Fin r → X d l), T.card ≤ ((2*K+1)^d)^r ∧
      ρ.real {w | (term (early s (L w))) ∘ root ∉ T} ≤ (r:ℝ) * hopLoss d 1 K β := by
  let A (i : Fin r) := univ.filter fun z : X d l => torusDist d (l+3) (root i) z ≤ K
  let T : Finset (Fin r → X d l) :=
    univ.image fun x : (∀ i, ↥(A i)) => fun i => (x i).1
  have hT (x : Fin r → X d l) (hx : ∀ i, torusDist d (l+3) (root i) (x i) ≤ K) : x ∈ T :=
    mem_image.mpr ⟨fun i => ⟨x i,mem_filter.mpr ⟨mem_univ _,hx i⟩⟩,mem_univ _,rfl⟩
  refine ⟨T,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_pi]
    exact (prod_le_prod (fun i _ => show Fintype.card ↥(A i) ≤ (2*K+1)^d from
      (Fintype.card_coe _).trans_le (card_dist_le d l K (root i)))).trans_eq (by simp)
  rcases hs.eq_or_lt with he|hs
  · subst s
    have h : root ∈ T := hT _ (fun i => by rw [torusDist_self];omega)
    simp [early_zero (hL _),h,hopLoss]
    positivity
  let F (σ : Perm (X d l)) := if σ ∘ root ∈ T then (0:ℝ) else 1
  let e : Fin r → E d l := fun i => (root i,⟨0,hd⟩)
  let Ebad := {w | (term (early s (L w))) ∘ root ∉ T}
  have hE : MeasurableSet Ebad := by
    have he : Ebad = {w | F (term (early s (L w))) = 1} := by
      ext w
      simp [Ebad,F]
    rw [he]
    exact measurableSet_eq_fun (early_meas hd hβ s hL hm F) measurable_const
  calc
    ρ.real Ebad = ∫ w, F (term (early s (L w))) ∂ρ := by
      rw [← integral_indicator_one hE]
      congr 1
      ext w
      simp [Set.indicator,Ebad,F]
    _ = avg d l s F := early_law hd hs hb hL hm hl F
    _ ≤ seqAvg d l s (fun n w => if HopClear 1 K e n w then (0:ℝ) else 1) := by
      refine seqAvg_le_seqAvg d l hs.le (B := 1) zero_le_one
        (fun _ _ => by unfold F; split <;> simp) (fun _ _ => by split <;> simp) ?_
      intro n w
      by_cases hc : HopClear 1 K e n w
      · have he : net d l n w ∘ root ∈ T := by
          apply hT
          intro i
          have hhop : torusDist d (l+3) (root i) (net d l n w (root i)) ≤
              hopCount ((List.finRange n).map w) (root i) := by
            simpa only [net,List.map_map,Function.comp_def] using
              torusDist_prod_le_hopCount ((List.finRange n).map w) (root i)
          exact hhop.trans (hc i (root i) (by simp [e,torusDist_self])).le
        simp [hc,F,he]
      · simp only [F,ite_eq_right hc]
        split <;> norm_num
    _ ≤ (r:ℝ) * hopLoss d 1 K s := hop_bad_le e 1 K hs.le
    _ ≤ _ := by
      unfold hopLoss
      gcongr

lemma early_K (d r : ℕ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, (r:ℝ) * hopLoss d 1 K β ≤ ε := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have he : Tendsto (fun K => hopLoss d 1 K β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have hl : Tendsto (fun K => (r:ℝ) * hopLoss d 1 K β) atTop (𝓝 0) := by
    simpa using he.const_mul (r:ℝ)
  exact (hl.eventually (ge_mem_nhds hε)).exists

end
end Hide801
