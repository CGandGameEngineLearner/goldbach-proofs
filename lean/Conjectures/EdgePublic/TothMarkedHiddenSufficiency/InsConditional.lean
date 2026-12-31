import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsProject
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsEvent

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


open Usha409
variable {d l : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {β r : ℝ} {L : W → Bells d l}
  {I : Type} [Fintype I]

lemma quiet_proj (hd : 0 < d) (hL : ∀ w, valid β (L w))
    (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (z : E d l) (r : ℝ) {C : Set ℝ} (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 β)
    (A : I → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (G : W → ℝ)
    (hG : ∀ w v, (∀ u i, cnt (trim z C (L w)) u (A i) =
      cnt (trim z C (L v)) u (A i)) → G w = G v) :
    (∫ w in insEvent L z r C 1, G w ∂ρ) =
      volume.real C * ∫ w in insEvent L z r C 0, G w ∂ρ := by
  let Q := {w | quiet z r C (L w)}
  have hq : MeasurableSet Q := by
    simp only [Q,quiet,Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hm _ _ (measurableSet_Ioc.diff (dropSet_meas hC z u))) measurable_const
  have he (n : ℕ) : insEvent L z r C n = {w | cnt (L w) z C = n} ∩ Q := by
    ext w
    exact and_comm
  rw [he, he, ← setIntegral_indicator hq, ← setIntegral_indicator hq]
  let B : Option I → Set ℝ := fun i => Option.elim i (Set.Ioc 0 r) A
  have hB : ∀ i, MeasurableSet (B i) := by
    rintro (_|i)
    · exact measurableSet_Ioc
    exact hA i
  refine trim_integral hd hL hm hl z hC hC' B hB _ ?_
  intro w v hv
  have hj (u : E d l) : cnt (L w) u (Set.Ioc 0 r \ dropSet z C u) =
      cnt (L v) u (Set.Ioc 0 r \ dropSet z C u) := by
    have hj := hv u none
    rw [trim_cnt,trim_cnt] at hj
    exact hj
  have hiff : w ∈ Q ↔ v ∈ Q := by
    simp only [Q,Set.mem_ofPred_eq,quiet,hj]
  simp only [Set.indicator,hiff,hG w v (fun u i => hv u (some i))]

lemma quiet_eval (hd : 0 < d) (hβ : 0 < β) (hL : ∀ w, valid β (L w))
    (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (z : E d l) (r : ℝ) {C : Set ℝ} (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 β)
    (A : I → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (g : W → ℝ)
    (hg : Measurable g ∧ ∀ w, |g w| ≤ 1)
    (hG : ∀ w v, (∀ u i, cnt (trim z C (L w)) u (A i) =
      cnt (trim z C (L v)) u (A i)) → g w = g v)
    (F : Perm (X d l) → ℝ) (hf : ∀ σ, |F σ| ≤ 1) :
    (∫ w in insEvent L z r C 1, g w * F (term (trim z C (L w))) ∂ρ) =
      volume.real C * ∫ w in insEvent L z r C 0, g w * F (term (trim z C (L w))) ∂ρ := by
  let R (w : W) := trim z C (L w)
  let G (K : ℕ) (w : W) := g w * F (disc hd β K (R w))
  have ht (n : ℕ) : Tendsto (fun K => ∫ w in insEvent L z r C n, G K w ∂ρ) atTop
      (𝓝 (∫ w in insEvent L z r C n, g w * F (term (R w)) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (F := G) (fun _ => (1:ℝ))
      (fun K => (hg.1.mul (disc_meas hd β K (trim_read hm hC z) F)).aestronglyMeasurable)
      (integrable_const _) (fun K => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · unfold G
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hg.2 w) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · refine tendsto_const_nhds.congr' ?_
      exact (cnt_decode hd hβ (trim_valid z C (hL w))).mono
        fun _ h => congrArg (fun σ => g w * F σ) h.symm
  refine tendsto_nhds_unique (ht 1) (((ht 0).const_mul (volume.real C)).congr' ?_)
  refine Eventually.of_forall fun K => Eq.symm ?_
  let B : I ⊕ Fin K → Set ℝ := Sum.elim A (slot β K)
  have hB : ∀ i, MeasurableSet (B i) := by
    rintro (i|i)
    · exact hA i
    exact measurableSet_Ioc
  refine quiet_proj hd hL hm hl z r hC hC' B hB (G K) ?_
  intro w v hv
  unfold G
  rw [hG w v (fun u i => hv u (.inl i))]
  exact congrArg (fun c => g v * F (decode hd K c))
    (show (fun u i => cnt (R w) u (slot β K i)) = (fun u i => cnt (R v) u (slot β K i))
      from funext fun u => funext fun i => hv u (.inr i))

lemma quiet_identity (hd : 0 < d) (hβ : 0 < β) (hL : ∀ w, valid β (L w))
    (hm : Readable L) (hl : countLaw β ρ (fun w => cnt (L w)))
    (z : E d l) (hr : r ≤ β) {C : Set ℝ} (hC : MeasurableSet C) (hC' : C ⊆ Set.Ioc 0 r)
    (A : I → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (g : W → ℝ)
    (hg : Measurable g ∧ ∀ w, |g w| ≤ 1)
    (hG : ∀ w v, (∀ u i, cnt (trim z C (L w)) u (A i) =
      cnt (trim z C (L v)) u (A i)) → g w = g v)
    (F : Perm (X d l) → ℝ) (hf : ∀ σ, |F σ| ≤ 1) :
    (∫ w in insEvent L z r C 1, g w * F (term (L w)) ∂ρ) =
      volume.real C * ∫ w in insEvent L z r C 0, g w * F (term (L w) * step d l z) ∂ρ := by
  have hv : C ⊆ Set.Ioc 0 β := hC'.trans (Set.Ioc_subset_Ioc_right hr)
  have hh := quiet_eval hd hβ hL hm hl z r hC hv A hA g hg hG
    (fun σ => F (σ * step d l z)) (fun _ => hf _)
  refine Eq.trans ?_ (hh.trans (congrArg (volume.real C * ·) ?_))
  · apply setIntegral_congr_fun (ins_meas hm _ _ hC _)
    intro w hw
    exact congrArg (fun σ => g w * F σ) (trim_one hC' (hL w) hw.1 hw.2)
  · apply setIntegral_congr_fun (ins_meas hm _ _ hC _)
    intro w hw
    exact congrArg (fun R => g w * F (term R * step d l z)) (trim_zero hw.2)

end
end Hide801
