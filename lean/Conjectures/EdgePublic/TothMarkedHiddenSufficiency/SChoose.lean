import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.STag

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
variable {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {S P A : W → Perm (X d l)} {g : W → ℝ} {β : ℝ}
  {F : (Fin r → X d l) → Perm (X d l) → ℝ}

omit [IsProbabilityMeasure ρ] in
lemma choose_best (u : Fin r → X d l) (S P : W → Perm (X d l)) (g : W → ℝ)
    (ρ : Measure W) (F : (Fin r → X d l) → Perm (X d l) → ℝ) :
    ∃ v : Fin r → X d l, (Function.Injective u → Function.Injective v) ∧
      ∀ v', |weigh ρ S (mark u v' P g) (F v')| ≤ |weigh ρ S (mark u v P g) (F v)| := by
  let B (v) := |weigh ρ S (mark u v P g) (F v)|
  obtain ⟨v,_,hv⟩ := exists_max_image univ B ⟨u,mem_univ _⟩
  by_cases h : Function.Injective u → Function.Injective v
  · exact ⟨v,h,fun v' => hv v' (mem_univ v')⟩
  have he (w) : P w ∘ u ≠ v := by
    intro hw
    apply h
    rw [← hw]
    exact (P w).injective.comp
  have hz : B v = 0 := by simp [B,weigh,mark,tag,he]
  exact ⟨u,id,fun v' => (hv v' (mem_univ v')).trans (hz.trans_le (abs_nonneg _))⟩

lemma weigh_int (hs : Law β ρ S) (hg : TestBound g)
    {f : Perm (X d l) → ℝ} (hf : ∀ σ, |f σ| ≤ 2) :
    Integrable (fun w => g w * f (S w)) ρ := by
  apply Integrable.of_bound (hg.1.mul (hs f).1).aestronglyMeasurable 2
  exact ae_of_all _ fun w => by
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 _)).trans (hf _)

set_option maxHeartbeats 450000 in
lemma weigh_cover (hs : Law β ρ S) (ha : Law β ρ A) (hg : TestBound g)
    (he : ∀ w, S w = P w * A w * (P w)⁻¹)
    (hm : ∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (P w)))
    (u : Fin r → X d l) (T : Finset (Fin r → X d l)) (hF : ∀ v σ, |F v σ| ≤ 2)
    (hc : ∀ π σ : Perm (X d l), F (π ∘ u) (π * σ * π⁻¹) = F u σ) :
    |weigh ρ A g (F u)| ≤
      ∑ v ∈ T, |weigh ρ S (mark u v P g) (F v)| + 2 * ρ.real {w | P w ∘ u ∉ T} := by
  let U (v : Fin r → X d l) (w : W) := mark u v P g w * F v (S w)
  have hu (v) (_ : v ∈ T) : Integrable (U v) ρ :=
    weigh_int hs (mark_bound hm hg u v) (hF v)
  let B := {w | P w ∘ u ∉ T}
  have hB : MeasurableSet B := by
    let b (π : Perm (X d l)) : ℝ := if π ∘ u ∈ T then 0 else 1
    have hb : B = {w | b (P w) = 1} := by ext; simp [B,b]
    rw [hb]
    exact measurableSet_eq_fun (hm b) measurable_const
  have hsum (w) : (∑ v ∈ T, U v w) =
      if P w ∘ u ∈ T then g w * F u (A w) else 0 := by
    simp only [U,mark,tag,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,he,hc]
  have hdiff : |weigh ρ A g (F u) - ∑ v ∈ T, weigh ρ S (mark u v P g) (F v)| ≤
      2 * ρ.real B := by
    change |(∫ w, g w * F u (A w) ∂ρ) - ∑ v ∈ T, (∫ w, U v w ∂ρ)| ≤ _
    rw [← integral_finsetSum _ hu,← integral_sub (weigh_int ha hg (hF u))
      (integrable_finsetSum _ hu),← Real.norm_eq_abs]
    have hi : Integrable (fun w => 2 * B.indicator (fun _ => (1:ℝ)) w) ρ :=
      ((integrable_const (1:ℝ)).indicator hB).const_mul _
    refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs,hsum]
      by_cases hw : P w ∘ u ∈ T
      · simp [Set.indicator,B,hw]
      simp only [ite_eq_right hw,sub_zero,Set.indicator_of_mem (show w ∈ B from hw),mul_one,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 _)).trans (hF _ _)
    rw [integral_const_mul,← integral_indicator_one hB]
    rfl
  have h' := abs_sub_abs_le_abs_sub (weigh ρ A g (F u))
    (∑ v ∈ T, weigh ρ S (mark u v P g) (F v))
  exact (sub_le_iff_le_add'.mp (h'.trans hdiff)).trans
    (add_le_add_left (abs_sum_le_sum_abs _ _) _)

end
end Mask847
