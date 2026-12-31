import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsConditional
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsMoment

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


variable {d l : ℕ} {W : Type} [MeasurableSpace W] {ρ : Measure W}
  [IsProbabilityMeasure ρ] {β r : ℝ} {L : W → Bells d l}
  {I : Type} [Fintype I]

lemma ins_estimate (hd : 0 < d) (hβ : 0 < β) (hL : ∀ w, valid β (L w))
    (hm : Readable L) (hl : Usha409.countLaw β ρ (fun w => cnt (L w)))
    (hr : 0 < r) (hr' : r ≤ β) (C : E d l → Set ℝ)
    (hC : ∀ z, MeasurableSet (C z)) (hC' : ∀ z, C z ⊆ Set.Ioc 0 r)
    (A : I → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (g : W → ℝ)
    (hg : Measurable g ∧ ∀ w, |g w| ≤ 1)
    (hG : ∀ z w v, (∀ u i, cnt (trim z (C z) (L w)) u (A i) =
      cnt (trim z (C z) (L v)) u (A i)) → g w = g v)
    (F : Perm (X d l) → ℝ) (hf : ∀ σ, |F σ| ≤ 1)
    {H : ℝ} (hH : H = ∑ z, volume.real (C z)) (hH' : 0 < H) :
    |(∫ w, g w * F (term (L w)) ∂ρ) -
     (∫ w, g w * (∑ i, volume.real (C i) / H * F (term (L w) * step d l i)) ∂ρ)| ≤
      4 * (d:ℝ) * r + Real.sqrt (1 / H + 2 * (4 * (d:ℝ) * r)) := by
  subst H
  let J (n : ℕ) (i : E d l) := insEvent L i r (C i) n
  have hj (i) : ρ.real (J 1 i) = volume.real (C i) * ρ.real (J 0 i) := by
    have hv := quiet_proj hd hL hm hl i r (hC i) ((hC' i).trans (Set.Ioc_subset_Ioc_right hr'))
      A hA (fun _ => 1) (fun _ _ _ => rfl)
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hv
  have hfg (R : Perm (X d l) → ℝ) (hR : ∀ σ, |R σ| ≤ 1) :
      Measurable (fun w => g w * R (term (L w))) ∧ ∀ w, |g w * R (term (L w))| ≤ 1 := by
    refine ⟨hg.1.mul (term_meas hd hβ hL hm R),fun w => ?_⟩
    rw [abs_mul]
    exact (mul_le_mul (hg.2 w) (hR _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he := insMoment ρ (fun i => volume.real (C i)) (fun _ => measureReal_nonneg)
    hH' (J 0) (J 1) (fun i => ⟨ins_meas hm _ _ (hC i) 0,ins_meas hm _ _ (hC i) 1⟩)
    (a := 4*(d:ℝ)*r) (by positivity)
    (fun i => ins_zero hL hm hl hr hr' i (hC i) (hC' i)) hj
    (fun i j hij => ins_joint hl hr hr' hij (hC i) (hC' i) (hC j) (hC' j))
    (fun w => g w * F (term (L w)))
    (fun i w => g w * F (term (L w) * step d l i)) (hfg F hf)
    (fun i => hfg (fun σ => F (σ * step d l i)) (fun _ => hf _))
    (fun i => quiet_identity hd hβ hL hm hl i hr' (hC i) (hC' i) A hA g hg (hG i) F hf)
  refine Eq.trans_le ?_ he
  apply congrArg (fun b => |(∫ w, g w * F (term (L w)) ∂ρ) - b|)
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end
end Hide801
