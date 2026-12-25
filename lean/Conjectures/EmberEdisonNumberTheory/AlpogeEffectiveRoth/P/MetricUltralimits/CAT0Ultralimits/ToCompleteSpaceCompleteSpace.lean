module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.CAT0Ultralimits.CompleteSpace
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.CAT0Ultralimits.PIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.SurjectiveMkSeparationQuotientTheory
open separationQuotientUltrafilter IsCompleteCAT0
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, IsCompleteCAT0 (X i)]

omit [∀ i, IsCompleteCAT0 (X i)] in
theorem tendstoGtDist_10 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendstoGtDist x y).pow 2

theorem distBound_37 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = geodesicPoint (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => geodesicPoint (x.val i) (y.val i) t,
    filterLeC x ((distBound_108 x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, distIdentity_13 _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem distBound_106 (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = geodesicPoint (x.val i) (y.val i) t) (p : separationQuotientUltrafilter 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_10 w z) ((((tendstoGtDist_10 w x).const_mul (1 - t)).add
    ((tendstoGtDist_10 w y).const_mul t)).sub ((tendstoGtDist_10 x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (dist_sq_geodesicPoint_le (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem toCompleteSpaceCompleteSpace : IsCompleteCAT0 (separationQuotientUltrafilter 𝒰 X o s) where
  toCompleteSpace := completeSpaceInProof
  exists_mid_dist_sq_le p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := distBound_37 x y ht
    exact ⟨mk z, fun w => (distBound_106 x y z ht hz w).trans_eq (by ring)⟩

end ArithmeticProofFramework.SurjectiveMkSeparationQuotientTheory
