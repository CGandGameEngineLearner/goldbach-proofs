module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem stepBoundInProof_3 (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [stepEqIcc]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem xEqY_5 {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  ext a
  exact RealValuedLattice.aEqB_3 (h a) (by rw [← rankMeasure_Ici_eq_val_step, ← rankMeasure_Ici_eq_val_step, integralEqIffOfAeLeIntegrableGtEq h hm])

theorem zIdentity_6 {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : x ⊞₂ y = z :=
  xEqY_5 (stepBoundInProof_5 h) (by rwa [addIdentity])

theorem zIdentityAddIdentityEq {x y z : L2Filtration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine zIdentity_6 (fun s t => ?_) (by simp only [addIdentity, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [stepEqIcc]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CompleteRankLattice.infLeInfLeftRelBoundEq (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := stepBoundInProof_3 y z (c - t - a) t
  have h₃ := stepBoundInProof_3 x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendstoGtStep_12 (y : L2Filtration L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CompleteRankLattice.tendstoGtAtTop_6 y.anti
  rwa [y.bot, CompleteRankLattice.val_bot] at this

theorem antitoneAnti_2 {L' J : Type*} [CompleteRankLattice L'] [Fintype J] (y : J → L2Filtration L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalRank L - val (s a) ≤ ∑ j, (totalRank L' - val ((y j).step a))) : IsL2Filtration s := by
  have hvImpl : Antitone fun a => val (s a) := fun a b h => strictMonotoneLe (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine RealValuedLattice.aEqB_3 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendstoGtStep (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := strictMonotoneLe (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CompleteRankLattice.aEqTop ?_
    have lim : Tendsto (fun n : ℕ => totalRank L - ∑ j, (totalRank L' - val ((y j).step (-n)))) atTop (𝓝 (totalRank L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendstoGtStep_4 (y j)).const_sub (totalRank L')).const_sub (totalRank L)
    refine le_of_tendsto' lim fun n => ?_
    have := strictMonotoneLe (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CompleteRankLattice.aEqBot ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendstoGtStep_12 (y j)
    exact ge_of_tendsto' lim fun a => (strictMonotoneLe (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Ioi_mul_val)
      (measurable_id.mul hvImpl.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (padicValRatNonneg _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Iio_mul_sub_val).neg
      (measurable_id.mul (measurable_const.sub hvImpl.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (leTopOrdNonnegLe _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem stepIdentity_16 (x : L2Filtration L) : x.firstMoment = ∫ a, (val (x.step a) - if a ≤ 0 then totalRank L else 0) := by
  simpa [topEqConst, matrixEqMul, totalRank] using stepIdentity_3 ⊤ x

theorem sqEqSqValueNonnegLe (hm : totalRank L = 1) (x : L2Filtration L) : |x.firstMoment| ≤ radius x := by
  have h := matrixLeMul (ofLatticeElement (⊤ : L)) x
  have h₁ : radius (ofLatticeElement (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (valueNonneg _) zero_le_one).1 (by rw [powIdentity_5, one_pow]; exact hm)
  rwa [h₁, topEqConst, matrixEqMul, one_mul, one_mul] at h

end L2Filtration
end ArithmeticProofFramework
