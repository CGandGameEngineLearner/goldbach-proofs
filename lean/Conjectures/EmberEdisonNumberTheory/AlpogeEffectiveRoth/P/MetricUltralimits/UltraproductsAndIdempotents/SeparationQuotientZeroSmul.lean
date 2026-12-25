module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.CAT0Ultralimits.MkCongr2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)] {s : I → ℝ}
theorem filterLeC_5 (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := RadialMetricAction.valuationIdentity_3 a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def distTendstoNhdsUnique (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, filterLeC_5 a x⟩
private theorem distIdentity_143 (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    dist (mk (distTendstoNhdsUnique a x)) (mk (distTendstoNhdsUnique a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendstoGtDist _ _) (((tendstoGtDist x y).const_mul (a : ℝ)).congr fun i => by
    simp only [distTendstoNhdsUnique, RadialMetricAction.distIdentity]; ring)
theorem separationQuotientMkEqMkEq (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (distTendstoNhdsUnique a x) = mk (distTendstoNhdsUnique a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [distIdentity_143, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s → separationQuotientUltrafilter 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (distTendstoNhdsUnique a x)) (separationQuotientMkEqMkEq a)
def aevalIff : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem smulEqX (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  exact mk_congrImpl (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem smulIdentity_14 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  exact mk_congrImpl (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 0 x = aevalIff := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  exact mk_congrImpl (.of_forall fun i => RadialMetricAction.valueEqZero_3 (x.val i))
theorem distIdentity_10 (a : ℝ≥0) (x y : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  obtain ⟨y, rfl⟩ := surjectiveInProof_2 y
  exact distIdentity_143 a x y
theorem distIdentity_153 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x aevalIff := by
  obtain ⟨x, rfl⟩ := surjectiveInProof_2 x
  exact tendsto_nhds_unique (tendstoGtDist (distTendstoNhdsUnique a x) (distTendstoNhdsUnique b x))
    (((tendstoGtDist x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [distTendstoNhdsUnique, RadialMetricAction.dist_smul_smul_eq_abs_sub]; ring)
end separationQuotientUltrafilter
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)]
    (s : I → ℝ) : RadialMetricAction (separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) where
  zero := separationQuotientUltrafilter.aevalIff
  smul := separationQuotientUltrafilter.smul
  one_smul := separationQuotientUltrafilter.smulEqX
  mul_smul := separationQuotientUltrafilter.smulIdentity_14
  zero_smul' := separationQuotientUltrafilter.zero_smul'
  dist_smul_eq_mul := separationQuotientUltrafilter.distIdentity_10
  dist_smul_smul_eq_abs_sub := separationQuotientUltrafilter.distIdentity_153
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RadialMetricAction (X i)] {s : I → ℝ}
open RadialMetricAction
theorem subfieldIdentityEq (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : a • mk x = mk (distTendstoNhdsUnique a x) := rfl
theorem constIdentity_2 : (0 : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendstoGtLam (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * radius (x.val i)) 𝒰 (𝓝 (radius (mk x))) := tendstoGtDist x ⟨fun _ => 0, 0, by simp⟩
theorem tendstoGtLim (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * conePairing (x.val i) (y.val i)) 𝒰 (𝓝 (conePairing (mk x) (mk y))) := by
  refine (((((tendstoGtLam x).pow 2).add ((tendstoGtLam y).pow 2)).sub ((tendstoGtDist x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [conePairing, mul_pow, sq_abs]
  ring
theorem existsDistBoundBox [∀ i, IsCompleteCAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := distBound_37 x y (t := 1 / 2) (by norm_num)
  refine ⟨distTendstoNhdsUnique 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, IsCompleteCAT0.mid, pIdentitySurjectiveEq x y m (by norm_num) hm, subfieldIdentityEq]
end separationQuotientUltrafilter

end ArithmeticProofFramework
