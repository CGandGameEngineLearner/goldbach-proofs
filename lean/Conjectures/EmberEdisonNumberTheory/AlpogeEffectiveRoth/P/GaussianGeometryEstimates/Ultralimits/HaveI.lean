module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SlCls

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework
open RadialMetricAction

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem continuousInProof_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.mk_one fun y y' => (v.integralIdentityIdentity y y').1.trans (L2Filtration.distBound_2 v.totalRank_eq_one y y')).continuous

theorem subLeDist_10 (y y' : L2Filtration 𝔏) {n} (hn : v.integralIdentity n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Point.o := by
  have h := (v.integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn v.integralIdentityEqZero
  rw [v.valueEqZero_16, v.valueEqZero_16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 v.totalRank_eq_one y y') dist_nonneg)

theorem continuousGt_16 {n} (hn : v.integralIdentity n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Point.o) fun y y' =>
    (v.subLeDist_10 y y' hn).trans_eq (mul_comm _ _)).continuous
end GeometryPlace

namespace Ultralimits.IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)

abbrev IntegralIdentityPrimesCarrier : Type := {n ∈ P.v.B | P.v.integralIdentity n = 0}

theorem integralIdentityMembership (g : ProjectiveVarietiesImpl) (n : IntegralIdentityPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.integralIdentity n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralIdentityIdentity g _).trans n.2.2⟩

instance : MulAction ProjectiveVarietiesImpl (IntegralIdentityPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralIdentityMembership P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarietiesImpl (IntegralIdentityPrimesCarrier P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def haveIInProof_3 (ι : S.X → L2Filtration P.𝔏) : S.MetricSpaceBotGtMulActionRepData :=
  haveI := P.v.integralIdentityIdentity_5.iccHaveI
  { B := IntegralIdentityPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.integralIdentityMem _, (P.v.integralIdentityIdentity (ι x) (ι x)).2.1⟩
    limUnderAtTop := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → L2Filtration P.𝔏} (h : MetricSpaceMatrixSlData ι) (isMaximalIffAlgebraMap : ∀ x, (ι x).shiftByNegFirstMoment = ι x)
  (val : ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → ι x = P.cls y)

include h isMaximalIffAlgebraMap val in
theorem haveIInProof_5 : (haveIInProof_3 P ι).ModelCondition := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.distIdentity_32).continuous
  have base : ((haveIInProof_3 P ι).ν 0).1 = L2Point.o := by
    change P.v.isUnitIffEval (ι 0) = L2Point.o
    rw [h.aevalIff, P.v.integralIdentityEq]
  have hProjectiveVarietiesInl : ∀ (g : ProjectiveVarietiesImpl) (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toGaussianGeometry.actFiltration (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.valuationStrictBound g).1 (T2SpaceCeilNatCastTheory.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousInProof_52.comp (cont.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousInProof_52.comp cont)) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · exact (P.v.integralIdentityIdentity (ι x) (ι y)).1.trans_eq (by rw [isMaximalIffAlgebraMap, isMaximalIffAlgebraMap, h.distIdentity_32])
  · change dist (P.v.isUnitIffEval (ι x)) ((haveIInProof_3 P ι).ν 0).1 = _
    rw [base, P.v.distIdentity_5, isMaximalIffAlgebraMap, h.idealEqLog]
  · have := P.v.distSubZero (ι x) p.1 q.1 t ht
    rwa [← P.v.integralIdentityIdentity_5.haveIInProof p q ht] at this
  · change P.v.b (ι x) ((haveIInProof_3 P ι).ν 0).1 = 0
    rw [base, P.v.valueEqZero_16]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.natAbsEqMul t 0, L2Filtration.natAbsEqX]
  · refine continuousExtOnEq (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuousGt_16 (g • p).2.2).comp (cont.comp (isometryGt g).continuous))
      ((P.v.continuousGt_16 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.sumCongrEq c y g _ sl]
  · have := (P.v.integralIdentityIdentity (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [isMaximalIffAlgebraMap, isMaximalIffAlgebraMap, h.distIdentity_32] at this
    exact (le_abs_self _).trans this
  · have := (P.v.matrixEqDist (ι x) (ι z)).1
    rwa [isMaximalIffAlgebraMap, isMaximalIffAlgebraMap, h.matrixInProof] at this
  · have := (P.v.matrixEqDist (ι x) (ι x)).2 p.1 p.2.2
    rwa [isMaximalIffAlgebraMap, h.idealEqLog, ← base] at this

include h val in
theorem haveIInProof_4 : LogBoundInlConditionFilterRepData u (haveIInProof_3 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, lab, sl, e⟩ := hy.lamIdentity_17 (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', lab', sl', e'⟩ := hy'.lamIdentity_17 (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.naturalInProof_18 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, lab i, lab' i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.isUnitIffEval (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.lamIdentity_17 (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.lamIdentity_17 (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.lamInProof_30 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Ultralimits.IndepCondition

end ArithmeticProofFramework
