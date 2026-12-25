module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MeasureFin
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open RadialMetricAction PointHyperplaneModel
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {L : Type}

theorem spanIdentity_16 {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h) (s : Finset L) (u : L → M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ h (boxSum s u) = boxSum s fun l => FiniteMassSubmoduleSystem.mapFiltration φ h (u l) := by
  unfold boxSum
  induction s.toList with
  | nil => exact coneEqZero φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, coneIdentity, ih, List.map_cons, List.foldr_cons]

theorem diteEqLeftEq_7 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (d : FpSpace p) :
    B.F γ d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem diteEqLeftEq_5 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (φ : FpDual p) :
    B.H γ φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem subgroupEquivEqApp (B : WeightedProjectiveModel p M) (ι : ℕ ↪ ℕ) : ∃ B' : WeightedProjectiveModel p M, ∀ γ, IsBoundedWeight p γ →
    (∀ d, B'.F γ d = B.F γ (zMod_14 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (finsuppLcomapDomain ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.finrankBound B.mass ι, B.φ, B.rank_app⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [diteEqLeftEq_7 _ hγ, diteEqLeftEq_7 _ hγ]
    exact congrArg (fun X : PointHyperplaneModel _ => FiniteMassSubmoduleSystem.mapFiltration B.φ _ (X.F d)) (B.B.finrankBoundIdentity_3 B.mass ι ⟨γ, hγ⟩)
  · rw [diteEqLeftEq_5 _ hγ, diteEqLeftEq_5 _ hγ]
    exact congrArg (fun X : PointHyperplaneModel _ => FiniteMassSubmoduleSystem.mapFiltration B.φ _ (X.H φ)) (B.B.finrankBoundIdentity_3 B.mass ι ⟨γ, hγ⟩)

def toFunInvFun {c : ℝ≥0} (hc : 0 < c) (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ aevalIdentity_12 p c), (aevalIdentity_72 (p := p) γ.2 hc).smul _⟩

theorem indicatorToNNReal_4 {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedWeight (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (toFunInvFun hc γ).1 μ = 0 ∨ ∃ n : ℤ, (toFunInvFun hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (toFunInvFun hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (aevalIdentity_12 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : aevalIdentity_12 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (aevalIdentityMemIco_2 (NNReal.coe_pos.2 hc) hμ).1), aevalIdentity_12, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem measureAevalIdentity {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedWeight (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (aevalIdentity_12 p c) =
      n * ∫ μ, ((toFunInvFun hc γ).1 μ * (toFunInvFun hc γ').1 μ : ℝ) ∂m := by
  have measurableGtENNReal : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurableAevalIdentity _).aemeasurable measurableGtENNReal.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [toFunInvFun, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem spanIdentity_40 (B : WeightedProjectiveModel p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : WeightedProjectiveModel p M, ∀ γ, IsBoundedWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • boxSum Finset.univ fun l => B.F (γ ∘ aevalIdentity_12 p c) (zMod_14 (t l) d)) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → B'.H γ φ = c⁻¹ • boxSum Finset.univ fun l => B.H (γ ∘ aevalIdentity_12 p c) (finsuppLcomapDomain (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := tendstoBound_2 (p := p) ht Finset.univ
  let Y : BoundedWeight → L → PointHyperplaneModel (B.a.comp δ) := fun γ => elimEqMatrix ht hδ (B.B.ofWeight (toFunInvFun hc γ))
  have compat : ∀ γ γ' l l', Compatible (Y γ l) (Y γ' l') := fun γ γ' => genEqGen ht hδ (B.B.topBoxCondition _ _)
  have prod : ∀ γ γ' l l', pairing (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((toFunInvFun hc γ).1 μ * (toFunInvFun hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [disjointLeftBlockEq ht hδ (B.B.topBoxCondition _ _), B.B.pairing_ofWeight_eq_integral]
  choose Z hF hH hV hU using fun γ => existsSpanUniv B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have mulMemOfReal : ∀ γ γ' l, Compatible (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := measureFin Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (aevalIdentity_12 p c))
    (by rw [Measure.smul_apply, aevalIdentityEqZero_5 B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (mulMemOfReal γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.rank_app⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [diteEqLeftEq_7 _ hγ, spanIdentity_3]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((spanIdentity_16 _ _ _ _).trans (spanIdentity fun l _ => ?_))
      exact (diteEqLeftEq_7 B (toFunInvFun hc ⟨γ, hγ⟩).2 _).symm.trans (B.smulEq (aevalIdentity_72 hγ hc) _ (zModNeZero_5 hd))
    · rw [diteEqLeftEq_5 _ hγ, spanIdentity_3]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((spanIdentity_16 _ _ _ _).trans (spanIdentity fun l _ => ?_))
      exact (diteEqLeftEq_5 B (toFunInvFun hc ⟨γ, hγ⟩).2 _).symm.trans (B.smulTopEq (aevalIdentity_72 hγ hc) _ (hφ.finsuppLcomapDomain _))
  · have one : ∀ l, pairing (Y γ l) (Z γ') = ∫ μ, ((toFunInvFun hc γ).1 μ * (toFunInvFun hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [pairing, matrixIdentity]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (mulMemOfReal γ γ')).2, measureAevalIdentity hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.limIcc B.mass _ fun μ => indicatorToNNReal_4 hc hγ).finrankBound B.mass (t l)

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
