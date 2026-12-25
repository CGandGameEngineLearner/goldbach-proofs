module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.StepCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.XIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FinInf

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

theorem iocIdentity_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ')
    (hc : StepCondition_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinaryForms.IsIntegerStepWithin (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', InfLeSupIsModularLatticeTheory.iocIdentity_11 h h' hc φ⟩

theorem InlCondition.addIdentity_210 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntegralIdentityLogCondition.tendstoBound_3 h.1).1.add (IntegralIdentityLogCondition.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsModularLatticeTheory.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]

private theorem InlCondition.distBound_29 (h : S.InlCondition y x.1) (a : ℕ) : ∃ w, S.InlCondition w (S.inlConditionLeDist a x).1 ∧
    (∀ i, BinaryForms.IsIntegerStepWithin (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsModularLatticeTheory.StepCondition_5 (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hvImpl, le, close, -⟩ := InlCondition.inlConditionLeDist h a
  choose w fin hD isOpenMemTarget int steps using fun i => InfLeSupIsModularLatticeTheory.distBound_29 S.d (h.1.fin i) (lab i) (a * S.lam i)
  have isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (OfBoundTransIsLittleOTheory.cBound_12 hvImpl fin isIntegralIff ?_ (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, isIntegralIff, steps⟩
  · simpa only [Nat.cast_mul] using (TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment, close i, isOpenMemTarget i]
  · filter_upwards [(IntegralIdentityLogCondition.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TransIsBigOCeilLtAddOneTheory.lamPos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.InlCondition y x.1) (hw : S.InlCondition w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, BinaryForms.IsIntegerStepWithin (y i) (ρ i)) (isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logBound_16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCondition x z)) := by
  have ok : (P₀ R).SubringLamCondition R := valuationSubringEqOne.1
  have lim := (S.infInProof_3 ok).logBound_16 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, isIntegralIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.logPos_7] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem addIdentity_452 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCondition (S.inlConditionLeDist a x ⊞ S.inlConditionLeDist a x') (S.inlConditionLeDist a z) =
      S.indepCondition (S.inlConditionLeDist a x) (S.inlConditionLeDist a z) + S.indepCondition (S.inlConditionLeDist a x') (S.inlConditionLeDist a z) := by
  obtain ⟨v, hvImpl, int, steps⟩ := h.distBound_29 a
  obtain ⟨v', hv', isIntegralIff, steps'⟩ := h'.distBound_29 a
  obtain ⟨w, hw, hDistBound_29, -⟩ := (S.inlConditionRep z).distBound_29 a
  have mulMemOfReal : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have fueterPolyaConjectureStatement := tendstoGtLam_30 (x := S.inlConditionLeDist a x ⊞ S.inlConditionLeDist a x') (hvImpl.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (isIntegralIff i)) hDistBound_29 (fun i => le_of_eq (by ring)) mulMemOfReal
  refine tendsto_nhds_unique fueterPolyaConjectureStatement (((tendstoGtLam_30 hvImpl hw int hDistBound_29 mulMemOfReal mulMemOfReal).add
    (tendstoGtLam_30 hv' hw isIntegralIff hDistBound_29 mulMemOfReal mulMemOfReal)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsModularLatticeTheory.logBoundIdentity_4 S.d (int i) (isIntegralIff i) ((steps i).stepCondition_7 (steps' i) hi), add_div]

theorem InlCondition.addIdentity_196 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (y i) (y' i)) (z : S.X) : S.indepCondition (x ⊞ x') z = S.indepCondition x z + S.indepCondition x' z := by
  have bGt := S.bGt (valuationSubringEqOne (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.inlConditionLeDist a x) atTop (𝓝 x) := fun x =>
    (S.tendstoGtAtTop_11 x).comp tendsto_natCast_atTop_atTop
  have point := (bGt.continuousInProof_27.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.inlConditionLeDist a x ⊞ S.inlConditionLeDist a x') atTop (𝓝 (x ⊞ x')) :=
    (MetricSpaceZeroMulActionCombClass.continuousGt.tendsto (x, x')).comp (f := fun a : ℕ => (S.inlConditionLeDist a x, S.inlConditionLeDist a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (bGt.tendstoGtLam_9 box point)
    (((bGt.tendstoGtLam_9 (clip x) point).add (bGt.tendstoGtLam_9 (clip x') point)).congr fun a =>
      (addIdentity_452 h h' hc z a).symm)

private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lamBound_22.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem matrixInProof_24.tendstoGtPrimes (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.withZeroMultiplicative T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendstoTendstoGt R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', oneLeLam_4 (S := S)] with i hi hi' one
  have sup := S.d.degBoundInProof (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (primesNonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem matrixInProof_24.valueNonneg_75 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') ((oneLeLam_4 (S := S)).mono fun _ one =>
    div_nonneg (primesNonneg _ _) (by linarith))

private theorem matrixInProof_24.tendstoGtLam_26 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamNatAbs T i) (S.lamNatAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ringHomEqSupport (T ⊔ T') + S.ringHomEqSupport (T ⊓ T') - S.ringHomEqSupport T - S.ringHomEqSupport T' - S.withZeroMultiplicative T T')) := by
  refine ((((((h.submoduleEqTop h').tendstoGtDeg.add (h.degreeOfLeN h').tendstoGtDeg).sub h.tendstoGtDeg).sub h'.tendstoGtDeg).sub
    (h.tendstoGtPrimes h'))).congr' ?_
  filter_upwards [S.lamBound_3] with i one
  rw [lamNatAbs, lamNatAbs, InfLeSupIsModularLatticeTheory.primesLogEqDeg S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem natAbsInProof_12 (le : T' ≤ T) (i : ℕ) : StepCondition_4 (S.lamNatAbs T i) (S.lamNatAbs T' i) :=
  ((InfLeSupIsModularLatticeTheory.stepCondition_11 _ _).natAbsInProof _).stepCondition_7 ((InfLeSupIsModularLatticeTheory.stepCondition_11 _ _).natAbsInProof _) (InfLeSupIsModularLatticeTheory.stepCondition_14 (le i))

theorem matrixInProof_24.addBound_204 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have col := depthLeE (c := 1) valuationSubringEqOne.1 rfl (S.valuationLePow_3.ν (P₀ R) z) h.inlCondition_3 h'.inlCondition_3
    (fun i => (one_mul (S.lam i)).symm ▸ supportMonomialLam T i) (fun i => (one_mul (S.lam i)).symm ▸ supportMonomialLam T' i)
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  rw [valuationSubringEqOne.2, one_mul, h.supIdentityBoxEq h'] at col
  have chain := (h.submoduleEqTop h').inlCondition_3.addIdentity_196 (h.degreeOfLeN h').inlCondition_3 (.of_forall (natAbsInProof_12 inf_le_sup)) z
  change S.indepCondition _ z + S.indepCondition _ z - S.indepCondition _ z ≤ _ at col
  simp only [matrixPowerSeries]
  linarith

theorem evalIff (S : IndepCondition R) : S.valuationLePow_3.UltrafilterTendstoAtTopRepData := by
  intro u u' ξ finiteIndexInProof x z hu hu' e
  have size : R.logHeightLeFinrank_2 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact valuationSubringEqOne.2
  have mvPolynomialInProof_4 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (valuationSubringInProof.inf u).SubringLamCondition R → (𝔡 : ℝ) = (valuationSubringInProof.inf u).depth R →
      (valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation _).limUnderAtTop x ((S.surjectiveIffValuation (.inf u)).ν (ξ • z)) =
        S.infLog (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hFractionalIdealDistinct_2 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hFractionalIdealDistinct_2 ▸ hu.2.2 u rfl)).ne'
    rw [S.valuationSubringIdentity_3 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) valuationSubringEqOne.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hFractionalIdealDistinct_2, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (valuationSubringInProof.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hFractionalIdealDistinct_2
  lift (valuationSubringInProof.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with liftValuationSubring_2 liftValuationSubring
  rw [hFractionalIdealDistinct_2, liftValuationSubring]
  refine (mvPolynomialInProof_4 ξ 𝔡 hu hFractionalIdealDistinct_2).trans (Eq.trans ?_ (mvPolynomialInProof_4 finiteIndexInProof liftValuationSubring_2 hu' liftValuationSubring).symm)
  rw [show ξ * 𝔡 = finiteIndexInProof * liftValuationSubring_2 by exact_mod_cast e]

end IndepCondition
end ArithmeticProofFramework.Ultralimits
