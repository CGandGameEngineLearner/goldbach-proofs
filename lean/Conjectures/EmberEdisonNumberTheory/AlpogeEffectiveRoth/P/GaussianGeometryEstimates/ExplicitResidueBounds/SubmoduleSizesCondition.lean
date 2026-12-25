import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ScalarColumnImageDistCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExpIsUnitCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubgroupEquivCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def SubgroupEquivSupportMonomial_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (y : A.M.F) (R : ℕ) (g : subgroupEquiv), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R →
    A.IsFiniteStepGenerated (g • y) ∧ BinaryForms.IsIntegerStepWithin (g • y) R ∧ d.D (g • y) = d.D y

theorem explicitBounds_78 : SubgroupEquivSupportMonomial_2 := fun d _ _ g hF hI =>
  ⟨hF.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, d.actNatAbsEq g hF⟩

def SupportMonomialCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (y : A.M.F) (R k : ℕ), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R →
    A.IsFiniteStepGenerated ((k : ℝ≥0) • y) ∧ BinaryForms.IsIntegerStepWithin ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem smulLeOfEq_2 : SupportMonomialCondition_7 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul_2 (k : ℝ≥0) 0 y
  rw [L2Filtration.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]

def SubmoduleSizesCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → PosCardLeCardVectorData (Z α) (z α) π → S.realInProof_26 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (⌈(ξ : ℝ) * S.hEvenInProof⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.logScale) * ((j : ℕ) + 1) * S.κ * z α + S.logScaleRootAck) ∧
      ∀ P ∈ S.idealNeZero, ∀ E, ZModCondition_2 ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.matrixNeZero P E (Pi.single (α, j) ξ)) ≤ ξ * (S.logScale_2 + S.lamBinEntropy_3
            (S.realInProof_26 + π + p)) + 2

theorem hZNonnegLiftSpec : SubmoduleSizesCondition_4 := by
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  obtain ⟨g, hg⟩ := analyticAtLoc (Z α) (z α) π hZImpl (S.hZNonneg _ hz)
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsBigOCeilLtAddOneTheory.existsAlgebraMapRange d (fL.valuationStrictBound g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsBigOCeilLtAddOneTheory.mapTopMapBot lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.actNatAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  have hζ := S.lamInProof_16 P hP
  obtain ⟨E₀, distInProof_12, hErr_14⟩ := hL P hP
  have loc : Loc (ResidueGeometry.submoduleInProof_60 (z α) 0) := ⟨_, ResidueGeometry.dependsOnSubmodule (z α) 0⟩
  have hoff : ExplicitBoundsCondition (submoduleInProof_91 g
      fun _ : Unit => ResidueGeometry.submoduleInProof_60 (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [ExplicitBoundsCondition, submoduleInProof_91] using hg
  have hCoeffMemExpBound := addBoundAddLeAdd _ _ _ _ _ _ (locZMod _ _ _ _ distInProof_12 (fun _ => loc) g) hoff
  have isOpenMemTarget := hEAddNonneg S (fun _ : Unit => Z α) P (fun u => moveVar g (E₀ u))
    (E ∘ IsBigOReflAsymptoticsTheory.only α) (S.realInProof_26 + π) p (Pi.single ((), j) 1) hP hCoeffMemExpBound
    (zModAddMonoidHom_2 _ _ _ _ hE (IsBigOReflAsymptoticsTheory.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.zMod_5 E₀ _ g distInProof_12.1] at isOpenMemTarget
  have hsmulImpl : S.matrixNeZero P E (Pi.single (α, j) ξ) = ξ • S.matrixNeZero P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hred : A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j)) =
      ξ • (A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j)) := by
    rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticGaussianGeometry.resIdentity_5]
  have weierstrassCurve_31 : dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j))) ≤ 2 :=
    ((ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j))) (g • S.matrixNeZero P E₀ (Pi.single ((), j)
      1))
      ≤ S.logScale_2 := by
    rwa [GaussianGeometry.arithmeticActionLeftMulMatrix, ((A.res P).isometryInProof_2 g).dist_eq]
  have htermImpl : dist ((A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j))) (S.matrixNeZero P E (Pi.single (α, j) 1))
      ≤ S.logScale_2 + S.lamBinEntropy_3 (S.realInProof_26 + π + p) := by
    rw [IsBigOReflAsymptoticsTheory.singleIdentity_23 hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso isOpenMemTarget)
  calc dist (A.reduceFiltration P y) (S.matrixNeZero P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.logScale_2 + S.lamBinEntropy_3 (S.realInProof_26 + π + p)) := by
        refine (dist_triangle _ (A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j))) _).trans
          (add_le_add weierstrassCurve_31 ?_)
        rw [hred, hsmulImpl, RadialMetricAction.distIdentity]
        exact mul_le_mul_of_nonneg_left htermImpl ξ.coe_nonneg
    _ = ξ * (S.logScale_2 + S.lamBinEntropy_3 (S.realInProof_26 + π + p)) + 2 := add_comm _ _

def SubmoduleSizesCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ PosCardLeCardVectorData (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.hEvenInProof⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.dimCondition → S.realInProof_26 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ cardRootAck S z a ∧
      ExplicitBoundsCondition_2 S Z a y
          ((∑ x, (a x : ℝ)) * (S.logScale_2 + S.lamBinEntropy_3 (S.realInProof_26 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.dimCondition_2)) p
        (2 * cardRootAck S z a / S.η)

theorem hcardErr : SubmoduleSizesCondition_3 := by
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  choose y xEqZero ly algebraMapIdentity_8 ry using fun x : σ × Fin n =>
    hZNonnegLiftSpec S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  obtain ⟨Y, err, coreInProof_14, hY⟩ := BoundedDegreeCondition.existsErrSupportMonomial d y S.finrankFinrankPos_2 (r := r) S.hOneLeDimCondition xEqZero
    (fun x => (ly x).lamInProof_2 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at coreInProof_14
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.rootAck * (S.dimCondition : ℝ) ^
      2) ≤
      cardRootAck S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => algebraMapIdentity_8 x
    rw [cardRootAck]
    linarith
  obtain ⟨B, hB, hgood⟩ := filterNotLt S err (cardRootAck S z a) S.η
    hY.valueNonneg_13 S.hValuePos_2 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.valueNonneg_4 hY.fin]
  refine ⟨Y, hY.fin, coreInProof_14, ?_, B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.lamInProof_16 P hP
  have hValueNonneg_2 : S.matrixNeZero P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have hred := hY.red P (fun w => S.matrixNeZero P E w) (fun x => Pi.single x (a x)) hValueNonneg_2
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at hred
  have htermImpl : ∑ x, dist (A.reduceFiltration P (y x)) (S.matrixNeZero P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.logScale_2 + S.lamBinEntropy_3 (S.realInProof_26 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.dimCondition : ℝ) * err P) ≤ S.dimCondition_2 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hgood P hP logHeightInProof_8) (by positivity))
  calc dist (A.reduceFiltration P Y) (S.matrixNeZero P E a) ≤ _ := hred
    _ ≤ _ := add_le_add htermImpl (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end ExplicitBounds.SubalgebraDifferentiableOnCondition
