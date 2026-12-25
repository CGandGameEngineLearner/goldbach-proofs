import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.Flat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.Subring
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.InrEqPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

section ModelValuationSubringCondition
variable (d : CardSubMembershipCondition ζ κ j E)

private theorem isHomogeneousIdentity_12 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) i)) = ζ E (inrEqPow n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [botIdentity_11, (d.b.X β).bGt.bot, valueEqZero_186, valueEqZero_87 h d.valuationIdentity_2, isHomogeneousInProof, FiniteMassSubmoduleSystem.coneEqZero]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [addEqSingle h d.valuationIdentity_2 _ ⟨i, lt⟩, lowDigits] using
      d.b.zMod_27 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem isHomogeneousEqAdd_4 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) (i + 1))) = ζ E (inrEqPow n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.pairInProof β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (addEqSingle h d.valuationIdentity_2 (β, true) ⟨i, _⟩).symm

private theorem prodIdentityEqIsHomogeneous (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.prodIdentity_5 β z).up = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0 + z • basisVec 1) (j β + 1))) :=
  congrArg (isHomogeneousInProof (d.b.logLeNatAbs β)) ((d.b.X β).algebraMapEqFinrank z)

private theorem prodIdentityEqIsHomogeneous_2 (β : σ) :
    (d.prodIdentity_5 β 0).up = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) (j β + 1))) := by
  rw [prodIdentityEqIsHomogeneous, _root_.zero_smul, add_zero]

private def prodIdentity_108 : σ × Bool → ArithmeticProofFramework.PrimePowerModules.MatrixZModCondition W.M
  | (β, false) => d.prodIdentity_5 β 0
  | (β, true) => d.uEqToLex β

private theorem prodIdentityEqAdd : ∀ q, (prodIdentity_108 d q).up = ζ E (inrEqPow n q (j q.1 + 1))
  | (β, false) => (prodIdentityEqIsHomogeneous_2 d β).trans (isHomogeneousIdentity_12 d β le_rfl)
  | (β, true) => isHomogeneousEqAdd_4 d β le_rfl

private def subInProof_185 : MeasurableSpaceMeasureFinCellData (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.comapSubmodule (flat σ) (flat σ).measurable

private theorem subMembershipEqAdd_5 : ∃ f : σ × Bool → Lp ℝ 2 (subInProof_185 d).ν,
    (∀ q, f q =ᵐ[(subInProof_185 d).ν] fun x => x q) ∧
      ∀ q, (subInProof_185 d).subMembership (f q) = ζ E (inrEqPow n q (j q.1 + 1)) := by
  have cells : ∀ q a, (subInProof_185 d).cell {x | a ≤ x q} = (prodIdentity_108 d q).up.step a ∧
      (subInProof_185 d).cell {x | a ≤ -x q} = (prodIdentity_108 d q).totalDegreeIffEval.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.cellIff_2.hCellEqProdIdentity β a, d.cellIff_2.hCellEqProdIdentity_2 β a⟩
    · exact ⟨d.cellIff_2.hCellEqStep β a, d.cellIff_2.hCellEqStep_2 β a⟩
  choose f hf subMembership _ using L2Filtration.univLeAdd (subInProof_185 d) cells
  exact ⟨f, hf, fun q => (subMembership q).trans (prodIdentityEqAdd d q)⟩

include d in
private theorem spanGtAdd_3 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    SubMatrixLowRelEqCases (b • ζ E w ⊞₂ boxSum Finset.univ fun q => a q • ζ E (inrEqPow n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.valuationIdentity_2, ← sumEqSpan_2 h d.valuationIdentity_2, ← h.add E _ _ d.valuationIdentity_2]
  exact d.ex.normal E _ d.valuationIdentity_2

include d in
private theorem matrixEqAdd_36 (q q' : σ × Bool) :
    conePairing (ζ E (inrEqPow n q (j q.1 + 1))) (ζ E (inrEqPow n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [matrixEqMin_7 h d.valuationIdentity_2 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def arithmeticInProof_279 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  inrEqPow n (β, false) (j β) + inrEqPow n (β, true) 1 + inrEqPow n (β, false) (j β + 1)

private theorem prodIdentityIdentity_2 (β : σ) : d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up = ζ E (arithmeticInProof_279 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [CardSubMembershipCondition.addSubmonoidGerm, isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity, arithmeticInProof_279, h.add E _ _ d.valuationIdentity_2, h.add E _ _ d.valuationIdentity_2,
    ← isHomogeneousIdentity_12 d β (j β).le_succ, ← isHomogeneousEqAdd_4 d β (Nat.zero_le _),
    ← isHomogeneousIdentity_12 d β le_rfl, prodIdentityEqIsHomogeneous_2]

private theorem stepInProof (β : σ) (a : ℝ) :
    (subInProof_185 d).MeasurableSetCellCondition ((ζ E (arithmeticInProof_279 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, subMembership⟩ := subMembershipEqAdd_5 d
  rw [← prodIdentityIdentity_2 d, show (d.prodIdentity_5 β 0).up = _ from prodIdentityEqAdd d (β, false), ← subMembership]
  exact ((subInProof_185 d).subMembershipIdentity_9 (fun b G hG => d.stepInProof_10 β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def singleInProof_43 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem singleEqAdd_8 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, singleInProof_43 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [singleInProof_43, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem matrixEqMin_16 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    conePairing (ζ E (inrEqPow n q i)) (ζ E (arithmeticInProof_279 n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [arithmeticInProof_279, matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity_232 h d.valuationIdentity_2, matrixEqMin_7 h d.valuationIdentity_2 _ _ hi (d.lt β).le,
    matrixEqMin_7 h d.valuationIdentity_2 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), matrixEqMin_7 h d.valuationIdentity_2 _ _ hi (d.lt β)]

include d in
private theorem matrixEqSingle_4 (β : σ) (q : σ × Bool) :
    conePairing (ζ E (inrEqPow n q (j q.1 + 1))) (ζ E (arithmeticInProof_279 n j β)) =
      singleInProof_43 j β q * ((j q.1 + 1) * κ) := by
  rw [matrixEqMin_16 d β q (d.lt _), singleInProof_43, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem powEqAdd_18 (β : σ) : radius (ζ E (arithmeticInProof_279 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← matrixEqPow]
  nth_rw 2 [arithmeticInProof_279]
  rw [matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity_232 h d.valuationIdentity_2]
  simp only [matrixIdentity (ζ E (arithmeticInProof_279 n j β))]
  rw [matrixEqMin_16 d β _ (d.lt β).le, matrixEqMin_16 d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    matrixEqMin_16 d β _ (d.lt β)]
  simp
  ring

private theorem singleEqAdd_6 (β : σ) :
    ∑ q, singleInProof_43 j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, singleEqAdd_8]
  simp [singleInProof_43]
  field_simp
  ring

private theorem prodIdentityStep (β : σ) (c : ℝ) :
    d.C.MeasurableSetCellCondition ((d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up).step c) := fun F hF => by
  have h := stepInProof d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← prodIdentityIdentity_2 d] at h

private theorem cellLeProdIdentity (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up).step (c + c') := by
  rw [d.singleEqProdIdentity_2, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.cellIff_2.hCellEqProdIdentity, ← d.matrixIdentity_5]
  exact L2Filtration.stepBoundInProof_3 _ _ c c'

private theorem le_length_append_of_length_eq_zero (β : σ) (A : Set (subringInProof σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    rank (d.C.cell A ⊓ (d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, subMembership⟩ := subMembershipEqAdd_5 d
  obtain ⟨μ, _, fst, measurableSetReal, law⟩ :=
    sumEqGaussianReal (subInProof_185 d) hf subMembership (stepInProof d β) (spanGtAdd_3 d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have mvPolynomialEqEval : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := realLeExp μ (v := fun q => (j q.1 + 1) * κ) (r := singleInProof_43 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [singleEqAdd_6]; nlinarith [mvPolynomialEqEval.1]) (by positivity)
    (by rw [singleEqAdd_6]; nlinarith [mvPolynomialEqEval.2])
    (fun c b => by simpa only [matrixEqAdd_36 d, matrixEqSingle_4 d, powEqAdd_18 d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [singleEqAdd_8]; exact h _ hx
  rw [measurableSetReal _ _ hA', fst, show (subInProof_185 d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (subInProof_185 d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [prodIdentityIdentity_2 d]
  exact tail

end ModelValuationSubringCondition

theorem prodIdentityStep_2 : PrimeNeZeroCondition_81 := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.aMemIntermediateField with
    Ξ := fun β c => (d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up).step c
    comapBound := prodIdentityStep d
    inf_le := cellLeProdIdentity d
    tail := fun β A c s hA hs h => le_length_append_of_length_eq_zero d β A c s hA hs h }, rfl⟩

end Arithmetic.AbcPolynomialMethod
