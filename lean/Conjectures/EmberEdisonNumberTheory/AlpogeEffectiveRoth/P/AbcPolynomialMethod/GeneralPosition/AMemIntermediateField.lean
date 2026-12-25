module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.ZetaSingleInduction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.Flat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.Subring
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.InrEqPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

private theorem stepInProof_16 {Ω L : Type} [MeasurableSpace Ω] [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L) {x x' : L2Filtration L}
    (o : L2Filtration.IsOpposite x x') (h : ∀ F, MeasurableSet F → L2Filtration.PairingsCancelAt x x' (C.cell F)) (c : ℝ) : C.MeasurableSetCellCondition (x.step c) := by
  refine (C.sEqStep_2 _).2 fun f => ((C.subMembership_10 f).sEqStep x).2 ?_ c
  have comapBound : ∀ g, conePairing x (C.subMembership g) + conePairing x' (C.subMembership g) = 0 := fun g => by
    rw [matrixIdentity x, matrixIdentity x']
    exact (o.sEqStep _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [comapBound f, comapBound (-f), (C.subMembership_10 f).matrixNonpos x, (C.subMembership_10 f).matrixNonpos x']

namespace CardSubMembershipCondition
open MeasureGeLeExpMulMgfCharFunDualTheory
variable (d : CardSubMembershipCondition ζ κ j E)

private theorem isHomogeneousIdentity_7 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) i)) = ζ E (inrEqPow n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [botIdentity_11, (d.b.X β).bGt.bot, valueEqZero_186, valueEqZero_87 h d.valuationIdentity_2, isHomogeneousInProof, FiniteMassSubmoduleSystem.coneEqZero]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [addEqSingle h d.valuationIdentity_2 _ ⟨i, lt⟩, lowDigits] using d.b.zMod_27 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem isHomogeneousEqAdd_2 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) (i + 1))) = ζ E (inrEqPow n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.pairInProof β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (addEqSingle h d.valuationIdentity_2 (β, true) ⟨i, _⟩).symm

private theorem prodIdentityEqSpan (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.prodIdentity_5 β z).up = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0 + z • basisVec 1) (j β + 1))) :=
  congrArg (isHomogeneousInProof (d.b.logLeNatAbs β)) ((d.b.X β).algebraMapEqFinrank z)

private theorem prodIdentityEqSpan_2 (β : σ) : (d.prodIdentity_5 β 0).up = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) (j β + 1))) := by
  rw [prodIdentityEqSpan, _root_.zero_smul, add_zero]

private def mvPolynomialInProof_3 : σ × Bool → MatrixZModCondition W.M
  | (β, false) => d.prodIdentity_5 β 0
  | (β, true) => d.uEqToLex β

private theorem subringToVal : ∀ q, (d.mvPolynomialInProof_3 q).up = ζ E (inrEqPow n q (j q.1 + 1))
  | (β, false) => (d.prodIdentityEqSpan_2 β).trans (d.isHomogeneousIdentity_7 β le_rfl)
  | (β, true) => d.isHomogeneousEqAdd_2 β le_rfl

private def subringMvPolynomial_2 : MeasurableSpaceMeasureFinCellData (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.comapSubmodule (flat σ) (flat σ).measurable

private theorem univLeAdd : ∃ f : σ × Bool → Lp ℝ 2 d.subringMvPolynomial_2.ν,
    (∀ q, f q =ᵐ[d.subringMvPolynomial_2.ν] fun x => x q) ∧ ∀ q, d.subringMvPolynomial_2.subMembership (f q) = ζ E (inrEqPow n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.subringMvPolynomial_2.cell {x | a ≤ x q} = (d.mvPolynomialInProof_3 q).up.step a ∧ d.subringMvPolynomial_2.cell {x | a ≤ -x q} = (d.mvPolynomialInProof_3 q).totalDegreeIffEval.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.cellIff_2.hCellEqProdIdentity β a, d.cellIff_2.hCellEqProdIdentity_2 β a⟩
    · exact ⟨d.cellIff_2.hCellEqStep β a, d.cellIff_2.hCellEqStep_2 β a⟩
  choose f hf subMembership _ using L2Filtration.univLeAdd d.subringMvPolynomial_2 cells
  exact ⟨f, hf, fun q => (subMembership q).trans (d.subringToVal q)⟩

include d in
private theorem spanGtAdd_2 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    SubMatrixLowRelEqCases (b • ζ E w ⊞₂ boxSum Finset.univ fun q => a q • ζ E (inrEqPow n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.valuationIdentity_2, ← sumEqSpan_2 h d.valuationIdentity_2, ← h.add E _ _ d.valuationIdentity_2]
  exact d.ex.normal E _ d.valuationIdentity_2

include d in
private theorem matrixEqAdd_18 (q q' : σ × Bool) : conePairing (ζ E (inrEqPow n q (j q.1 + 1))) (ζ E (inrEqPow n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [matrixEqMin_7 h d.valuationIdentity_2 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem measureIdentity_48 : d.subringMvPolynomial_2.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, subMembership⟩ := d.univLeAdd
  rw [measureIdentity_21 d.subringMvPolynomial_2 hf subMembership (fun a => by simpa using d.spanGtAdd_2 0 a 0) fun q q' ne => by simp [d.matrixEqAdd_18, ne]]
  simp only [← matrixEqPow, d.matrixEqAdd_18, ite_true]

theorem castGtNeSec : d.C.ν = existsCastSubmatrix j κ := (flat σ).map_measurableEquiv_injective (d.measureIdentity_48.trans (flatEqMeasure j κ).symm)

private theorem singleEqProdIdentity_3 (β : σ) : fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.prodIdentity_5 β (p ^ j β)).up := by
  rw [d.singleEqProdIdentity_2, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem singleIdentity_26 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (morGt ⁻¹' F) ⊔
        (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (morGt ⁻¹' F)ᶜ := by
  rw [d.singleEqProdIdentity_3]
  exact stepInProof_16 (d.C.comapSubmodule morGt measurableMorGt) (d.prodIdentity_5 β _).topInProof (fun _ => d.prodIdentityCell β _) c F hF
def addSubmonoidGerm (β : σ) : W.M.F := isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) (j β)) ⊞₂ (d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) 1))
private theorem isHomogeneousIdentity_10 (β : σ) : d.addSubmonoidGerm β = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (subringInProof_141 p (j β))) :=
  congrArg (isHomogeneousInProof (d.b.logLeNatAbs β)) (subringIdentity_16 (d.b.X β).bGt.toSubfieldSubringMassModulesData)
theorem matrixIdentity_5 (β : σ) : (d.prodIdentity_5 β 0).up ⊞₂ (d.prodIdentity_5 β (p ^ j β)).up = d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up := by
  rw [prodIdentityEqSpan_2, prodIdentityEqSpan, isHomogeneousIdentity_10, ← FiniteMassSubmoduleSystem.coneIdentity, ← FiniteMassSubmoduleSystem.coneIdentity, zModEqSubring (d.b.X β).bGt.toSubfieldSubringMassModulesData]

private theorem isHomogeneousInProof_42 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    L2Filtration.PairingsCancelOnSteps (isHomogeneousInProof (d.b.logLeNatAbs β') ((d.b.X β').ζ (isHomogeneousMemAlgebraMap (basisVec l) (j β' + 1)))) (isHomogeneousInProof (d.b.logLeNatAbs β') ((d.b.X β').ζ (hyp 1 l)))
      (d.addSubmonoidGerm β) := by
  have topInProof : L2Filtration.IsOpposite ((d.b.X β').ζ (isHomogeneousMemAlgebraMap (basisVec l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').bGt.toSubfieldSubringMassModulesData.topInProof (.inl (submoduleFgSpanSingleton _ _)) (.inr (filterUpwardsEventuallyNeAtTop 1 l)) (addEqSpan (basisVec l : VectorModPow p (j β')) ▸ isComplSpan 1 l)
  rw [isHomogeneousIdentity_10]
  rcases eq_or_ne β β' with rfl | ne
  · exact coneInProof_4 _ _ topInProof (subringInProof_149 (d.b.X β).bGt.toSubfieldSubringMassModulesData hl)
  · rw [(coneInProof_5 _ _ topInProof).sEqStep, d.b.supportIdentity _ _ _ _ ne (.inl subringInProof_167) (.inl (submoduleFgSpanSingleton _ _)),
      d.b.supportIdentity _ _ _ _ ne (.inl subringInProof_167) (.inr (filterUpwardsEventuallyNeAtTop 1 l)), add_zero]

theorem stepInProof_10 (β : σ) (a : ℝ) : d.C.MeasurableSetCellCondition ((d.addSubmonoidGerm β).step a) :=
  d.cellIff_2.comapBound _ fun β' => ⟨by
    rw [MatrixZModCondition.MeasurableSetCellCondition, prodIdentityEqSpan_2]
    exact d.isHomogeneousInProof_42 β β' (.inl rfl) a, d.isHomogeneousInProof_42 β β' (.inr rfl) a⟩

private def cellInProof_4 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  inrEqPow n (β, false) (j β) + inrEqPow n (β, true) 1 + inrEqPow n (β, false) (j β + 1)

private theorem prodIdentityIdentity_2 (β : σ) : d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up = ζ E (cellInProof_4 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [addSubmonoidGerm, isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity, cellInProof_4, h.add E _ _ d.valuationIdentity_2, h.add E _ _ d.valuationIdentity_2, ← d.isHomogeneousIdentity_7 β (j β).le_succ,
    ← d.isHomogeneousEqAdd_2 β (Nat.zero_le _), ← d.isHomogeneousIdentity_7 β le_rfl, prodIdentityEqSpan_2]

private theorem stepInProof (β : σ) (a : ℝ) : d.subringMvPolynomial_2.MeasurableSetCellCondition ((ζ E (cellInProof_4 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, subMembership⟩ := d.univLeAdd
  rw [← d.prodIdentityIdentity_2, show (d.prodIdentity_5 β 0).up = _ from d.subringToVal (β, false), ← subMembership]
  exact (d.subringMvPolynomial_2.subMembershipIdentity_9 (fun b G hG => d.stepInProof_10 β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def singleInProof_12 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem singleEqAdd_5 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, singleInProof_12 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [singleInProof_12, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem matrixEqMin_11 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : conePairing (ζ E (inrEqPow n q i)) (ζ E (cellInProof_4 n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [cellInProof_4, matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity_232 h d.valuationIdentity_2, matrixEqMin_7 h d.valuationIdentity_2 _ _ hi (d.lt β).le,
    matrixEqMin_7 h d.valuationIdentity_2 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), matrixEqMin_7 h d.valuationIdentity_2 _ _ hi (d.lt β)]

include d in
private theorem matrixEqSingle_2 (β : σ) (q : σ × Bool) :
    conePairing (ζ E (inrEqPow n q (j q.1 + 1))) (ζ E (cellInProof_4 n j β)) = singleInProof_12 j β q * ((j q.1 + 1) * κ) := by
  rw [d.matrixEqMin_11 β q (d.lt _), singleInProof_12, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem powEqAdd_12 (β : σ) : radius (ζ E (cellInProof_4 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← matrixEqPow]
  nth_rw 2 [cellInProof_4]
  rw [matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity_232 h d.valuationIdentity_2]
  simp only [matrixIdentity (ζ E (cellInProof_4 n j β))]
  rw [d.matrixEqMin_11 β _ (d.lt β).le, d.matrixEqMin_11 β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.matrixEqMin_11 β _ (d.lt β)]
  simp
  ring

private theorem singleEqAdd_3 (β : σ) :
    ∑ q, singleInProof_12 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, singleEqAdd_5]
  simp [singleInProof_12]
  field_simp
  ring

theorem cellLeExp (β : σ) (A : Set (subringInProof σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    rank (d.C.cell A ⊓ (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, subMembership⟩ := d.univLeAdd
  obtain ⟨μ, _, fst, measurableSetReal, law⟩ := sumEqGaussianReal d.subringMvPolynomial_2 hf subMembership (d.stepInProof β) (d.spanGtAdd_2 _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have mvPolynomialEqEval : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.prodIdentity_5 β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (cellInProof_4 n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.prodIdentity_5 β 0).up.step a := by
      rw [← d.cellIff_2.hCellEqProdIdentity]
      exact d.C.cellBound hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.prodIdentityIdentity_2, ← d.matrixIdentity_5]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (L2Filtration.stepBoundInProof_3 _ _ a a'))
  have tail := realLeExp μ (v := fun q => (j q.1 + 1) * κ) (r := singleInProof_12 j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [singleEqAdd_3]; nlinarith [mvPolynomialEqEval.1]) (by positivity)
    (by rw [singleEqAdd_3]; nlinarith [mvPolynomialEqEval.2])
    (fun c b => by simpa only [d.matrixEqAdd_18, d.matrixEqSingle_2, d.powEqAdd_12, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [singleEqAdd_5]; exact (h _ hx).2
  rw [measurableSetReal _ _ hA', fst, show d.subringMvPolynomial_2.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.subringMvPolynomial_2.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.singleEqProdIdentity_3]
  exact (RealValuedLattice.strictMonotoneLe inside).trans tail
def aMemIntermediateField : MatrixMvPolynomialMatrixZeroLocus p W.M j κ where
  C := d.C
  law := d.castGtNeSec
  Y z s t := (fractionRingSubring ζ j E z s t).step
  oneIdentity_7 := d.stepEqCell
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.aevalEqU z h)
  move := d.move
  singleIdentity_26 := d.singleIdentity_26
  meet := d.cellLeExp
end CardSubMembershipCondition

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
