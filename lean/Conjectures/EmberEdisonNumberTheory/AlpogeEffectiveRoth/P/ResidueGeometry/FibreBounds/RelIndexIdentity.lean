module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.CeilAnti
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.ElimBoundMembership
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SubgroupZMod

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev matrixInProof_152 (a b : ℕ) : MatrixZModCondition Ω := X.powBoundInProof_16 (submatrixEqMul a b)
abbrev polynomialInProof_2 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (primrecGtUnpair_2 0 a b s)
abbrev wfDvdMonoidComap (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.F := ceilInProof (X.nlImpl a) (polynomialInProof_2 X a b 1) s
abbrev relIndexIdentity (a b : ℕ) (s : OnePoint (PrimeFieldClosure p)) : Ω.F := elimBoundMembership (X.ζ (aevalIdentity_2 (basisVec a))) (polynomialInProof_2 X a b 1) (X.ζ (aevalIdentity_2 (basisVec b))) s

omit [Fact p.Prime] in
theorem aevalIdentity_59 (v : VectorModPow p m) : ModulesCondition (aevalIdentity_2 v) := .inl (Submodule.fg_span_singleton v)
theorem valueEqZero_306 (a : ℕ) (c : ℝ) : (X.nlImpl a).up.rankMeasure {c} = 0 := by
  rw [X.aevalIdentityIdentity_2, X.aevalIdentityIdentity_27 (a := a) Finsupp.single_eq_same, X.aevalIdentityEqZero_2]

include h
theorem matrixEqSpan_2 : (matrixInProof_152 X a b).up = X.ζ (.span _ {basisVec a, basisVec b}) := by rw [(X.powBoundEqSubring _ (finsuppAddApplyMem h)).1, spanIdentity_74 h]
theorem matrixPolynomial_2 (s : ZMod (p ^ (m + 1))) : (matrixInProof_152 X a b).DifferentiableOnIccCondition (polynomialInProof_2 X a b s) :=
  X.powBoundInProof_24 (.inl (aevalIdentitySup 0 s)) (leAntisymmLeISupOfLe ((spanBound_12 0 s).trans (spanIdentity_74 h).ge))
theorem matrixInProof_415 (s : OnePoint (PrimeFieldClosure p)) : (matrixInProof_152 X a b).DifferentiableOnIccCondition (wfDvdMonoidComap X a b s) :=
  topKeep (X.powBoundInProof_86 _ _).1 (matrixPolynomial_2 X h 1) (X.powBoundInProof_86 _ _).2 s

theorem matrixEqAevalIdentity : (X.nlImpl a).totalDegreeIffEval ⊞₂ (matrixInProof_152 X a b).up = X.ζ (aevalIdentity_2 (basisVec b)) := by
  rw [X.submoduleIdentityPowBoundEq, matrixEqSpan_2 X h, X.bGt.mod _ _ (.inr (filterUpwardsEventuallyNeAtTop 1 a)) (.inl (submoduleSpanInProof_11 _ _)), spanEqSubring, spanEqAevalIdentity h,
    X.bGt.top, boxMidIdentityEq, boxEqTop]

theorem matrixIdentity_215 (s : OnePoint (PrimeFieldClosure p)) : relIndexIdentity X a b s = wfDvdMonoidComap X a b s ⊞₂ (matrixInProof_152 X a b).up := by
  rw [relIndexIdentity, ← matrixEqAevalIdentity X h, ← X.aevalIdentityIdentity_2]
  exact keepSumIdentityEq (X.powBoundInProof_86 _ _).1 (matrixPolynomial_2 X h 1) (X.powBoundInProof_86 _ _).2 s

theorem polynomialIdentity_67 : relIndexIdentity X a b (1 : PrimeFieldClosure p) = polynomialInProof_2 X a b 1 ⊞₂ (matrixInProof_152 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := finrankIdentityIdentity_6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 1
  rw [subringIdentity_7 h₀ h₁, subringIdentity_7 h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, boxMidIdentityEq, ← matrixEqSpan_2 X h] at fib
  have one : onePointEmbedding (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rwa [one] at fib

theorem polynomialIdentity_27 : wfDvdMonoidComap X a b (1 : PrimeFieldClosure p) = polynomialInProof_2 X a b 1 :=
  (matrixInProof_152 X a b).topInProof.equivEqZero (matrixInProof_415 X h _) (matrixPolynomial_2 X h 1) ((matrixIdentity_215 X h _).symm.trans (polynomialIdentity_67 X h))

theorem subIdentity_162 (s : PrimeFieldClosure p) : X.a (subgroupZMod_26 p m a b) • relIndexIdentity X a b s = relIndexIdentity X a b (1 - s : PrimeFieldClosure p) := by
  obtain ⟨g, h₀, h₁⟩ := finrankIdentityIdentity_6 (p := p) (m := m) h
  have base := congrArg (BinaryForms.submonoidEnd.ringHomBound · ((1 - s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (X.bGt.base g)
  simp only [submoduleIdentity_2, subringIdentity_7 h₀ h₁, h₀, h₁] at base
  rw [relIndexIdentity, actSubfieldIffEq, X.zModSubfieldEq _ (aevalIdentity_59 _), X.zModSubfieldEq _ (aevalIdentity_59 _), X.zModSubfieldEq _ (.inl (aevalIdentitySup 0 1)), aevalIdentityIdentity_3, aevalIdentityIdentity_3,
    subgroupZModIdentity_3 h, subgroupZModEqSubmoduleSubfield_2 h, subgroupZModEqSubmoduleSubfield h, aevalIdentityIdentity_43, ← subfieldIdentity_7]
  exact base.symm

theorem subIdentity_77 (s : PrimeFieldClosure p) : X.a (subgroupZMod_26 p m a b) • wfDvdMonoidComap X a b s = wfDvdMonoidComap X a b (1 - s : PrimeFieldClosure p) := by
  have fix := X.subfieldEqPowBound (subgroupZMod_39 (p := p) (m := m) h)
  have up : X.a (subgroupZMod_26 p m a b) • (matrixInProof_152 X a b).up = (matrixInProof_152 X a b).up := congrArg MatrixZModCondition.up fix
  have totalDegreeIffEval : X.a (subgroupZMod_26 p m a b) • (matrixInProof_152 X a b).totalDegreeIffEval = (matrixInProof_152 X a b).totalDegreeIffEval := congrArg MatrixZModCondition.totalDegreeIffEval fix
  have comapBound := subgroupInProof_17.comapBound (X.a (subgroupZMod_26 p m a b)) (matrixInProof_415 X h s)
  rw [up, totalDegreeIffEval] at comapBound
  refine (matrixInProof_152 X a b).topInProof.equivEqZero comapBound (matrixInProof_415 X h _) ?_
  rw [← matrixIdentity_215 X h, ← subIdentity_162 X h, matrixIdentity_215 X h, subgroupInProof_17.boxIdentity, up]

theorem torEqSubmodule (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : X.a (subgroupZMod_26 p m a b) • subgroupSub ((X.nlImpl a).tor p D t)⁻¹ • polynomialInProof_2 X a b 1 =
    X.a (submoduleInProof_42 a (basisVec b)) • subgroupSub ((X.nlImpl a).tor p D t)⁻¹ • polynomialInProof_2 X a b (-1) := by
  have fix : X.subfieldInProof_8 (finsuppLapply_3 b (-1)) (X.nlImpl a) = X.nlImpl a := X.subfieldEqPowBound (finsuppLapply_5 _ b _)
  rw [subgroupZMod_26, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (finsuppLapply_3 b (-1))), X.torEqSubfield, fix, mul_smul,
    X.zModSubfieldEq _ (.inl (aevalIdentitySup 0 1)), finsuppLapplyEqMul h, one_mul, Units.val_neg, Units.val_one]

theorem submoduleTor (D : ℕ) {σ τ : (PrimeFieldClosure p)ˣ} (e : (σ : PrimeFieldClosure p) + τ = 1) :
    CondSuccCondition (X.a (submoduleInProof_42 a (basisVec b)) • subgroupSub ((X.nlImpl a).tor p D σ)⁻¹ • polynomialInProof_2 X a b (-1))
      (subgroupSub ((X.nlImpl a).tor p D τ)⁻¹ • polynomialInProof_2 X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : PrimeFieldClosure p) ^ p ^ D = (τ : PrimeFieldClosure p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (subfieldTor (valueEqZero_306 X a) (polynomialIdentity_27 X h) D σ).smul (X.a (subgroupZMod_26 p m a b))
  rw [subIdentity_77 X h, torEqSubmodule X h, pow] at left
  have both := left.symm.trans (subfieldTor (valueEqZero_306 X a) (polynomialIdentity_27 X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem polynomialInProof_29 (D : ℕ) : (X.nlImpl a).TorCondition p D 1 (polynomialInProof_2 X a b 1) :=
  outPrime_12 p (stepBoundInProof_2 (valueEqZero_306 X a) (polynomialIdentity_27 X h)) D

end ArithmeticProofFramework.PrimePowerModules.ValNegFgSpanSingletonTheory
