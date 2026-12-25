import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt

namespace Arithmetic.AbcPolynomialMethod
def sqrtLog (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def logSqrtLog (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2) *
  (128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def constantFamilyComparisonConstant_2 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * logSqrtLog c n E ^ 2)
def arithmeticInProof_27 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def towerConstantsSize_3 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (arithmeticInProof_27 s k) (RationalAbc.towerConstantsSize_2 a s n k) + 1) * RationalAbc.towerConstantsSize_2 a s n k
def towerConstantsSize (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := RationalAbc.arithmeticInProof_16 (towerConstantsSize_3 (constantFamilyComparisonConstant_2 L))
end Arithmetic.AbcPolynomialMethod

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (idealMvPowerSeries submoduleDep_5 submoduleDep_6 submoduleDep_4 valuationLtOne_2 wittVector_2 ev)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section CMFieldPropertiesImpl
variable {ι V : Type}
def zMod_41 (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : submoduleInProof_6 (IhCases ι V) :=
  .submoduleInProof_45 (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def maxIdentitySubmodule (e : ℝ) : IhCases ι V → IhCases ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def maxIdentitySubmodule_2 (x : ℝ) : IhCases ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def srcStrictBound (maxIdentity : V → ℝ) (r : SubmoduleAtomRulesData ι V) : submoduleInProof_6 (IhCases ι V) := .atom (.t r.z r.T (maxIdentity r.z))

structure PrimesSubNormFinrankData [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : submoduleInProof_6 (IhCases ι V) → submoduleInProof_6 (IhCases ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ submoduleDep_6 p dep (PrimeFieldClosure p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ submoduleDep_4 dep (PrimeFieldClosure p) (wittVector_2 p (PrimeFieldClosure p) (y v)) (valuationLtOne_2 T) ((c - a - 2 * e) * N)) →
      ev (PrimeFieldClosure p) dep (wittVector_2 p (PrimeFieldClosure p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (zMod_41 w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : submoduleInProof_6 (IhCases ι V)) (F : idealMvPowerSeries (PrimeFieldClosure p) dep), T.Nonempty → 3 * e ≤ a →
    K.ForAllDataInProof (IhCases.SubringLamCondition k) → subalgebraMvPolynomial_2 K ≤ k → ev (PrimeFieldClosure p) dep (wittVector_2 p (PrimeFieldClosure p) (y z)) F ≠ 0 →
    (∀ G ∈ submoduleDep_6 p dep (PrimeFieldClosure p) 1 (3 * e * N), ∃ h : F * G ∈ submoduleDep_5 p dep (PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : submoduleDep_5 p dep (PrimeFieldClosure p) N) ∈ ConstantTuple.submoduleSubmodule_3 p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end CMFieldPropertiesImpl

def DepCardCondition (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : UltrafilterTendstoAtTopRepData, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (σ : ℝ)
      (X : G.matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) → ResidueGeometry.IsUniformLocal (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      PrimesSubNormFinrankData p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        RealValuedLattice.rel (G.subInProof_4 s ζ X σ y (x.map (maxIdentitySubmodule (1 / E)))) (G.subInProof_4 s ζ X σ y (x'.map (maxIdentitySubmodule (1 / E))))

section IntermediateFieldCharZeroFgTopIff
variable (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ)
def RulesSumCondition_3 (len : submoduleInProof_6 (IhCases T.ι T.V) → submoduleInProof_6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (srcStrictBound maxIdentity r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (srcStrictBound maxIdentity r) f.P + len (srcStrictBound maxIdentity r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def PrimeNeZeroCondition_39 (s : UltrafilterTendstoAtTopRepData) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → intLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallRulesData T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W T.n)
      (σ : ℝ) (X : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) ∧
      ResidueGeometry.IsUniformLocal (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        RulesSumCondition_3 T maxIdentity (fun x x' => RealValuedLattice.rel (G.subInProof_4 s ζ X σ y' x) (G.subInProof_4 s ζ X σ y' x'))
          (fun v l => intLogHeight (y v l) / J) 0 (1 / m)
def PrimeZMODConditionCondition_2 (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → intLogHeight M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, AdmLogSmallRulesData T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, ZMODCondition q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        PrimesSubNormFinrankData p T.dep N e T.k y' len ∧ RulesSumCondition_3 T maxIdentity len (fun v l => intLogHeight (y v l) / J) (2 * e) (1 / T.k)
def RulesMaxIdentityCondition (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).ForAllDataInProof (maxIdentitySubmodule_2 (2 * e))
end IntermediateFieldCharZeroFgTopIff

def MaxIdentityOrderReductionCondition (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (J : ℝ),
  AtomRulesTheory.OrderReductionHypotheses T s m → (∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) → L T.n m ≤ J → PrimeNeZeroCondition_39 T maxIdentity s m (L T.n m) J
def CardCondition_10 (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ) (c E : ℕ), T.ArithmeticBoundConditionCondition →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → RulesMaxIdentityCondition T maxIdentity (1 / E) →
  PrimeZMODConditionCondition_2 T maxIdentity (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def AbcStatementRelativeInequalityAt_3 : Prop := DepCardCondition logSqrtLog → ∀ L, MaxIdentityOrderReductionCondition L → CardCondition_10 (constantFamilyComparisonConstant_2 L)
def AbcStatementRelativeInequalityAt : Prop :=
  WittCoordinateVanishing.PrimeIsAlgClosedCondition WittCoordinateVanishing.arithmeticExplicitInequalities → ∀ F, CardCondition_10 F → RationalAbc.UniformCriterionBudget PairwiseIsCoprimeCondition (towerConstantsSize_3 F)
def DepthCondition_2 : Prop := RationalAbc.SizeDepthCondition → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (RationalAbc.depth j + 1) ^ 2 ≤ m → L (RationalAbc.depth j + 1) m ≤ m ^ K) →
  RationalAbc.logRadicalCutoff (towerConstantsSize L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (RationalAbc.depth j + 1) ^ 2 * K)

end Arithmetic.AbcPolynomialMethod
