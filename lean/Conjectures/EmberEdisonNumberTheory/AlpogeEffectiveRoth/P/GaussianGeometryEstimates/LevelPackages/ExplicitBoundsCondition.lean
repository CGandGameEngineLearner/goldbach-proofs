import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable (T : Arithmetic.FinDecDepRulesData)

def ExplicitBoundsCarrier_8 : Type := T.V × Bool

instance : Zero (ExplicitBoundsCarrier_8 T) := ⟨(T.o, false)⟩

abbrev DepCarrier : Type := G.DepTightData T.dep (ExplicitBoundsCarrier_8 T)

def DepCarrier.NatAbsMinCondition (m : ℕ) (a : DepCarrier T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def DepCarrier.DistCondition (a : DepCarrier T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def DepCarrier.depCarrier : Option T.V → DepCarrier T → Prop
  | some z, a => a.y = (z, true) ∨ DepCarrier.DistCondition T a
  | none, a => a.y.2 = false

def submoduleDepCarrier (s : UltrafilterTendstoAtTopRepData) (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) : submoduleInProof_6 (DepCarrier T) :=
  x.accCard fun a => G.UltrafilterTendstoAtTopRepData.S T.dep s (G.pointInProof (fun v => ((v, b) : ExplicitBoundsCarrier_8 T)) a)

structure NumberFieldOrderReductionCondition (s : UltrafilterTendstoAtTopRepData) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [liouvilleInProof_86 : CompleteRankLattice carrier]
  value : DepCarrier T → carrier
  slope : Option T.V → carrier → ℝ
  carrierInProof_8 : carrier → carrier → ℝ
  arithmeticCarrier : Arithmetic.SubmoduleAtomRulesData T.ι T.V → Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V → carrier → carrier → ℝ
  hCarrierNonneg : ∀ x x' : submoduleInProof_6 (DepCarrier T), 0 ≤ carrierInProof_8 (x.eval value) (x'.eval value)
  rulesInProof_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    arithmeticCarrier r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * RealValuedLattice.rel S S'
  hSMembership : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    arithmeticCarrier r f S S'' ≤ arithmeticCarrier r f S S' + arithmeticCarrier r f S' S''
  hSubmoduleMembership_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : submoduleInProof_6 (DepCarrier T)) S,
    arithmeticCarrier r f (x.eval value ⊔ x'.eval value) S ≤
      arithmeticCarrier r f (x.eval value) S + arithmeticCarrier r f (x'.eval value) S +
        carrierInProof_8 (x.eval value) (x'.eval value)
  hSubmoduleMembership : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : submoduleInProof_6 (DepCarrier T)) S,
    arithmeticCarrier r f S (x.eval value ⊓ x'.eval value) ≤
      arithmeticCarrier r f S (x.eval value) + arithmeticCarrier r f S (x'.eval value) +
        carrierInProof_8 (x.eval value) (x'.eval value)
  maxLeAdd : ∀ v (x : submoduleInProof_6 (DepCarrier T)), x.ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) → subalgebraMvPolynomial_2 x ≤ w →
    slope v (x.eval value) ≤ ε
  submoduleDepCarrier_2 : ∀ v (x x' : submoduleInProof_6 (DepCarrier T)),
    slope v (x.eval value) + slope v (x'.eval value) + carrierInProof_8 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  hSlopeBound : ∀ v a, DepCarrier.NatAbsMinCondition T m a → DepCarrier.depCarrier T v a → -ε ≤ slope v (value a)
  rulesInProof : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    arithmeticCarrier r f (value (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s ((r.z, true) : ExplicitBoundsCarrier_8 T) {f.ϖ}
        r.θ))
      (value (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : ExplicitBoundsCarrier_8 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : submoduleInProof_6 (DepCarrier T), x.ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) →
    x'.ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) → x.ForAllDataInProof (DepCarrier.depCarrier T (some r.z)) →
    x'.ForAllDataInProof (DepCarrier.depCarrier T none) → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        RealValuedLattice.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => arithmeticCarrier r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] NumberFieldOrderReductionCondition.liouvilleInProof_86

def NumberFieldOrderReductionCondition.ToLexCondition_3 {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : NumberFieldOrderReductionCondition T s m dp w ε) (𝒲 : List (submoduleInProof_6 (DepCarrier T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : ResidueGeometry.ResidueGaussianGeometry p} (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ)
    (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)) (submoduleZMod_12 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |RealValuedLattice.val (x.eval L.value) -
    RealValuedLattice.val ((x.map (G.DepTightData.map fun v : ExplicitBoundsCarrier_8 T => submoduleZMod_12 v.1)).eval (G.prodGt_2 ζ E σ))| ≤ subalgebraMvPolynomial_2 x * ε

def submoduleDepCarrier_3 (s : UltrafilterTendstoAtTopRepData) : List (submoduleInProof_6 (DepCarrier T)) := T.rules.flatMap fun r =>
  submoduleDepCarrier T s true r.S :: (submoduleDepCarrier T s true r.S ⊓ submoduleDepCarrier T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [submoduleDepCarrier T s true r.S ⊓ submoduleDepCarrier T s false f.P,
        submoduleDepCarrier T s true r.S ⊓ submoduleDepCarrier T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def NormFinrankPrimeCondition (s : UltrafilterTendstoAtTopRepData) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → intLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic.E.AdmLogSmallRulesData T Q J q y e →
    ∃ L : NumberFieldOrderReductionCondition T s m (fun v l => intLogHeight (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResidueGeometry.ResidueGaussianGeometry p)
        (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ) (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) ∧ ResidueGeometry.IsUniformLocal (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.ToLexCondition_3 T (submoduleDepCarrier_3 T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure ArithmeticPowBoundExpBoundValueData (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ) : Prop where
  valueInProof_2 : T.ArithmeticBoundConditionCondition
  oneBound_60 : ∀ l, T.τ l ≤ 1
  submoduleMatrixBound : T.k ≤ m
  powBoundInProof_5 : s.A ≤ m
  cardDepLe : s.ε ≤ 1
  expBound_3 : s.N ≤ 1
  hOneLeMul : 1 ≤ m * s.N

def NumberFieldOrderReductionCondition.subInProof_57 {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : NumberFieldOrderReductionCondition T s m dp w ε) (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) : L.carrier :=
  (submoduleDepCarrier T s b x).eval L.value

def NumberFieldOrderReductionCondition_8 (F : ℕ → ℕ) : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), T.ArithmeticBoundConditionCondition →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → NormFinrankPrimeCondition T s m (F m) J

def ArithmeticRulesCondition_5 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData), T.ArithmeticBoundConditionCondition → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.ForAllDataInProof (IhCases.SubringLamCondition k') ∧ (r.K T.o).ForAllDataInProof (IhCases.SubringLamCondition k') ∧ subalgebraMvPolynomial_2 (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllDataInProof (IhCases.SubringLamCondition k') ∧ subalgebraMvPolynomial_2 f.P ≤
      T.k ∧
    (submoduleInProof_6.atom (IhCases.t r.z {f.ϖ} r.θ) : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)).ForAllDataInProof
        (IhCases.SubringLamCondition k')

def ArithmeticSubmoduleCondition_3 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), ArithmeticPowBoundExpBoundValueData T s m →
  ∀ (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)), subalgebraMvPolynomial_2 (submoduleDepCarrier T s b x) ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 x

def ArithmeticRulesCondition_4 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData), T.ArithmeticBoundConditionCondition → ∀ r ∈ T.rules,
  subalgebraMvPolynomial_2 (r.K T.o) = 1 + (r.pl.map fun f => subalgebraMvPolynomial_2 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllDataInProof (fun a => a.SubringLamCondition T.k ∧ a.subalgebraInProof T.small) ∧
    (IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι
        T.V).SubringLamCondition T.k

def ArithmeticSubmoduleCondition_2 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), ArithmeticPowBoundExpBoundValueData T s m →
  ∀ x : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V), x.ForAllDataInProof
      (fun a => a.SubringLamCondition T.k ∧ a.subalgebraInProof T.small) →
    (submoduleDepCarrier T s false x).ForAllDataInProof (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T none a)

def ArithmeticAtomCondition : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), ArithmeticPowBoundExpBoundValueData T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (IhCases.t z U θ : Arithmetic.IhCases T.ι
      T.V).SubringLamCondition T.k →
    (submoduleDepCarrier T s true (.atom (.t z U θ))).ForAllDataInProof
      (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T (some z) a)

def ArithmeticForAllDataCondition : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (m : ℕ), ArithmeticPowBoundExpBoundValueData T s m →
  (∀ x ∈ submoduleDepCarrier_3 T s, x.ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) ∧ subalgebraMvPolynomial_2 x ≤ 35 * m ^ 3) ∧
  ((submoduleDepCarrier_3 T s).map subalgebraMvPolynomial_2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, submoduleDepCarrier T s true r.S ∈ submoduleDepCarrier_3 T s ∧
    (submoduleDepCarrier T s true r.S ⊓ submoduleDepCarrier T s false (r.K T.o)) ∈ submoduleDepCarrier_3 T s ∧
    ∀ f ∈ r.pl, (submoduleDepCarrier T s true r.S ⊓ submoduleDepCarrier T s false f.P) ∈ submoduleDepCarrier_3 T s ∧
      (submoduleDepCarrier T s true r.S ⊓ submoduleDepCarrier T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ submoduleDepCarrier_3 T s

def ExplicitBoundsCondition_20 : Prop := ArithmeticSubmoduleCondition_3 → ArithmeticSubmoduleCondition_2 → ArithmeticAtomCondition →
  ArithmeticRulesCondition_4 → ArithmeticRulesCondition_5 → ArithmeticForAllDataCondition

end ExplicitBounds.DepSmallCondition
