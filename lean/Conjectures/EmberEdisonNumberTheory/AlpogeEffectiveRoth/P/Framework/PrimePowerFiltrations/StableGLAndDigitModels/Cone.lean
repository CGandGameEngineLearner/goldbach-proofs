module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction IsCompleteCAT0 ResidueGeometry

section Modules
variable {p m : ℕ}

abbrev subringInProof_5 (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (VectorModPow p m)

def AtTopCondition_4 (N : subringInProof_5 p m) : Prop := ∀ᶠ l in atTop, basisVec l ∈ N

def ModulesCondition (N : subringInProof_5 p m) : Prop := N.FG ∨ AtTopCondition_4 N

def logbToAddSubgroup (A B : subringInProof_5 p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def valuationStrictBound (g : stableGLModPow p m) (N : subringInProof_5 p m) : subringInProof_5 p m := N.map g.1.toLinearMap

def isHomogeneousMemAlgebraMap (a : VectorModPow p m) (j : ℕ) : subringInProof_5 p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def wittVector_3 (g : stableGLModPow p m) {d : ℕ} (j : Fin d → ℕ) : subringInProof_5 p m := ⨆ l : Fin d, isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) (j l)

def signIdentity (g : stableGLModPow p m) (d : ℕ) : subringInProof_5 p m := Submodule.span _ (ResidueGeometry.column g '' Set.Ici d)

def hyp (g : stableGLModPow p m) (l : ℕ) : subringInProof_5 p m := Submodule.span _ (ResidueGeometry.column g '' {l}ᶜ)

def ArithmeticCondition (g : stableGLModPow p m) (N : subringInProof_5 p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = wittVector_3 g j ∨ N = wittVector_3 g j ⊔ signIdentity g d)

def FinrankIdentityCondition (g : stableGLModPow p m) (l : ℕ) (N : subringInProof_5 p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (AtTopCondition_4 N ∧ ResidueGeometry.column g l ∈ N)

def subringInProof_63 (g : stableGLModPow p m) (s : ZMod (p ^ (m + 1))) : subringInProof_5 p m :=
  Submodule.span _ {ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1, (p : ZMod (p ^ (m + 1))) • ResidueGeometry.column g 1}

end Modules

inductive Cone {L : Type} [CompleteRankLattice L] (gen : Set (L2Filtration L)) : L2Filtration L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def SubMatrixLowRelEqCases {L : Type} [CompleteRankLattice L] (y : L2Filtration L) : Prop := y.rankMeasure = gaussianReal 0 (radius y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def onePointZMod_8 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (a b c : M.F) (v : OnePoint (PrimeFieldClosure p)) : M.F :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

open Classical in
def onePointZMod_3 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (PrimeFieldClosure p)) :=
  {((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty}

structure SubfieldSubringMassModulesData (m : ℕ) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : subringInProof_5 p m → M.F) : Prop where
  mass : M.mass = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', ModulesCondition N → ModulesCondition N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  hMatrixEqBot : ∀ N N' : subringInProof_5 p m, N.FG → N'.FG → conePairing (ζ N) (ζ N') = κ * logbToAddSubgroup (N ⊓ N') ⊥
  matrixEqMul_10 : ∀ N C : subringInProof_5 p m, N.FG → AtTopCondition_4 C → conePairing (ζ N) (ζ C) = -(κ * logbToAddSubgroup N C)
  matrixEqTop : ∀ C C' : subringInProof_5 p m, AtTopCondition_4 C → AtTopCondition_4 C' → conePairing (ζ C) (ζ C') = κ * logbToAddSubgroup ⊤ (C ⊔ C')

structure SubfieldSubringFlatModulesData (m : ℕ) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (κ : ℝ) (ζ : subringInProof_5 p m → M.F) : Prop extends SubfieldSubringMassModulesData m κ ζ where
  flat : ∀ g, SmulBoxMatrixInfixlData {y | Cone (ζ '' {N | ArithmeticCondition g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | ArithmeticCondition g N}) y → SubMatrixLowRelEqCases y
  base : ∀ g, submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1}))) =
    submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1})) (ζ (.span _ {ResidueGeometry.column g 1})))
  zMod_43 : ∀ g (s : ZMod p),
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1}))) (onePointEmbedding p s) =
      ζ (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}) ⊞₂ ζ (subringInProof_63 g s.val)

structure SubfieldActSubgroupZModModulesData (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) where
  act : FiniteMassSubmoduleSystem.ClosedAppSubAppData (stableGLModPow p m) Ω
  ζ : subringInProof_5 p m → Ω.F
  bGt : SubfieldSubringFlatModulesData m κ ζ
  zMod_5 : ∀ g N, ModulesCondition N → act.linearMapIff g (ζ N) = ζ (valuationStrictBound g N)
  zMod_10 : ∀ g l j, j ≤ m + 1 → ∃ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : FiniteMassSubmoduleSystem.SubAppCondition φ) (o : M.F),
    L2Filtration.IsOpposite (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) (ζ (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j') ∨ FinrankIdentityCondition g l N →
      L2Filtration.PairingsCancelOnSteps (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) (ζ (isHomogeneousMemAlgebraMap (ResidueGeometry.column g l) j))) o (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) (ζ N))

variable [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

structure SubmoduleZModSubfieldModulesData (ζ : Ultralimits.BotStepLinesCases W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) where
  Ω : σ → FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  X : ∀ β, SubfieldActSubgroupZModModulesData (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toSubmoduleSystem.Hom W.M.toSubmoduleSystem
  logLeNatAbs : ∀ β, FiniteMassSubmoduleSystem.SubAppCondition (φ β)
  supportIdentity : ∀ β β' N N', β ≠ β' → ModulesCondition N → ModulesCondition N' →
    conePairing (FiniteMassSubmoduleSystem.mapFiltration (φ β) (logLeNatAbs β Unit) ((X β).ζ N)) (FiniteMassSubmoduleSystem.mapFiltration (φ β') (logLeNatAbs β' Unit) ((X β').ζ N')) = 0
  zMod_27 : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    FiniteMassSubmoduleSystem.mapFiltration (φ β) (logLeNatAbs β Unit) ((X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0 + lowDigits p (j β + 1) y • basisVec 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  pairInProof : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    FiniteMassSubmoduleSystem.mapFiltration (φ β) (logLeNatAbs β Unit) ((X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure ValuationSubringMvPolynomial (ζ : Ultralimits.BotStepLinesCases W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, Ultralimits.SubmoduleZModSmulOnePointData ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
    IsUniformLocal (fun ω α => E α ω) → SubMatrixLowRelEqCases (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)),
    (∀ β, j β < n) → IsUniformLocal (fun ω α => E α ω) → Nonempty (SubmoduleZModSubfieldModulesData ζ κ j E)

end ArithmeticProofFramework.PrimePowerModules
