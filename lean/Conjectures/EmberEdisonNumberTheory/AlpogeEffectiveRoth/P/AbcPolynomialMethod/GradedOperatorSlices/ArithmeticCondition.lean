import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.Kernel

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure subringInProof existsCastSubmatrix SubalgebraEndIdemSupportIdentityData SubReadSurjReadData MatrixMvPolynomialMatrixZeroLocus IdealIndRenameBindData CardSubMembershipCondition SubalgebraEndPolyMeasurableSetCell fIff aevalEqZero_3 subalgebraMvPolynomial_2)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries submoduleDep_5 wittVector_2 finsuppWeight DepSurjSurjectiveDepData submoduleDep submoduleDep_6 submoduleDep_4 valuationLtOne_2 ev)

def PrimeNeZeroCondition_81 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ)
  (ζ : Ultralimits.BotStepLinesCases W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) (d : CardSubMembershipCondition ζ κ j E), ∃ X : SubComapBoundInfLeDepData p W.M j κ, X.toMatrixMvPolynomialMatrixZeroLocus = d.aMemIntermediateField
def PrimeCondition_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (w : SubReadSurjReadData M j c), Nonempty (LiftSubLiftInfDepData w s η)
def PrimeCellCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (κ : ℝ) (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (D : ℕ) (G : SubalgebraEndIdemSupportIdentityData (X.FlipCondition P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β})) →
  ∀ S, X.C.MeasurableSetCellCondition S → G.IsLocalRingIdealCondition (X.algebraicIndependentEqZero P S)
def PrimeAtTopCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (κ : ℝ) (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, SubalgebraEndPolyMeasurableSetCell X D c → Nonempty (ComapMoveIdealSpanDepData X P D η)
def PrimeDepCondition_33 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π e ∧ ∀ (Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (κ : ℝ) (X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ) (P : IdealIndRenameBindData) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (elimInr dep) * (P.R + P.Δ + 2) < p → ComapMoveIdealSpanDepData X P D η → Nonempty (FIffDepPointDepData X P η e)
def AddSubmonoidPderivCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : PrimeDepElimInrDepData p dep), (∀ (a : ProjectiveVarietiesCondition dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, depInProof_31 p ω u = depInProof_31 p ω t + finsuppWeight p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def PrimeDepCondition_32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : PrimeDepElimInrDepData p dep) (h : ℕ), Nonempty (Z.DepSubalgebraEndDegreeDepData h)
def PrimeSubCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (κ η r : ℝ) (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : LiftSubMonoDepData X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.submoduleMatrix_5 P ≤ S → X.submoduleMatrix_5 P ≤ S' → S' ≤ X.M P → |RealValuedLattice.rel S S' - RealValuedLattice.rel (L.lift S) (L.lift S')| ≤ η ∧
    RealValuedLattice.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → rank (L.lift S) - rank (L.lift S') ≤ rank S - rank S' + η)
def DistBoundCondition : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : IdealIndRenameBindData), PairFilterLogUpdateCommData b n a e σ → P = distBound_6 b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def RealDepCondition : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (existsCastSubmatrix j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def DepCardCondition_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : IdealIndRenameBindData),
  (∀ l, dep l ≤ n) → PairFilterLogUpdateCommData (Fintype.card (elimInr dep)) n a e σ → P = distBound_6 (Fintype.card (elimInr dep)) n a e σ →
  ∃ v : ℝ, 2 * elimInrDep_9 dep n a e ≤ v ∧
    v ≤ (existsCastSubmatrix (fIff dep) (σ ^ 2)).real (P.subringPadicAlgCl ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (elimInr dep), (existsCastSubmatrix (fIff dep) (σ ^ 2)).real (P.subringPadicAlgCl ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (existsCastSubmatrix (fIff dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def SubmoduleMatrixLiftCondition : Prop := PrimeDepCondition_24 fun p _ ι _ _ _ _ _ e _ S _ P => S.X.submoduleMatrix_5 P ≤ S.X.idealMvPowerSeries P ∧ S.X.idealMvPowerSeries P ≤ S.X.M P ∧
  S.Z.G.intermediateFieldGt {t | (1 + e) * P.N ≤ depInProof_31 p 1 t} ≤ S.Z.L.lift (S.X.idealMvPowerSeries P) ∧
  S.Z.L.lift (S.X.idealMvPowerSeries P) ≤ S.Z.G.intermediateFieldGt {t | (1 - e) * P.N ≤ depInProof_31 p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.c ω γ)) ≤
    S.Z.G.intermediateFieldGt {t | (γ - e) * P.N ≤ depInProof_31 p (fun l => ω l) t ∨ (1 - e) * P.N ≤ depInProof_31 p 1 t}
def CardIdentityLiftCondition : Prop := PrimeDepCondition_24 fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.cardIdentity (.t z T θ) ≤ S.Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T θ)) ∧
    RealValuedLattice.rel (S.Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T θ))) (S.Z.cardIdentity (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def SubmoduleForAllDataCondition_3 : Prop := PrimeDepCondition_24 fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : submoduleInProof_6 (IhCases ι (ι → ℤ)), K.ForAllDataInProof NatAbsMinCondition →
  (S.X.idealMvPowerSeries P ≤ K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P) ∧ K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P) ≤ S.X.M P) ∧
  K.eval S.Z.cardIdentity ≤ S.Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) ∧
    RealValuedLattice.rel (S.Z.L.lift (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) (K.eval S.Z.cardIdentity) ≤ subalgebraMvPolynomial_2 K * (5 * b / σ)
def DepElimInrCondition_2 : Prop := PrimeDepCondition_24 fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (elimInr dep)), ∀ β ∉ I,
  rank (S.Z.G.intermediateFieldGt {t | ∀ β', elimInrDep_5 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.subInProof_18 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (existsCastSubmatrix (fIff dep) (σ ^ 2)).real (P.subringPadicAlgCl ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (existsCastSubmatrix (fIff dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def DepBoxCondition : Prop := PrimeDepCondition_24 fun _ _ _ _ _ dep n a e σ S b P => elimInrDep_9 dep n a e - 3 / 2 * b / σ ≤
  rank (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - rank (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def DepSubmoduleCondition_3 : Prop := PrimeDepCondition_24 fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.DepSubalgebraEndDegreeDepData ⌈P.N⌉₊) z
  (K : submoduleInProof_6 (IhCases ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.ForAllDataInProof NatAbsMinCondition → submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 - e) * P.N) ≤
    submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (K.map (negLeNegTransLt e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.intermediateFieldGt {t | depInProof_31 p 1 t ≤ 2 * e * P.N} → U.subInProof_3 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.cardIdentity →
  ∀ a : ProjectiveVarietiesCondition dep, finsuppWeight p 1 a < (1 - e) * P.N → U.subInProof_3 (ρ.π a) = ⊥
def PrimeDepCondition_34 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 N, (∀ w ∈ ws, F ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) w) (valuationLtOne_2 T) x) →
    ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (PrimePowerModules.WittCoordinatePolynomials.submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 T) x).map (LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) (E w))) ⊔
    PrimePowerModules.WittCoordinatePolynomials.submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 N
def PrimesSubCondition_2 : Prop := PrimeDepCondition_24 fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) v) (valuationLtOne_2 T) (x * P.N)) →
    ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) F = 0) →
  RealValuedLattice.rel (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T' x')) ((zMod_41 w ws T (x + x' + e)).eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) ≤ 5 * b / σ
def SpaceAnalyticOnNhdCondition : Prop := PrimeDepCondition_24 fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : submoduleInProof_6 (IhCases ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.ForAllDataInProof NatAbsMinCondition → submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 - e) * P.N) ≤
    submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (K.map (negLeNegTransLt e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  elimInrDep_9 dep n a e - (subalgebraMvPolynomial_2 K + 1) * (5 * b / σ) ≤
    RealValuedLattice.rel (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.t z T x)) (K.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))
def PrimeDepCondition_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep) (x : ℝ), ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) F ≠ 0 →
  ∃ H ∈ submoduleDep p dep (intermediateFieldAlgebraicClosure p) 1 x, G - F * H ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 Finset.univ) x
def PrimeDepCondition_23 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : submoduleInProof_6 (IhCases ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ ConstantTuple.submoduleSubmodule_3 p dep ((1 - e) * N) y K,
    F.1 ∈ submoduleSubmodule_4 p dep N ((1 - e) * N) (((K.map (maxIdentitySubmodule e)).map (G.pointInProof y')).map (negLeNegTransLt e))
def DepCardCondition_4 : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = sqrtLog (c * n) → b = Fintype.card (elimInr dep) →
  F = logSqrtLog c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * elimInrDep_9 dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def PrimeConditionLiftConditionCondition : Prop := PrimeCondition_35 → PrimeCellCondition → PrimeAtTopCondition
def LiftConditionCondition_28 : Prop := DistBoundCondition → DepCardCondition_5
def LiftConditionCondition_27 : Prop := DistBoundCondition → SubmoduleMatrixLiftCondition
def LiftConditionCondition_23 : Prop := DistBoundCondition → AddSubmonoidPderivCondition → PrimeSubCondition → RealDepCondition → SubmoduleMatrixLiftCondition → CardIdentityLiftCondition
def LiftConditionCondition_29 : Prop := DistBoundCondition → PrimeSubCondition → SubmoduleMatrixLiftCondition → CardIdentityLiftCondition → SubmoduleForAllDataCondition_3
def LiftConditionCondition_6 : Prop := DistBoundCondition → PrimeSubCondition → DepElimInrCondition_2
def LiftCondition_5 : Prop := DistBoundCondition → DepCardCondition_5 → DepElimInrCondition_2 → DepBoxCondition
def ArithmeticCondition_420 : Prop := DistBoundCondition → SubmoduleMatrixLiftCondition → DepSubmoduleCondition_3
def DepConditionHeightTransferCondition : Prop :=
  DistBoundCondition → AddSubmonoidPderivCondition → PrimeSubCondition → SubmoduleMatrixLiftCondition → CardIdentityLiftCondition → SubmoduleForAllDataCondition_3 → PrimeDepCondition_34 → PrimesSubCondition_2
def ArithmeticCondition_35 : Prop := DistBoundCondition → AddSubmonoidPderivCondition → PrimeSubCondition → SubmoduleMatrixLiftCondition → PrimeDepCondition_32 → CardIdentityLiftCondition → SubmoduleForAllDataCondition_3 →
  DepBoxCondition → DepSubmoduleCondition_3 → SpaceAnalyticOnNhdCondition
def ArithmeticCondition_53 : Prop := DistBoundCondition → PrimeNeZeroCondition_81 → PrimeAtTopCondition → PrimeDepCondition_33 → PrimesSubCondition_2 →
  SpaceAnalyticOnNhdCondition → PrimeDepCondition_35 → PrimeDepCondition_23 → DepCardCondition_4 → DepCardCondition logSqrtLog

theorem signIdentityScale (aMemIntermediateField : PrimeNeZeroCondition_81) (subInProof : PrimeCondition_35) (trace : PrimeCellCondition) (submoduleIdentity : PrimeConditionLiftConditionCondition)
    (cells : PrimeDepCondition_33) (shift : AddSubmonoidPderivCondition) (res : PrimeDepCondition_32) (len : PrimeSubCondition) (scale : DistBoundCondition)
    (cardBound_2 : RealDepCondition) (box : LiftConditionCondition_28) (signIdentity : LiftConditionCondition_27) (isOpenMemTarget : LiftConditionCondition_23) (word : LiftConditionCondition_29)
    (block : LiftConditionCondition_6) (kernel : LiftCondition_5) (hValueEqZero_4 : ArithmeticCondition_420) (point : PrimeDepCondition_34)
    (upper : DepConditionHeightTransferCondition) (lower : ArithmeticCondition_35) (unit : PrimeDepCondition_35) (maxIdentitySubmodule : PrimeDepCondition_23) (bound : DepCardCondition_4)
    (glue : ArithmeticCondition_53) : DepCardCondition logSqrtLog :=
  have hf := signIdentity scale
  have hn := isOpenMemTarget scale shift len cardBound_2 hf
  have hw := word scale len hf hn
  glue scale aMemIntermediateField (submoduleIdentity subInProof trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (hValueEqZero_4 scale hf)) unit maxIdentitySubmodule bound

end Arithmetic.AbcPolynomialMethod
