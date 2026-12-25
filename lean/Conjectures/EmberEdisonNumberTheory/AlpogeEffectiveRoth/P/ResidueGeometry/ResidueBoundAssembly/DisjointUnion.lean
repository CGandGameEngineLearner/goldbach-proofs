import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.CoeffConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ETHl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CastOfNatExpLog

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial lab)
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)
open Arithmetic.E.DenseGeometryEstimates (CoeffConditionCondition_2)

def maxInProof_5 (n : ℕ) : ℕ := 84 * n + 94 + ExplicitBounds.maxInProof_18 2000 n

def MaxLogCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (maxInProof_5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  ScaleRegime.resLog d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n 10 2 (maxInProof_5 n) (maxInProof_5 n * 530) J t

def sumIdentity_11 (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def ncardCard {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def disjointUnionImpl (t : ℝ) : ℝ≥0 := 2 + sumIdentity_11 t / 2
def sumIdentity_22 (η l : ℝ) : ℝ := lo η l * (hiEnd η l - lo η l)
def sumIdentity_16 (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * windowMass η)
def sumIdentity_36 (t η l ν e r : ℝ) : ℝ := sumIdentity_22 η l / (ν - 1) + 4 * e + sumIdentity_11 t * e ^ 2 / ν + r * (sumIdentity_11 t + 2)
def arithmeticInProof_22 (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure ParWidthFactorialBoundTestData (p n : ℕ) (t η l : ℝ) : Prop where
  par : ResidueGeometry.IsAdmissibleWindow p η l
  width : η = t⁻¹ ^ 2
  factorialBound : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def SumIdentityDistCondition (V : ResidueGaussianGeometry p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop := ∀ σ, radius (q σ) = ν ∧ (q σ).firstMoment = 0 ∧
  ∀ g, g = hZImpl p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * sumIdentity_22 η l ≤ radius g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def aevalNeIdeal {W : ResidueGaussianGeometry p} {n : ℕ} {l η : ℝ} (T : TowerConstantsImpl W n l η) (j : ℕ) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (σ : ℤ) : W.M.F :=
  lab T j 1 (isHomogeneousMemAlgebraMap E₁ E₂ σ) E₂
end Prime

def PrimeNeZeroCondition_55 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueGaussianGeometry p} (x y : V.M.F) (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ radius x → radius y / 2 - e ^ 2 / c ≤ radius x - dist ((1 / 2 : ℝ≥0) • y) x

def PrimeNeZeroCondition_14 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueGaussianGeometry p} {n : ℕ} {t η l ν : ℝ} {q : ℤ → V.M.F},
  ParWidthFactorialBoundTestData p n t η l → 2 ≤ ν → SumIdentityDistCondition V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, radius (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (sumIdentity_11 t + 2) → V.M.F, (∀ v, (a v).firstMoment = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (existsIdealMvPolynomial _ v))) - sumIdentity_22 η l / (ν - 1)) ≤ conePairing (hZImpl p (existsIdealMvPolynomial _) a σ) (γ σ)

def PrimeNeZeroCondition_71 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueGaussianGeometry p} {n : ℕ} {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (sumIdentity_11 t + 2) → V.M.F) (σ : ℤ), ParWidthFactorialBoundTestData p n t η l → 10 ≤ ν → SumIdentityDistCondition V t η l ν q → e ≤ ν / 5 →
  (∀ v, radius (y v) = r ∧ dist (y v) (q (existsIdealMvPolynomial _ v)) ≤ e - 1 ∧ (a v).firstMoment = 0 ∧ dist (a v) (ncardCard v • y v) ≤ r₀) →
  ∑ v, radius (a v) - radius (hZImpl p (existsIdealMvPolynomial _) a σ) ≤ sumIdentity_36 t η l ν e (2 * r₀)

def PrimeNeZeroCondition_56 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResidueGaussianGeometry p} {k : ℕ} (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → radius (z v) ≤ r) → dist (hZImpl p (existsIdealMvPolynomial _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def PrimeNeZeroCondition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n j : ℕ} {t η l : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n l η)
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}, ParWidthFactorialBoundTestData p n t η l → j < n → IsUniformLocal (pairVariables E₁ E₂) →
  SumIdentityDistCondition S.W t η l (sumIdentity_16 η l j) (aevalNeIdeal S.T j E₁ E₂) ∧
    SumIdentityDistCondition submoduleInProof_29 t η l (sumIdentity_16 η l j) fun σ => S.evalEqZero_2 (aevalNeIdeal S.T j E₁ E₂ σ)

def PrimeNeZeroCondition_48 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n j : ℕ} {η l : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n l η),
  ResidueGeometry.IsAdmissibleWindow p η l → CoeffConditionCondition_2 S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (IsCenteredEquivariant fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def PrimeNeZeroCondition_38 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n j : ℕ} {η l : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n l η)
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (σ : ℤ), ResidueGeometry.IsAdmissibleWindow p η l → CoeffConditionCondition_2 S → j < n → IsUniformLocal (pairVariables E₁ E₂) →
  conePairing (aevalNeIdeal S.T j E₁ E₂ σ) (aevalNeIdeal S.T j E₁ E₂ 0 ⊞₂ aevalNeIdeal S.T j E₁ E₂ (-1)) = 2 * sumIdentity_16 η l j ^ 2 - lo η l ^ 2 * windowMass η ∧
    dist (aevalNeIdeal S.T j E₁ E₂ 0 ⊞₂ aevalNeIdeal S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • aevalNeIdeal S.T j E₁ E₂ σ) ^ 2 = 2 * lo η l ^ 2 * windowMass η

def PrimeNeZeroCondition_59 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n j : ℕ} {t η l : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n l η)
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (σ : ℤ), ParWidthFactorialBoundTestData p n t η l → CoeffConditionCondition_2 S → j < n → IsUniformLocal (pairVariables E₁ E₂) →
  dist ((disjointUnionImpl t)⁻¹ • hZImpl p (existsIdealMvPolynomial (sumIdentity_11 t + 2)) (fun v => ncardCard v • aevalNeIdeal S.T j E₁ E₂ (existsIdealMvPolynomial _ v)) σ)
    (aevalNeIdeal S.T j E₁ E₂ σ) ≤ 3 * lo η l * (arithmeticInProof_22 t + t⁻¹ ^ 8)

def SumIdentityCondition : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, ParWidthFactorialBoundTestData p n t η l → j < n → 0 ≤ ε → ε ≤ 2 * t⁻¹ ^ 5 →
  10 ≤ sumIdentity_16 η l j ∧ lo η l * ε + 6 ≤ sumIdentity_16 η l j / 5 ∧
    (sumIdentity_16 η l j + lo η l * ε + 14) * sumIdentity_36 t η l (sumIdentity_16 η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * windowMass η

structure SubringOrderExponentTestData [K : subringInProof] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : subringInProof.SubringLamCondition s

def SubringSubmoduleCondition_6 : Prop := ∀ [subringInProof] {n : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)], SubringOrderExponentTestData n s →
  ∀ p : submoduleInProof_12 10 s.J, ParWidthFactorialBoundTestData p.1 n (sumIffAeval s) (subringMembership s) s.lam

def SubringArithmeticCondition_7 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n j : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C] {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic.ScaleRegime.IndepCondition d 𝒮 j (sumIdentity_11 (sumIffAeval s) + 2) 1 ε₁ ε₂ D₁ D₂), d.NumberFieldAlgebraMapCondition C → SubringOrderExponentTestData n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (sumIdentity_11 (sumIffAeval s) + 2) → A.M.F) (R : ℕ) (r : ℝ), (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.IsFiniteStepGenerated (z v) ∧ BinaryForms.IsIntegerStepWithin (z v) R ∧ |(z v).firstMoment| ≤ 2 ∧ radius (y v) = r ∧ dist (z v) (ncardCard v • y v) ≤ 2 ∧
      dist (z v).shiftByNegFirstMoment (ncardCard v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ disjointUnionImpl (sumIffAeval s) * (lo (subringMembership s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    EvalGtNcardCondition (ε₁ + ε₂ + s.tiImpl 1) fun p => ∀ v,
      dist (A.reduceFiltration p.1 (y v)) ((𝒮 p).evalEqZero_2 (U.x p v)) ≤ lo (subringMembership s) s.lam * (ε₁ + ε₂) + 5

def SubringSupportMonomialCondition : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {s : Sc} [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.IsFiniteStepGenerated (z v)) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R), d.NumberFieldAlgebraMapCondition C →
  subringInProof.SubringLamCondition s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
  EvalGtNcardCondition (2 * s.tiImpl 1) fun p : submoduleInProof_12 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.reduceFiltration p.1 ((TranscendentalAevalCondition.dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))))
      (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (existsIdealMvPolynomial k) x Q) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) (x v) + 1

def SubringArithmeticCondition_13 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n j Q : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C] {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic.ScaleRegime.IndepCondition d 𝒮 j (sumIdentity_11 (sumIffAeval s) + 2) 1 ε₁ ε₂ D₁ D₂), d.NumberFieldAlgebraMapCondition C → SubringOrderExponentTestData n s → j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ erImpl s 5 → ε₂ ≤ erImpl s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (disjointUnionImpl (sumIffAeval s) * lo (subringMembership s) s.lam * (D₁ + D₂ + valuationIdentity_5 s * Real.log Q + s.lam ^ 21)) ∧
    EvalGtNcardCondition (ε₁ + ε₂ + 3 * s.tiImpl 1) fun p => dist (A.reduceFiltration p.1 h)
      ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial _) (fun v => ncardCard v • U.x p v) Q)) ≤ disjointUnionImpl (sumIffAeval s) * (lo (subringMembership s) s.lam * (ε₁ + ε₂) + 14)

def SubringArithmeticCondition_11 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n j Q : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C] {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic.ScaleRegime.IndepCondition d 𝒮 j (sumIdentity_11 (sumIffAeval s) + 2) 1 ε₁ ε₂ D₁ D₂), d.NumberFieldAlgebraMapCondition C → SubringOrderExponentTestData n s →
  (∀ p, CoeffConditionCondition_2 (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ erImpl s 5 → ε₂ ≤ erImpl s 5 → D₁ ≤ s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + valuationIdentity_5 s * Real.log Q + s.lam ^ 21) ∧
    EvalGtNcardCondition (ε₁ + ε₂ + 3 * s.tiImpl 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2
      ((𝒮 p).T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤ ε₁ + ε₂ + 7 / 2 * arithmeticInProof_22 (sumIffAeval s)

def SubringArithmeticCondition_10 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n j : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C] (𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ), d.NumberFieldAlgebraMapCondition C →
  SubringOrderExponentTestData n s → (∀ p, CoeffConditionCondition_2 (𝒮 p)) → j < n → 30 * s.logSubIff n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ erImpl s 5 → ε₂ ≤ erImpl s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.logSubIff n 10) ε₁ D₁ →
  Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
  Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * arithmeticInProof_22 (sumIffAeval s))
    (D₁ + D₂ + valuationIdentity_5 s * Real.log (expSubIff z) + s.lam ^ 219)

def SubringArithmeticCondition_12 : Prop := ∀ [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C] (𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s), d.NumberFieldAlgebraMapCondition C → DenseGeometryEstimates.NatAbsMinCondition n 6 s →
  (∀ p, CoeffConditionCondition_2 (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.logSubIff n 10 ≤ z → z ≤ 30 * s.logSubIff n 10 →
  Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * erImpl s 6) (s.lam ^ 256)

def SubringArithmeticCondition_9 : Prop := ∀ [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C] (𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s), d.NumberFieldAlgebraMapCondition C → DenseGeometryEstimates.NatAbsMinCondition n 6 s →
  (∀ p, CoeffConditionCondition_2 (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(sumIffAeval s) → ∀ j ≤ n, ∀ z : ℝ, 10 * s.logSubIff n 10 ≤ z →
  z ≤ 2 * s.J → Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * arithmeticInProof_22 (sumIffAeval s))
    (valuationIdentity_5 s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def ArithmeticCondition_90 : Prop := PrimeNeZeroCondition_14 → PrimeNeZeroCondition_55 → PrimeNeZeroCondition_71
def ArithmeticCondition_77 : Prop := PrimeNeZeroCondition_48 → PrimeNeZeroCondition_38
def ArithmeticCondition_101 : Prop := PrimeNeZeroCondition_14 → PrimeNeZeroCondition_55 → PrimeNeZeroCondition_56 → PrimeNeZeroCondition → PrimeNeZeroCondition_38 → PrimeNeZeroCondition_59
def ArithmeticCondition_98 : Prop := SubringSubmoduleCondition_6 → SubringArithmeticCondition_7 → SubringSupportMonomialCondition → PrimeNeZeroCondition → PrimeNeZeroCondition_71 → SumIdentityCondition → SubringArithmeticCondition_13
def ArithmeticCondition_97 : Prop := SubringSubmoduleCondition_6 → SubringArithmeticCondition_13 → PrimeNeZeroCondition_59 → SubringArithmeticCondition_11
def ArithmeticCondition_89 : Prop := SubringArithmeticCondition_11 → SubringArithmeticCondition_10
def ArithmeticCondition_91 : Prop :=
  DenseGeometryEstimates.SubringSubmoduleCondition → DenseGeometryEstimates.SubringArithmeticCondition → DenseGeometryEstimates.SubringArithmeticCondition_3 → DenseGeometryEstimates.SubringArithmeticCondition_2 → SubringArithmeticCondition_12
def ArithmeticCondition_76 : Prop := SubringArithmeticCondition_12 → SubringArithmeticCondition_10 → SubringArithmeticCondition_9
def ArithmeticCondition_72 : Prop := SubringArithmeticCondition_9 → MaxLogCondition

theorem topSizes (num : DenseGeometryEstimates.SubringSubmoduleCondition) (zero : DenseGeometryEstimates.SubringArithmeticCondition) (succ : DenseGeometryEstimates.SubringArithmeticCondition_3)
    (small : DenseGeometryEstimates.SubringArithmeticCondition_2) (mulMemOfReal : PrimeNeZeroCondition_55) (test : PrimeNeZeroCondition_14) (two : PrimeNeZeroCondition_56) (lines : PrimeNeZeroCondition)
    (cons : PrimeNeZeroCondition_48) (testInProof : SumIdentityCondition) (logBound : SubringSubmoduleCondition_6) (onePointInfinite : SubringArithmeticCondition_7) (red : SubringSupportMonomialCondition)
    (polynomialMvPolynomial_2 : ArithmeticCondition_90) (zMod_47 : ArithmeticCondition_77) (placeForm : ArithmeticCondition_101) (aevalEqAlgebraMap : ArithmeticCondition_98) (fibre : ArithmeticCondition_97)
    (symDistinct : ArithmeticCondition_89) (least : ArithmeticCondition_91) (sizes : ArithmeticCondition_76) (top : ArithmeticCondition_72) : MaxLogCondition :=
  top (sizes (least num zero succ small) (symDistinct (fibre logBound (aevalEqAlgebraMap logBound onePointInfinite red lines (polynomialMvPolynomial_2 test mulMemOfReal) testInProof)
    (placeForm test mulMemOfReal two lines (zMod_47 cons)))))

end Arithmetic.E.WidthExponentTheory
