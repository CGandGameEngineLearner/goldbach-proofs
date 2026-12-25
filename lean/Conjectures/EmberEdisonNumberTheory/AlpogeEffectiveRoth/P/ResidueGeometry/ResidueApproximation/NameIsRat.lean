import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ETHl

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

def CharZeroSupportMonomialCondition : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : FiniteMassSubmoduleSystem.{0} K} {k m' R : ℕ} (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, BinaryForms.IsIntegerStepWithin (z s) R) → (∀ s, radius (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : BinaryForms.Data M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = intMatrixCast K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - radius ((k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : subringInProof] {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n a : ℕ)
def bMembership (s : Sc) : ℝ≥0 := (8 * n * sumIffAeval s ^ (2 * a)).toNNReal
def subringMembershipBMembership (s : Sc) : ℝ := subringMembership s + 2 / bMembership n a s
def mvPolynomialInProof_4 (s : Sc) : ℝ := sumIffAeval s ^ (2 * a + 2)
def inlEqOne (s : Sc) : ℝ := erImpl s ((4 * a + 4) * (n + 1) + 1)
def rankLeMinpoly (s : Sc) : ℝ := inlEqOne n a s * s.lam / sumIffAeval s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.logHeightLeFinrank_2 n 10 (3 * n + 51 - i)
structure NatAbsMinCondition (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : subringInProof.SubringLamCondition s
variable {n}
structure ArithmeticFamLowNameData {s : Sc} (𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s) where
  D : ∀ p, PrimeDigitModel (𝒮 p).W
  low : ∀ p, GoodRuleTower (D p) (subringMembership s) s.lamIdentity
  high : ∀ p, GoodRuleTower (D p) (subringMembershipBMembership n a s) s.lamIdentity
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} (T : ArithmeticFamLowNameData a 𝒮)
structure MvPolynomialSmallAevalIsLeftData (c : MvPolynomialReflMoveIntegerCases n (size n s)) (I : Finset MixedAlphabetIndex) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, IsFixedByStabilizer (submoduleSize I) (uo p)
  good : EvalGtNcardCondition ς fun p => dist (A.reduceFiltration p.1 u) ((𝒮 p).evalEqZero_2 (uo p)) ≤ e ∧ HermiteCondition (T.low p) c I δ (uo p)
def EqvMvPolynomialCondition (k j : ℕ) : Prop := ∃ y : ∀ p, PrimePowerFiltrationRule (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (EvalGtNcardCondition (9 * mvPolynomialInProof_4 a s ^ k * inlEqOne n a s) fun p =>
    DistSubmoduleCondition (mvPolynomialInProof_4 a s ^ k * √(sumIffAeval s * inlEqOne n a s) * s.lam) (fun E => s.lamIdentity • (T.low p).G j E) (y p) ∧
    DistSubmoduleCondition (mvPolynomialInProof_4 a s ^ k * √(sumIffAeval s * inlEqOne n a s) * s.lam) (y p) (fun E => s.lamIdentity • logHeightLeFinrank_3 (T.high p) (j - k) j E) ∧
    ∀ E, IsUniformLocal E → radius (polynomialIff (y p E)) ≤ 2 * (mvPolynomialInProof_4 a s ^ k * inlEqOne n a s * s.lam)) ∧
  ∀ V, MatrixPosCardBitsData s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * mvPolynomialInProof_4 a s ^ k * s.lam * sumIffAeval s ^ 2) (3 * mvPolynomialInProof_4 a s ^ k * s.lam ^ 255) ∧
      Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (9 * mvPolynomialInProof_4 a s ^ k * inlEqOne n a s) (mvPolynomialInProof_4 a s ^ k * inlEqOne n a s * s.lam) u (fun p => (y p).up n) V
end Defs

def SubringSubmoduleCondition : Prop := ∀ [subringInProof] {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)], NatAbsMinCondition n a s →
  ∀ p : submoduleInProof_12 10 s.J, NumberFieldLogHeightCondition p.1 n s.lamIdentity (toNNRealSubmodule_3 (subringMembershipBMembership n a s) s.lamIdentity) (hiN (subringMembershipBMembership n a s) s.lamIdentity) (sumIffAeval s) s.J ∧
    ResidueGeometry.IsAdmissibleWindow p.1 (subringMembership s) s.lamIdentity ∧ ResidueGeometry.IsAdmissibleWindow p.1 (subringMembershipBMembership n a s) s.lamIdentity ∧ ((p.1 : ℕ) : ℝ) ^ n ≤ s.logHeightLeFinrank_2 n 10 1

def SubringBMembershipCondition : Prop := ∀ [subringInProof] {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)], NatAbsMinCondition n a s →
  1 ≤ bMembership n a s ∧ 202 * (bMembership n a s : ℝ) ≤ mvPolynomialInProof_4 a s ∧ sumIffAeval s ^ 6 ≤ inlEqOne n a s ^ 3 * s.lam ∧
    mvPolynomialInProof_4 a s ^ (n + 1) * √(sumIffAeval s * inlEqOne n a s) = 1 ∧ n * (windowMass (subringMembershipBMembership n a s) - windowMass (subringMembership s)) ≤ erImpl s a ^ 2 / 4 ∧
    n * windowMass (subringMembershipBMembership n a s) ≤ 1 ∧ (∀ k, 2 * (s.logHeightLeFinrank_2 n 10 k : ℝ) * s.J ^ 45 ≤ s.logHeightLeFinrank_2 n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ sumIffAeval s ^ 2

def SubringArithmeticCondition_5 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} (T : ArithmeticFamLowNameData a 𝒮) {c : MvPolynomialReflMoveIntegerCases n (size n s)} {I : Finset MixedAlphabetIndex} {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.NumberFieldAlgebraMapCondition C → NatAbsMinCondition n a s → MvPolynomialSmallAevalIsLeftData d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * sumIffAeval s ^ 2 → B ≤ s.J → radius u ≤ 3 / 2 * s.lam * sumIffAeval s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (nameInProof_3 : ∀ p, (𝒮 p).W.M.F),
    MvPolynomialSmallAevalIsLeftData d T c (insert (c.name n) I) u' nameInProof_3 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.tiImpl 3) (e + 5) (δ + 2) ∧
    radius u' ^ 2 ≤ radius u ^ 2 - Ψ + 23 * s.lam * sumIffAeval s ^ 2 ∧
    EvalGtNcardCondition (ς + 2 * s.tiImpl 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def SubringArithmeticCondition_6 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} (T : ArithmeticFamLowNameData a 𝒮), d.NumberFieldAlgebraMapCondition C → NatAbsMinCondition n a s →
  ∃ (c : MvPolynomialReflMoveIntegerCases n (size n s)) (I : Finset MixedAlphabetIndex) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    MvPolynomialSmallAevalIsLeftData d T c I u uo (2 * s.lam * sumIffAeval s ^ 2) (s.lam ^ 5) (inlEqOne n a s) (rankLeMinpoly n a s) (rankLeMinpoly n a s) ∧ c.name n ∉ I ∧
    EvalGtNcardCondition (inlEqOne n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * rankLeMinpoly n a s

def SubringArithmeticCondition_4 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, PrimePowerFiltrationRule (𝒮 p).W j}, d.NumberFieldAlgebraMapCondition C → NatAbsMinCondition n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, LocLocValuationIdentitySourceData Z x (b p) j (2 * s.logHeightLeFinrank_2 n 10 k) s.J) → (∀ p, EqvIndepCondition Z x (b p) s.lamIdentity (Y p)) →
  (EvalGtNcardCondition ς fun p => dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (b p)) ≤ e ∧ PderivGtCondition Z x (b p) j (2 * s.logHeightLeFinrank_2 n 10 k) s.J δ) →
  (EvalGtNcardCondition (ς + 3 * s.tiImpl 1) fun p => ∀ E, IsUniformLocal E → radius (polynomialIff (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, MatrixPosCardBitsData s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n 10 k) →
    ∃ u, IsRat d u (R + s.lam * sumIffAeval s ^ 2 + 2) (B + s.lam ^ 138) ∧
      Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + 2 * s.tiImpl 1) (e + δ + 4) u (fun p => (Y p).up n) V

def SubringArithmeticCondition_8 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} {k j : ℕ} (B : Box (s.logHeightLeFinrank_2 n 10 k) (s.logHeightLeFinrank_2 n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, PrimePowerFiltrationRule (𝒮 p).W (j + 1)} {y' : ∀ p, PrimePowerFiltrationRule (𝒮 p).W j}, d.NumberFieldAlgebraMapCondition C →
  NatAbsMinCondition n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, EqvEqvCondition θ (y p) (y' p) (y₄ p)) →
  Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e v (fun p => (y p).up n) (lieLeNorm B.X) → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e v' (fun p => (y' p).up n) (lieLeNorm B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * sumIffAeval s ^ 2) (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, IsFixedByStabilizer B.submoduleZMod_5 (b p)) ∧ EvalGtNcardCondition (2 * ς + s.tiImpl 1) fun p => dist (A.reduceFiltration p.1 u) ((𝒮 p).evalEqZero_2 (b p)) ≤ 7 * e ∧
      (∀ E E₂, IsUniformLocal (pairVariables E E₂) → radius (polynomialIff (eqvInProof_7 θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E → eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.submoduleZMod_5) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def SubringArithmeticCondition : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} (T : ArithmeticFamLowNameData a 𝒮), d.NumberFieldAlgebraMapCondition C → NatAbsMinCondition n a s →
  ∀ j ≤ n, EqvMvPolynomialCondition d T 0 j

def SubringArithmeticCondition_3 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} (T : ArithmeticFamLowNameData a 𝒮), d.NumberFieldAlgebraMapCondition C → NatAbsMinCondition n a s →
  ∀ k j, k ≤ j → j < n → EqvMvPolynomialCondition d T k (j + 1) → EqvMvPolynomialCondition d T k j → EqvMvPolynomialCondition d T (k + 1) (j + 1)

def SubringArithmeticCondition_2 : Prop := ∀ [subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]
  {𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s} (T : ArithmeticFamLowNameData a 𝒮), d.NumberFieldAlgebraMapCondition C → NatAbsMinCondition n a s →
  ∀ j ≤ n, EqvMvPolynomialCondition d T j j → ∀ V : MixedSampleSpace → ℤ, MatrixPosCardBitsData s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n 10 (ex n j)) →
  ∃ y, IsRat d y (sumIffAeval s + 1) (s.lam ^ 256) ∧ Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (erImpl s a) (erImpl s a) y (fun p => (𝒮 p).T.G j) V

end Arithmetic.E.DenseGeometryEstimates
