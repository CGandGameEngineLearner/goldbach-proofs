module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n C₀ : ℕ)

def SubIffFamCondition_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (V : MixedSampleSpace → ℤ), MatrixPosCardBitsData s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (s.erImpl a) (s.erImpl a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev boxInitCondition (s : Sc) (n C₀ j : ℕ) := Box (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (s.logHeightLeFinrank_2 n C₀ (ex n j))
structure InitCondition {s : Sc} (𝒮 : FamImpl A n C₀ s) {j : ℕ} (B : boxInitCondition s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm B.Y)
  off : ∃ I, RenamingDisjointCondition I G ∧ coordIndex (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) B.naturalInProof_3 ∉ I
structure MvPolynomialSmallAevalIsLeftData {s : Sc} (𝒮 : FamImpl A n C₀ s) {j : ℕ} (B : boxInitCondition s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistBound_3 : dist y (projFixedByStabilizer B.X y) ≤ s.tiImpl 2
  shadow : EvalGtNcardCondition ε fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (ε * s.lam) yo ∧ StepCondition (yo B.X) R ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo B.X)) ≤ ε * s.lam
def MatrixAlgCondition {s : Sc} {j : ℕ} (B : boxInitCondition s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  EvalGtNcardCondition ς fun p : submoduleInProof_12 C₀ s.J => dist (B.g p.1 • (A.reduceFiltration p.1 y ⊞₂ hiN s.subringMembership s.lam • A.reduceFiltration p.1 G))
    (A.reduceFiltration p.1 y ⊞₂ hiN s.subringMembership s.lam • A.reduceFiltration p.1 G) ≤ e
variable (n C₀)
def KeepKeepData (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff_2, ∀ 𝒮 : FamImpl A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcardCondition (s.erImpl a) fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (s.erImpl a * s.lam) yo ∧
    PderivGtCondition (𝒮 p).T s j (s.erImpl a * s.lam) (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo (coordVar (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) l))) ≤ s.erImpl a * s.lam
def SubIffFamCondition_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff_2, ∀ 𝒮 : FamImpl A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcardCondition (s.erImpl a) fun p => ∃ yh, SubmoduleSubmoduleConditionCondition (𝒮 p).T j (s.erImpl a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yh E)) ≤ s.erImpl a * s.lam
def SubIffFamCondition (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff_2, ∀ 𝒮 : FamImpl A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (s.erImpl a) (s.erImpl a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def IsRatValuationIdentityCondition {s : Sc} (𝒮 : FamImpl A n C₀ s) (x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, MeasureUniformOnCondition s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε ε y x L
def Sc.valuationIdentity_5 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership
variable (n C₀)
def SubIffFamCondition_4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erImpl a) (s.valuationIdentity_5 * j * z + s.lam ^ c)

end ArithmeticProofFramework.ResidueGeometry
