module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.SumLeData2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.AppStepCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

namespace Sc
def logHeightLeFinrank_2 (s : Sc) (n C₀ k : ℕ) : ℕ := s.algebraMapIdentity n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.logHeightLeFinrank_2 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem leAddLeftLamIdentityLe (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.logHeightLeFinrank_2 n C₀ k := Nat.le_add_left _ _
def lamIdentity (s : Sc) : ℝ≥0 := s.lam.toNNReal
def matrixZMod (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def polynomialMvPolynomial (s : Sc) (c : ℕ) : ℝ≥0 := (s.tiImpl c).toNNReal
def boxSubmoduleZMod (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def boxSubmoduleZMod_2 (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.submoduleZMod_5 {q q' : ℕ} (B : Box q q') : MixedSampleSpace → ZMod q := moveVar (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ} (T : TowerConstantsImpl W n lam η)
variable {q : ℕ} [NeZero q]

structure submoduleInProof_7 (j : ℕ) (δ : ℝ) (yo : (MixedSampleSpace → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  totalDegreeIffEval : ∀ X, IsUniformLocal X → IndepDistCondition δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : DistSubmoduleCondition δ yo fun X => hiN η lam • entropyFiltration W X
def PderivGtCondition (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (MixedSampleSpace → ZMod q) → W.M.F) : Prop :=
  ∀ (X : MixedSampleSpace → ZMod q) (Y : MixedSampleSpace → ZMod q') (E : MixedSampleSpace → ZMod (p ^ n)), IsUniformLocal (pairVariables X Y) → FilterPrimesPrimesCondition s E (lieLeNorm Y) →
    dist (yo (mvPolynomialPolynomial_2 X fun ω => p * lieLeNorm Y ω) ⊞₂ hiN η lam • T.G j E) (yo X ⊞₂ hiN η lam • T.G j E) ≤ δ
structure SubmoduleZModIndepLamData (j : ℕ) (δ m : ℝ) (yo : (MixedSampleSpace → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : MixedSampleSpace → ZMod q) (V : MixedSampleSpace → ℤ), IsUniformLocal X → Indep X V → (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (mvPolynomialPolynomial_2 X V)) (yo X) ≤ δ
  two : ∀ (X : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod (p ^ n)), IsUniformLocal (pairVariables X E) →
    dist (yo (mvPolynomialPolynomial_2 X fun ω => -(p * lieLeNorm E ω)) ⊞₂ hiN η lam • T.G j E) (yo X ⊞₂ hiN η lam • T.G j E) ≤ δ
structure SubmoduleSubmoduleConditionCondition (j : ℕ) (δ : ℝ) (yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : DistSubmoduleCondition δ yh fun E => lam.toNNReal • entropyFiltration W E
  low : DistSubmoduleCondition δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : DistSubmoduleCondition δ yh fun E => lam.toNNReal • T.f j E
def countableAlgebraicNumbers {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  aevalEqRange W θ (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => B.g (toNNRealSubmodule v) • z) 6)

variable {T}
theorem submoduleInProof_7.mono {j δ δ'} {yo : (MixedSampleSpace → ZMod q) → W.M.F} (h : submoduleInProof_7 T j δ yo) (hδ : δ ≤ δ') : submoduleInProof_7 T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hi => (h.totalDegreeIffEval X hX E hE hi).trans hδ, fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem PderivGtCondition.mono {s j δ δ' q'} [NeZero q'] {yo : (MixedSampleSpace → ZMod q) → W.M.F} (h : PderivGtCondition T s j δ q' yo) (hδ : δ ≤ δ') :
    PderivGtCondition T s j δ' q' yo := fun X Y E h₁ h₂ => (h X Y E h₁ h₂).trans hδ
theorem SubmoduleZModIndepLamData.mono {j δ δ' m} {yo : (MixedSampleSpace → ZMod q) → W.M.F} (h : SubmoduleZModIndepLamData T j δ m yo) (hδ : δ ≤ δ') :
    SubmoduleZModIndepLamData T j δ' m yo :=
  ⟨fun X V h₁ h₂ h₃ => (h.one X V h₁ h₂ h₃).trans hδ, fun X E h₁ => (h.two X E h₁).trans hδ⟩
theorem SubmoduleSubmoduleConditionCondition.mono {j δ δ'} {yh : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} (h : SubmoduleSubmoduleConditionCondition T j δ yh) (hδ : δ ≤ δ') : SubmoduleSubmoduleConditionCondition T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩

end ArithmeticProofFramework.ResidueGeometry
