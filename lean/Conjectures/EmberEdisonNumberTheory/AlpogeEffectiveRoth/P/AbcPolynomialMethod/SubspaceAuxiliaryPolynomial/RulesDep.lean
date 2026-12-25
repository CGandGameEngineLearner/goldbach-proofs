import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def intLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive IhCases (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace IhCases
variable {ι V : Type}
def SubringLamCondition (k : ℕ) : IhCases ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def subalgebraInProof (A : Set V) : IhCases ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end IhCases

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def submoduleSubfield_11 : IhCases ι V → Submodule (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N)
  | .t z T θ => natDegreeEqPolynomial p dep _ N (submoduleDep_4 dep _ (wittVector_2 p _ (y z)) (valuationLtOne_2 T) (θ * N))
  | .c ω γ => natDegreeEqPolynomial p dep _ N (submoduleDep_6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def comapInProof (x x' : submoduleInProof_6 (IhCases ι V)) : ℝ :=
  finrankInProof (x.eval (submoduleSubfield_11 p dep N y)) (x'.eval (submoduleSubfield_11 p dep N y)) / Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N)
end

structure MatrixSubmoduleArithmeticAction (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : submoduleInProof_6 (IhCases ι V)
structure SubmoduleAtomRulesData (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (MatrixSubmoduleArithmeticAction ι V)
def SubmoduleAtomRulesData.S {ι V : Type} (r : SubmoduleAtomRulesData ι V) : submoduleInProof_6 (IhCases ι V) := .atom (.t r.z r.T r.θ)
def SubmoduleAtomRulesData.K {ι V : Type} (o : V) (r : SubmoduleAtomRulesData ι V) : submoduleInProof_6 (IhCases ι V) :=
  .submoduleInProof_45 (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure FinDecDepRulesData : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (SubmoduleAtomRulesData ι V)
attribute [instance] FinDecDepRulesData.fin FinDecDepRulesData.dec
namespace FinDecDepRulesData
variable (T : FinDecDepRulesData)
structure ArithmeticBoundConditionCondition : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2 (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.ForAllDataInProof (IhCases.SubringLamCondition T.k) ∧ (r.K T.o).ForAllDataInProof (fun a => a.SubringLamCondition T.k ∧ a.subalgebraInProof T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
end FinDecDepRulesData

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def submoduleInProof_15 (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) : Submodule K (idealMvPowerSeries K fun _ : ι => n) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 1 ⊓ submoduleDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) :
    ℕ → Submodule K (idealMvPowerSeries K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ submoduleDep p _ K 1 k ⊓ submoduleDep p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k r ⊔ null r τ γ U j) * submoduleDep p _ K 1 k
end
def CharZeroCondition {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * intLogHeight (F.coeff a) ≤ J

def IntegerPrimeVanishingCriterion (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, CharZeroCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroCondition k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F = 0

open NumberField in
def NumberFieldFinrankCondition_11 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end Arithmetic
