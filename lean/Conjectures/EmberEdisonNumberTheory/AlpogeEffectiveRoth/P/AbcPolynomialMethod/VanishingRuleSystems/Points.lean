import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section valueEqZero_23
def explicitBounds_16 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def explicitBounds_28 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def explicitBounds_23 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * explicitBounds_28 k) *
    (explicitBounds_16 k / (k : ℝ) ^ 2) ^ (s - j)

def explicitBounds_12 (k s : ℕ) : ℝ := explicitBounds_23 k s 1 * explicitBounds_16 k / (20 * (k : ℝ) ^ 2)

def explicitBounds_36 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * explicitBounds_12 k s

def iocInProof (k s j : ℕ) : ℝ := explicitBounds_12 k s + explicitBounds_28 k * ∑ i ∈ Finset.Ioc j s, explicitBounds_23 k s i

def explicitBounds_51 (k s j : ℕ) (N : ℝ) : ℕ := ⌊explicitBounds_23 k s j * N⌋₊

def explicitBounds_55 (k s j G : ℕ) : ℝ := G *
    (explicitBounds_23 k s j - 2 * explicitBounds_23 k s (j - 1) - 4 * explicitBounds_12 k s) - 4 * explicitBounds_12 k s

def maxInProof_20 (k s j G : ℕ) : ℝ := max 0 (explicitBounds_55 k s j G)

def explicitBounds_32 (k s j : ℕ) (γ' : ℝ) : ℝ := explicitBounds_23 k s j * γ' + explicitBounds_36 k s j + explicitBounds_12 k s

def explicitBounds_40 (k s : ℕ) : ℕ := ⌈(k : ℝ) / explicitBounds_12 k s⌉₊

def arithmeticExplicitInequalities (d n k s : ℕ) : ℕ := Arithmetic.ConstantTuple.arithmeticConstantTuple_2 d n (explicitBounds_40 k s)

def explicitBounds_64 (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * explicitBounds_16 k) + 2) ^ (j + 1) / (explicitBounds_23 k s 1 * explicitBounds_16 k)

end valueEqZero_23
def constantTupleConstantFamily (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := arithmeticExplicitInequalities (Fintype.card ι) n k s

abbrev BGtPrimePrimeSetoidData (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) priorityInProof (ι κ φ : Type) (s : ℕ) :
    DecidableEq (BGtPrimePrimeSetoidData ι κ φ s) := Classical.decEq _

abbrev PointsImpl (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def depthInProof_3 : BGtPrimePrimeSetoidData ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def univFilter_5 (i : Fin s) : Finset (BGtPrimePrimeSetoidData ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def univFilter_29 : Finset (BGtPrimePrimeSetoidData ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def submoduleArithmetic (i : Fin s) : submoduleInProof_6 (Arithmetic.IhCases (BGtPrimePrimeSetoidData ι κ φ s) (PointsImpl ι s (constantTupleConstantFamily ι n s k))) :=
  .submoduleInProof_45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (univFilter_5 κ i) (2 * explicitBounds_12 k s)))
    ((Finset.univ : Finset (ι → Fin (constantTupleConstantFamily ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (univFilter_5 κ i) (2 * explicitBounds_12 k s)))

def submoduleArithmetic_2 : submoduleInProof_6 (Arithmetic.IhCases (BGtPrimePrimeSetoidData ι κ φ s) (PointsImpl ι s (constantTupleConstantFamily ι n s k))) :=
    .atom (.t (.inl ()) (univFilter_29 κ) (explicitBounds_12 k s))

end subgroupElim_2
section valuationBound_9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def aevalMatrixDependent (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PointsImpl ι s (constantTupleConstantFamily ι n s k) → BGtPrimePrimeSetoidData ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def elimInr_45 (n : ℕ) (v : elimInr (fun _ : ι => n)) : elimInr (depthInProof_3 ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def subfieldInProof_20 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
    (depthInProof_3 ι κ φ n s) :=
  rename (elimInr_45 (κ := κ) (φ := φ) (s := s) n)

end valuationBound_9
end ExplicitBounds.DepZMODTheory
