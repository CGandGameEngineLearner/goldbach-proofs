module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Congr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

def adaptedBoxSum (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  boxSum (Finset.range d) fun l => if l ∈ s then lowDigitExtension G (evenForm (column g l)) else G.up (j + 1) (evenForm (column g l))
def IsAdaptedBasis (g : stableGLModPow p j) (s : Finset ℕ) (d : ℕ) (BsImpl : Submodule (ZMod p) (FpSpace p)) : Prop :=
  stableGL.ActsBelow g d ∧ s ⊆ Finset.range d ∧ BsImpl = Submodule.span (ZMod p) ((fun l => reduceModP (column g l)) '' s)
open Classical in
def subspaceFiltration (G : PrimePowerFiltrationRule W j) (BsImpl : Submodule (ZMod p) (FpSpace p)) (d : ℕ) : W.M.F :=
  if h : ∃ valuationLtIsAlgebraic : stableGLModPow p j × Finset ℕ, IsAdaptedBasis valuationLtIsAlgebraic.1 valuationLtIsAlgebraic.2 d BsImpl then adaptedBoxSum G h.choose.1 h.choose.2 d else 0
def coordSubspace (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (FpSpace p) := Finsupp.supported _ _ (Finset.range d : Set ℕ)
def Vf (G : PrimePowerFiltrationRule W j) (d : ℕ) : W.M.F := subspaceFiltration G (coordSubspace p d) d
def hyperplaneCorrection (D : PrimeDigitModel W) (η l : ℝ) (g : stableGLModPow p j) (d : ℕ) : W.M.F :=
  boxSum (Finset.range d) (fun i => offWindowHighDigits D η l j (evenForm (column g i))) ⊞₂ negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)
def hyperplaneFiltrationAt (D : PrimeDigitModel W) (η l : ℝ) (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (φ : FpDual p) (d : ℕ) : W.M.F :=
  subspaceFiltration G (LinearMap.ker φ ⊓ coordSubspace p d) d ⊞₂ hyperplaneCorrection D η l g d
open Classical in
def hyperplaneFiltration (D : PrimeDigitModel W) (η l : ℝ) (G : PrimePowerFiltrationRule W j) (φ : FpDual p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then hyperplaneFiltrationAt D η l G 1 φ h.choose else 0

end ArithmeticProofFramework.ResidueGeometry
