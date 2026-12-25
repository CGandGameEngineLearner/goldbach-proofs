module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepHz

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev ProjectiveVarietiesCondition (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def matrixInProof_210 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (ProjectiveVarietiesCondition n) (ProjectiveVarietiesCondition n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def subInProof_63 (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (ProjectiveVarietiesCondition n) :=
  (piSubspace fun m : ProjectiveVarietiesCondition n => z.step (R - m.1 0)).map (matrixInProof_210 g n)
def onePoint_11 (x : M.F) (c : ℝ) : ℝ := c * M.mass - x.firstMoment
def onePoint_10 (x : M.F) (c : ℝ) : ℝ := (radius x ^ 2 - (2 * c - 1) * x.firstMoment + c * (c - 1) * M.mass) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def matrixInProof_165 (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def onePoint_7 (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (onePointEmbedding p)
def onePoint_6 (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (onePointEmbedding p) v)
variable {p}
def onePoint_12 (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  onePoint_6 p fun t => t.elim z₀ (z j)
def onePoint_13 (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  onePoint_6 p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure ComputableIrreducibleCondition (M : FiniteMassSubmoduleSystem.{0} K) where
  c : TopIntSmulSubData M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, IsIntegerStepWithin (z j a) c.R
namespace ComputableIrreducibleCondition
variable (P : ComputableIrreducibleCondition p M)
def E (n : ℕ) : M.Sub (ProjectiveVarietiesCondition n) := subInProof_63 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, subInProof_63 (matrixInProof_165 p j a) (P.z j a) P.c.R n
variable [Infinite K]
def onePointOnePoint (j : OnePoint (ZMod p)) : M.F := onePointData (onePoint_7 p K) (onePoint_12 P.c.z P.z j) P.c.R OnePoint.infty
def onePointInfty_2 (a b : ZMod p) : M.F := onePointData (onePoint_7 p K) (onePoint_13 P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (dataOfPoints (onePoint_7 p K) (onePoint_12 P.c.z P.z j) P.c.R).saturatedFiltration.subInProof_12
  (toZeroMatrix OnePoint.infty) (by rw [matrixEqOne_2]; exact one_ne_zero) P.c
def AddSubmonoidIsFormCondition : M.F := onePointData (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end ComputableIrreducibleCondition
end ArithmeticProofFramework.ResidueGeometry
