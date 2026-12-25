module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

section PrimeNeZeroCondition
variable {k : Type} [Field k] {ι : Type}
def maxNatDegree (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def elimVAdd (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def vAdd (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ := b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def stepBoundInProof_2 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if elimVAdd l f g = 0 then a else min (a : ℤ) (2 * vAdd b (maxNatDegree f g) (elimVAdd l f g) - a)
def stepBoundOnePoint (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, stepBoundInProof_2 (a v) (b v) (l v) f g - 2 * maxNatDegree f g
def matrixIdentityOnePoint (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := stepBoundOnePoint a N id id f g
open Classical in
def matrixIdentity_3 (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def onePoint_4 (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (matrixIdentity_3 (f.coeff (maxNatDegree f g)) (g.coeff (maxNatDegree f g))) fun v => matrixIdentity_3 (f.eval v) (g.eval v)
def IsMaxOrderIndexSet (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → matrixIdentityOnePoint a N f' g' ≤ matrixIdentityOnePoint a N f g
end PrimeNeZeroCondition

section Split
variable {k : Type} [Field k] {ι : Type}
def NatDegreeElimVAddCondition (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧ ∀ v ∈ N, elimVAdd (l v) x y = 0 ∨ 2 * n v ≤ vAdd (b v) D (elimVAdd (l v) x y)
def elimSplit (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def onePointZMod_5 (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end ArithmeticProofFramework.ResidueGeometry
