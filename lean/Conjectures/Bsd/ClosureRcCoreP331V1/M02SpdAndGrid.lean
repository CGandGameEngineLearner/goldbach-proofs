import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1.M01Frames

/-!
Pure signature-only analytic and geometric cores for
OAI.NumberTheory.RankCircuits.SPD (block, berth, defect, chamber, horo)
and OAI.NumberTheory.RankCircuits.Grid (matrix, GL, real norm bounds).

Strictly complements ClosureDotPort02 (SPDBasic, SPDBinary, SPDChord)
with zero duplicate FQN collisions.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero axioms, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.RcCoreP331V1.SpdGrid

open Matrix
open Conjectures.Bsd.RcCoreP331V1.Frames (SPD)

/-- Diagonal exponential SPD matrix exp(diag a). -/
def diagE {n : Type*} [DecidableEq n] (a : n → ℝ) : SPD n :=
  ⟨Matrix.diagonal (fun i => Real.exp (a i)),
    Matrix.PosDef.diagonal fun _ => Real.exp_pos _⟩

/-- Block diagonal embedding GL(n, R) x GL(m, R) -> GL(n + m, R). -/
def glBlock {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Ring R] (g : GL n R) (h : GL m R) : GL (n ⊕ m) R where
  val := Matrix.fromBlocks g.val 0 0 h.val
  inv := Matrix.fromBlocks g⁻¹.val 0 0 h⁻¹.val
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Block upper-triangular unipotent matrix in GL(n + m, R). -/
def upperGL {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Ring R] (X : Matrix n m R) : GL (n ⊕ m) R where
  val := Matrix.fromBlocks 1 X 0 1
  inv := Matrix.fromBlocks 1 (-X) 0 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Block lower-triangular unipotent matrix in GL(n + m, R). -/
def lowerGL {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Ring R] (X : Matrix m n R) : GL (n ⊕ m) R where
  val := Matrix.fromBlocks 1 0 X 1
  inv := Matrix.fromBlocks 1 0 (-X) 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Reindexing equivalence on GL along an index bijection. -/
def glReindex {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Ring R] (e : n ≃ m) : GL n R ≃* GL m R :=
  Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv

/-- Principal submatrix restriction of an SPD form along an injection. -/
def restrict {n m : Type*} (p : SPD n) (e : m ↪ n) : SPD m :=
  ⟨p.mat.submatrix e e, p.posDef.submatrix e.injective⟩

/-- Relabelling of an SPD form along a bijection. -/
def relabel {n m : Type*} (p : SPD n) (e : n ≃ m) : SPD m :=
  restrict p e.symm.toEmbedding

/-- Chosen coordinates together with a nonempty bank disjoint from them. -/
structure Berth (n m : Type*) where
  emb : n ↪ m
  bank : Finset m
  nonempty : bank.Nonempty
  separate : ∀ i : n, emb i ∉ bank

/-- Slot finset occupied by a berth embedding. -/
def Berth.slots {n m : Type*} [Fintype n] [DecidableEq m] (p : Berth n m) : Finset m :=
  Finset.univ.map p.emb

/-- Total support union of slots and reserved bank. -/
def Berth.support {n m : Type*} [Fintype n] [DecidableEq m] (p : Berth n m) : Finset m :=
  p.slots ∪ p.bank

/-- Symmetrized matrix ratio defect tr((q⁻¹ - p⁻¹) * (p - q)). -/
def defect {n : Type*} [Fintype n] [DecidableEq n] (p q : SPD n) : ℝ :=
  ((q.mat⁻¹ - p.mat⁻¹) * (p.mat - q.mat)).trace

/-- Squared Riemannian distance proxy via defect lower bound / chord energy. -/
def chamberEnergy {n : Type*} [Fintype n] [DecidableEq n] (p q : SPD n) : ℝ :=
  defect p q

/-- Pointwise entrywise L-infinity norm on finite real matrices. -/
def matMaxNorm {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) : ℝ :=
  ⨆ p : I × J, |A p.1 p.2|

/-- Frobenius squared norm on finite real matrices. -/
def matFrobSq {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, (A i j) ^ 2

/-- Sweet-spot target 2 (SPD block, berth, and defect geometry). -/
def SpdBlockBerthMetricProp : Prop :=
  (∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (X : Matrix n m ℝ) (g : GL n ℝ) (h : GL m ℝ),
    upperGL X * glBlock g h = glBlock g h * upperGL (g⁻¹.val * X * h.val)) ∧
  (∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (p : Berth n m),
    Disjoint p.slots p.bank ∧ p.support.card = Fintype.card n + p.bank.card) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (p q : SPD n),
    0 ≤ defect p q ∧ (defect p q = 0 ↔ p.mat = q.mat)) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (a b : n → ℝ),
    defect (diagE a) (diagE b) =
      ∑ i : n, (Real.exp (b i - a i) + Real.exp (-(b i - a i)) - 2))

/-- Sweet-spot target 3 (SPD cone order, horospherical bounds, and convexity). -/
def SpdChamberHoroProp : Prop :=
  (∀ (n : Type) [Fintype n] [DecidableEq n] (p q : SPD n),
    chamberEnergy p q =
      (p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ * (p.mat - q.mat)).trace) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (p q : SPD n) (x : n → ℝ),
    (∀ i, x i = 0) ∨ (0 < p.eval x ∧ 0 < q.eval x)) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (p q : SPD n),
    0 ≤ (p.mat * q.mat⁻¹).trace + (q.mat * p.mat⁻¹).trace - 2 * (Fintype.card n : ℝ)) ∧
  (∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (p : SPD n) (e : n ≃ m) (x : m → ℝ),
    (relabel p e).eval x = p.eval (x ∘ e))

/-- Sweet-spot target 6 (Grid matrix/GL norm equivalence and block SPD bounds). -/
def GridMatrixSpdNormProp : Prop :=
  (∀ (I J : Type) [Fintype I] [Fintype J] (A : Matrix I J ℝ),
    0 ≤ matMaxNorm A ∧
    matMaxNorm A ^ 2 ≤ matFrobSq A ∧
    matFrobSq A ≤ (Fintype.card I * Fintype.card J : ℝ) * matMaxNorm A ^ 2) ∧
  (∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (A : Matrix I J ℝ) (B : Matrix J K ℝ),
    matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B) ∧
  (∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (g : GL n ℝ) (h : GL m ℝ),
    (glBlock g h).val.det = g.val.det * h.val.det) ∧
  (∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
      (X : Matrix n m ℝ) (Y : Matrix n m ℝ),
    upperGL (X + Y) = upperGL X * upperGL Y)

end Conjectures.Bsd.RcCoreP331V1.SpdGrid
