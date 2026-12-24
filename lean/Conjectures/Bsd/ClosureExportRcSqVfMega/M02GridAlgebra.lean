import Mathlib

/-!
Pure zero-command definitions for matrix Frobenius/vector norms, SPD spaces,
permutation clearing, and adelic row-price height models.
Adapted from OAI/NumberTheory/RankCircuits/Grid/{Norm,SPD,Adelic,Permute,GL,Clears,ClearBlock}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.Grid

open Matrix

def vnorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  Real.sqrt (dotProduct x x)

def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobSq A)

def SPD (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  { M : Matrix n n ℝ // M.PosDef }

def spdEval {n : Type*} [Fintype n] [DecidableEq n] (p : SPD n) (x : n → ℝ) : ℝ :=
  dotProduct x (p.val.mulVec x)

def spdDefect {n : Type*} [Fintype n] [DecidableEq n] (p q : SPD n) : ℝ :=
  ((q.val⁻¹ - p.val⁻¹) * (p.val - q.val)).trace

def diagExp {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i => Real.exp (a i))

def flatMat {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n ℝ) (a : n → ℝ) :
    Matrix n n ℝ :=
  g.val.transpose * diagExp a * g.val

def pullMat {n : Type*} [Fintype n] [DecidableEq n] (p : Matrix n n ℝ)
    (g : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ :=
  g.val.transpose * p * g.val

structure SpdMetricModel (n : Type*) [Fintype n] [DecidableEq n] where
  dsq : SPD n → SPD n → ℝ
  chord : SPD n → SPD n → ℝ → SPD n
  flat : Matrix.GeneralLinearGroup n ℝ → (n → ℝ) → SPD n
  flat_val : ∀ g a, (flat g a).val = flatMat g a
  dsq_nonneg : ∀ p q, 0 ≤ dsq p q
  dsq_self : ∀ p, dsq p p = 0
  dsq_symm : ∀ p q, dsq p q = dsq q p
  dsq_flat : ∀ g a b, dsq (flat g a) (flat g b) = ∑ i : n, (b i - a i) ^ 2
  exists_flat : ∀ p q, ∃ (g : Matrix.GeneralLinearGroup n ℝ) (a b : n → ℝ),
    p = flat g a ∧ q = flat g b
  chord_flat : ∀ g a b t,
    chord (flat g a) (flat g b) t = flat g (fun i => (1 - t) * a i + t * b i)

def SpdMetricModel.dist {n : Type*} [Fintype n] [DecidableEq n]
    (M : SpdMetricModel n) (p q : SPD n) : ℝ :=
  Real.sqrt (M.dsq p q)

structure PermMatrixAction (n : Type*) [Fintype n] [DecidableEq n] where
  pm : Equiv.Perm n → Matrix n n ℝ
  pm_apply : ∀ (σ : Equiv.Perm n) (i j : n), pm σ i j = if σ i = j then 1 else 0

structure AdelicHeightModel (K : Type) [Field K] [NumberField K] where
  ht : K → ℝ
  rdLog : ℝ
  adelicCost : ℝ
  rowHt : ∀ {I : Type} [Fintype I] [DecidableEq I], Matrix I I K → ℝ
  isIntegral : ∀ {I : Type} [Fintype I] [DecidableEq I], Matrix I I K → Prop
  house : K → ℝ
  rowPrice : ∀ {I : Type} [Fintype I] [DecidableEq I], Matrix I I K → ℝ
  rdLog_nonneg : 0 ≤ rdLog
  adelicCost_eq : adelicCost = 100 * (1 + Real.log (Module.finrank ℚ K : ℝ)) ^ 2 + rdLog
  ht_nonneg : ∀ x, 0 ≤ ht x
  ht_zero : ht 0 = 0
  ht_one : ht 1 = 0
  ht_neg : ∀ x, ht (-x) = ht x
  ht_inv : ∀ x, ht x⁻¹ = ht x
  ht_mul_le : ∀ x y, ht (x * y) ≤ ht x + ht y
  ht_add_le : ∀ x y, ht (x + y) ≤ ht x + ht y + Real.log 2
  integral_one : ∀ {I : Type} [Fintype I] [DecidableEq I], isIntegral (1 : Matrix I I K)
  integral_scalar : ∀ {I : Type} [Fintype I] [DecidableEq I] {a : K},
    isIntegral (a • (1 : Matrix Unit Unit K)) → isIntegral (a • (1 : Matrix I I K))
  integral_smul : ∀ {I : Type} [Fintype I] [DecidableEq I] {a : K} {A : Matrix I I K},
    isIntegral (a • (1 : Matrix I I K)) → isIntegral A → isIntegral (a • A)
  rowHt_one : ∀ {I : Type} [Fintype I] [DecidableEq I], rowHt (1 : Matrix I I K) = 0
  rowHt_smul : ∀ {I : Type} [Fintype I] [DecidableEq I] (a : K) (A : Matrix I I K),
    rowHt (a • A) ≤ house a + rowHt A
  exists_num_den : ∀ (x : K),
    ∃ (a b : K), b ≠ 0 ∧ isIntegral (a • (1 : Matrix Unit Unit K)) ∧
      isIntegral (b • (1 : Matrix Unit Unit K)) ∧
      b * x = a ∧
      house a ≤ ht x + adelicCost ∧
      house b ≤ ht x + adelicCost
  clear_rowPrice_le : ∀ {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (b : K) (h : ℝ),
    b ≠ 0 → isIntegral (b • (1 : Matrix Unit Unit K)) →
    isIntegral (b • A) → house b ≤ h → rowHt (b • A) ≤ h →
    rowPrice A ≤ h

end Conjectures.Bsd.RcSqVfMega.Grid
