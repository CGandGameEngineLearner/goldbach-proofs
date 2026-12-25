import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748SelmerRankCertificate
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TameSelmerRow
import Mathlib.Tactic.FinCases

/-! Selected tame rows for the three A060748 record curves, with exact character
checks and kernel bounds. The global descent into these kernels is a separate step. -/

namespace OEIS.A060748

open scoped Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The coefficients of `a + bω`, with `ω² + ω + 1 = 0`. -/
abbrev EisensteinCoordinates := ℤ × ℤ

private def eisensteinCoordinateMul {R : Type*} [Ring R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private def inertPower {p : ℕ} (x : ZMod p × ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => (1, 0)
  | k + 1 => eisensteinCoordinateMul (inertPower x k) x

/-- A tame residue field is specified by a root of the Eisenstein polynomial
at a split prime, or by the quadratic residue algebra at an inert prime. -/
structure RecordTamePlace (n : ℕ) where
  prime : ℕ
  splitRoot : Option ℕ
  uniformizer : Fin n
  totalUnit : EisensteinCoordinates
  totalCharacter : ZMod 3
  generatorCharacter : Fin n → ZMod 3

private def splitReduction (p r : ℕ) (x : EisensteinCoordinates) : ZMod p :=
  (x.1 : ZMod p) + (x.2 : ZMod p) * (r : ZMod p)

private def inertReduction (p : ℕ) (x : EisensteinCoordinates) : ZMod p × ZMod p :=
  (x.1, x.2)

private def hasRecordCharacter (p : ℕ) (r : Option ℕ) (x : EisensteinCoordinates)
    (e : ZMod 3) : Prop :=
  match r with
  | some r => splitReduction p r x ^ ((p - 1) / 3) = (r : ZMod p) ^ e.val
  | none =>
    inertPower (inertReduction p x) ((p * p - 1) / 3) = inertPower (p := p) (0, 1) e.val

private instance (p : ℕ) (r : Option ℕ) (x : EisensteinCoordinates) (e : ZMod 3) :
    Decidable (hasRecordCharacter p r x e) := by
  cases r <;> unfold hasRecordCharacter <;> infer_instance

/-- Exact checks used for a row at a squarefree total coefficient. The
uniformizer must vanish in the selected residue field. The other generators
and the total unit are checked by raising to one third of the group order. -/
def RecordTamePlace.Valid {n : ℕ} (v : RecordTamePlace n) (m : ℤ)
    (g : Fin n → EisensteinCoordinates) : Prop :=
  v.prime.Prime ∧ eisensteinCoordinateMul (g v.uniformizer) v.totalUnit = (m, 0) ∧
  (match v.splitRoot with
  | some r => v.prime % 3 = 1 ∧
      (r : ZMod v.prime) ^ 2 + (r : ZMod v.prime) + 1 = 0 ∧
      splitReduction v.prime r (g v.uniformizer) = 0
  | none => v.prime % 3 = 2 ∧ inertReduction v.prime (g v.uniformizer) = (0, 0)) ∧
  hasRecordCharacter v.prime v.splitRoot v.totalUnit v.totalCharacter ∧
  ∀ j, j ≠ v.uniformizer →
    hasRecordCharacter v.prime v.splitRoot (g j) (v.generatorCharacter j)

private instance {n : ℕ} (v : RecordTamePlace n) (m : ℤ) (g : Fin n → EisensteinCoordinates) :
    Decidable (v.Valid m g) := by
  rcases v with ⟨p, root, i, u, μ, χ⟩
  cases root <;> unfold RecordTamePlace.Valid <;> infer_instance

/-- All selected places have total valuation one. -/
def recordTameMatrix {k n : ℕ} (places : Fin k → RecordTamePlace n) :
    Matrix (Fin k) (Fin n) (ZMod 3) :=
  fun i => tameSelmerRow (places i).uniformizer 1 (places i).totalCharacter
    (places i).generatorCharacter

private theorem recordTameKernel_finrank_le {k n : ℕ} (places : Fin k → RecordTamePlace n)
    (cols : Fin k → Fin n) (B : Matrix (Fin k) (Fin k) (ZMod 3))
    (hB : B * (recordTameMatrix places).submatrix id cols = 1) :
    Module.finrank (ZMod 3) (recordTameMatrix places).mulVecLin.ker ≤ n - k := by
  rw [selmerKernel_finrank, Fintype.card_fin]
  have h := selmerMatrix_rank_ge_of_leftInverseMinor (recordTameMatrix places) id cols B hB
  omega

def record6TameGenerators : Fin 8 → EisensteinCoordinates :=
  ![(0, 1), (1, -1), (9, 1), (8, -1), (-11, -2), (-9, 2), (18, -5), (23, 5)]

def record6TamePlaces : Fin 1 → RecordTamePlace 8 :=
  ![⟨103, some 46, 4, (-865269, 192282), 1, ![1, 2, 1, 2, 0, 1, 1, 2]⟩]

theorem record6TamePlaces_valid (i : Fin 1) :
    (record6TamePlaces i).Valid 9902523 record6TameGenerators := by
  fin_cases i <;> decide +kernel

theorem record6TameKernel_finrank_le :
    Module.finrank (ZMod 3) (recordTameMatrix record6TamePlaces).mulVecLin.ker ≤ 7 := by
  apply recordTameKernel_finrank_le record6TamePlaces ![0] (Matrix.of ![![1]])
  ext i j
  fin_cases i
  fin_cases j
  decide

def record7TameGenerators : Fin 11 → EisensteinCoordinates :=
  ![(0, 1), (1, -1), (3, -1), (4, 1), (-5, -2), (-3, 2), (41, 0),
    (10, -3), (13, 3), (-19, -10), (-9, 10)]

def record7TamePlaces : Fin 3 → RecordTamePlace 11 :=
  ![⟨13, some 3, 2, (352129812, 88032453), 0, ![1, 1, 0, 2, 1, 1, 1, 0, 2, 1, 0]⟩,
    ⟨13, some 9, 3, (264097359, -88032453), 0, ![1, 0, 1, 0, 2, 2, 2, 1, 0, 0, 2]⟩,
    ⟨19, some 7, 4, (-180698193, 120465462), 1, ![0, 2, 2, 0, 0, 0, 1, 0, 2, 2, 2]⟩]

theorem record7TamePlaces_valid (i : Fin 3) :
    (record7TamePlaces i).Valid 1144421889 record7TameGenerators := by
  fin_cases i <;> decide +kernel

theorem record7TameKernel_finrank_le :
    Module.finrank (ZMod 3) (recordTameMatrix record7TamePlaces).mulVecLin.ker ≤ 8 := by
  apply recordTameKernel_finrank_le record7TamePlaces ![0, 1, 2]
    (Matrix.of ![![2, 2, 2], ![2, 1, 1], ![1, 2, 1]])
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, recordTameMatrix,
    tameSelmerRow, div_one]
  fin_cases i <;> fin_cases j <;> decide +kernel

def record8TameGenerators : Fin 14 → EisensteinCoordinates :=
  ![(0, 1), (1, -1), (2, 0), (5, 0), (3, 1), (2, -1), (11, 0), (3, -1),
    (4, 1), (17, 0), (29, 0), (41, 0), (47, 0), (59, 0)]

def record8TamePlaces : Fin 5 → RecordTamePlace 14 :=
  ![⟨2, none, 2, (841600494735, 0), 0, ![1, 2, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0]⟩,
    ⟨5, none, 3, (336640197894, 0), 0, ![2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0]⟩,
    ⟨7, some 4, 4, (480914568420, -240457284210), 0, ![2, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 0, 1, 2]⟩,
    ⟨7, some 2, 5, (721371852630, 240457284210), 0, ![2, 0, 2, 2, 2, 0, 1, 0, 0, 1, 0, 0, 2, 1]⟩,
    ⟨13, some 3, 7, (517907996760, 129476999190), 1, ![1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 2]⟩]

theorem record8TamePlaces_valid (i : Fin 5) :
    (record8TamePlaces i).Valid 1683200989470 record8TameGenerators := by
  fin_cases i <;> decide +kernel

theorem record8TameKernel_finrank_le :
    Module.finrank (ZMod 3) (recordTameMatrix record8TamePlaces).mulVecLin.ker ≤ 9 := by
  apply recordTameKernel_finrank_le record8TamePlaces ![0, 1, 2, 4, 7]
    (Matrix.of ![![2, 0, 2, 0, 1], ![1, 1, 0, 1, 1], ![0, 1, 0, 1, 2],
      ![1, 2, 1, 1, 0], ![2, 0, 1, 1, 0]])
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, recordTameMatrix,
    tameSelmerRow, div_one]
  fin_cases i <;> fin_cases j <;> decide +kernel

end OEIS.A060748

#print axioms OEIS.A060748.record6TamePlaces_valid
#print axioms OEIS.A060748.record7TamePlaces_valid
#print axioms OEIS.A060748.record8TamePlaces_valid
#print axioms OEIS.A060748.record6TameKernel_finrank_le
#print axioms OEIS.A060748.record7TameKernel_finrank_le
#print axioms OEIS.A060748.record8TameKernel_finrank_le
