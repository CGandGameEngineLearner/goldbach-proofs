import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748UnitClassCoordinates

/-! Rows for the λ-local test in lexicographic order of the class of `m`. -/

namespace OEIS.A060748

/-- Dot product in the four class coordinates, with arithmetic modulo three. -/
def lambdaClassDot (d e : LambdaClass) : Fin 3 :=
  d.1 * e.1 + d.2.1 * e.2.1 + d.2.2.1 * e.2.2.1 + d.2.2.2 * e.2.2.2

def lambdaClasses : List LambdaClass :=
  (List.finRange 3).flatMap fun i => lambdaUnitClasses.map fun d => (i, d)

theorem mem_lambdaClasses (d : LambdaClass) : d ∈ lambdaClasses := by
  rcases d with ⟨i, j, k, l⟩
  simp [lambdaClasses, lambdaUnitClasses]

def lambdaClassIndex (d : LambdaClass) : Fin 81 :=
  ⟨27 * d.1.val + 9 * d.2.1.val + 3 * d.2.2.1.val + d.2.2.2.val, by omega⟩

/-- Each pair contains two rows whose common kernel is tested against the
locally soluble classes. -/
def lambdaAnnihilatorRows : Vector (LambdaClass × LambdaClass) 81 :=
  #v[
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 1, 1, 0), (1, 0, 0, 0)),
    ((0, 1, 2, 2), (1, 0, 0, 0)),
    ((0, 1, 0, 1), (1, 0, 0, 0)),
    ((0, 0, 1, 2), (1, 0, 0, 0)),
    ((0, 0, 1, 0), (0, 1, 0, 2)),
    ((0, 1, 0, 0), (1, 0, 2, 2)),
    ((0, 1, 2, 0), (1, 0, 0, 1)),
    ((0, 1, 0, 2), (1, 0, 2, 1)),
    ((0, 0, 1, 2), (1, 0, 0, 2)),
    ((0, 1, 0, 0), (1, 0, 1, 2)),
    ((0, 1, 0, 1), (1, 0, 1, 0)),
    ((0, 1, 0, 0), (1, 0, 0, 2)),
    ((0, 1, 1, 2), (1, 0, 2, 2)),
    ((0, 0, 0, 1), (0, 0, 1, 0)),
    ((0, 1, 1, 2), (1, 0, 1, 2)),
    ((0, 1, 1, 1), (1, 0, 2, 1)),
    ((0, 0, 0, 1), (1, 2, 0, 0)),
    ((0, 1, 2, 0), (1, 0, 1, 1)),
    ((0, 1, 0, 1), (1, 0, 2, 0)),
    ((0, 1, 1, 1), (1, 0, 1, 1)),
    ((0, 1, 2, 1), (1, 0, 0, 2)),
    ((0, 1, 2, 2), (1, 0, 1, 0)),
    ((0, 0, 1, 1), (1, 1, 0, 1)),
    ((0, 0, 1, 0), (0, 1, 0, 1)),
    ((0, 1, 0, 2), (1, 0, 0, 1)),
    ((0, 0, 0, 1), (1, 2, 1, 0)),
    ((0, 1, 2, 2), (1, 0, 2, 0)),
    ((0, 0, 1, 1), (1, 1, 0, 0)),
    ((0, 1, 2, 1), (1, 0, 1, 2)),
    ((0, 1, 2, 0), (1, 0, 2, 1)),
    ((0, 0, 1, 2), (1, 0, 0, 1)),
    ((0, 0, 1, 0), (0, 1, 0, 0)),
    ((0, 0, 1, 0), (0, 1, 0, 0)),
    ((0, 0, 1, 0), (0, 1, 0, 0)),
    ((0, 1, 0, 2), (1, 0, 1, 1)),
    ((0, 1, 2, 1), (1, 0, 2, 2)),
    ((0, 0, 1, 1), (1, 1, 0, 2)),
    ((0, 0, 0, 1), (1, 2, 2, 0)),
    ((0, 1, 1, 1), (1, 0, 0, 1)),
    ((0, 1, 1, 2), (1, 0, 0, 2)),
    ((0, 0, 1, 1), (1, 1, 0, 2)),
    ((0, 1, 0, 2), (1, 0, 1, 1)),
    ((0, 1, 2, 1), (1, 0, 2, 2)),
    ((0, 0, 0, 1), (1, 2, 2, 0)),
    ((0, 1, 1, 1), (1, 0, 0, 1)),
    ((0, 1, 1, 2), (1, 0, 0, 2)),
    ((0, 1, 1, 0), (1, 0, 2, 0)),
    ((0, 1, 1, 0), (1, 0, 2, 0)),
    ((0, 1, 1, 0), (1, 0, 2, 0)),
    ((0, 0, 0, 1), (1, 2, 2, 0)),
    ((0, 1, 1, 1), (1, 0, 0, 1)),
    ((0, 1, 1, 2), (1, 0, 0, 2)),
    ((0, 1, 1, 0), (1, 0, 1, 0)),
    ((0, 1, 1, 0), (1, 0, 1, 0)),
    ((0, 1, 1, 0), (1, 0, 1, 0)),
    ((0, 1, 2, 1), (1, 0, 2, 2)),
    ((0, 0, 1, 1), (1, 1, 0, 2)),
    ((0, 1, 0, 2), (1, 0, 1, 1))
  ]

def lambdaAnnihilator (m : LambdaClass) : LambdaClass × LambdaClass :=
  lambdaAnnihilatorRows.get (lambdaClassIndex m)

def lambdaAnnihilatorTest (m b : LambdaClass) : Bool :=
  let (u, v) := lambdaAnnihilator m
  lambdaClassDot u b == 0 && lambdaClassDot v b == 0

set_option maxHeartbeats 2000000 in
/-- The common kernel of the two rows for each class has nine elements. -/
theorem lambdaAnnihilatorTest_count (m : LambdaClass) :
    (lambdaClasses.filter (lambdaAnnihilatorTest m)).length = 9 := by
  revert m
  decide

end OEIS.A060748

#print axioms OEIS.A060748.lambdaAnnihilatorTest_count
