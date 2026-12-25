import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaDivision
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaSearchCubes

/-! Coordinate search using the distinct cubes modulo 27. -/

namespace OEIS.A060748

def eisensteinSearchAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

def eisensteinUniformizerPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => eisensteinCoordMul (eisensteinUniformizerPow n) (1, -1)

/-- Decides divisibility by an iterated power of the Eisenstein prime. -/
def eisensteinSearchDivisible (n : ℕ) (p : ℤ × ℤ) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
    match divideLambda p with
    | none => false
    | some q => eisensteinSearchDivisible n q

def lambdaCubicChartFast (a b c : ℤ × ℤ) (d : ℕ) : Bool :=
  let c' := eisensteinCoordMul (eisensteinUniformizerPow d) c
  lambdaSearchCubes.any fun u =>
    lambdaSearchCubes.any fun v =>
      eisensteinSearchDivisible (d + 4) (eisensteinSearchAdd (eisensteinSearchAdd (eisensteinCoordMul a u)
        (eisensteinCoordMul b v)) c')

/-- Test the three charts using 21 choices for each of the two cube values. -/
def lambdaCubicSolubleFast (r s : Fin 3) (b c : ℤ × ℤ) : Bool :=
  let b' := eisensteinCoordMul (eisensteinUniformizerPow r.val) b
  let c' := eisensteinCoordMul (eisensteinUniformizerPow s.val) c
  lambdaCubicChartFast b' c' (1, 0) 0 || (lambdaCubicChartFast (1, 0) c' b r.val || lambdaCubicChartFast (1, 0) b' c s.val)

/-- A decision for the 81 class representatives using the smaller search. -/
def lambdaClassCubicSolubleFast (m b : LambdaClass) : Bool :=
  let c := lambdaClassSub m b
  lambdaCubicSolubleFast b.1 c.1
    (eisensteinLiftNine (lambdaUnitRep b.2)) (eisensteinLiftNine (lambdaUnitRep c.2))

end OEIS.A060748
