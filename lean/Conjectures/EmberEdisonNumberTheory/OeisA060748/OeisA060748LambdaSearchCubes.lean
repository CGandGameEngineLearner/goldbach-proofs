import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748UnitClassCoordinates

/-! The distinct cube values of the 81 Eisenstein residues modulo `λ ^ 6`. -/

namespace OEIS.A060748

/-- All 81 coordinate pairs used in a λ-local congruence. -/
def eisensteinResiduesNine : List EisensteinModNine :=
  (List.finRange 9).flatMap fun a => (List.finRange 9).map fun b => (a, b)

theorem mem_eisensteinResiduesNine (p : EisensteinModNine) :
    p ∈ eisensteinResiduesNine := by
  simp [eisensteinResiduesNine]

def eisensteinCoordCube (x : ℤ × ℤ) : ℤ × ℤ :=
  eisensteinCoordMul (eisensteinCoordMul x x) x

/-- Since `λ ^ 6` is associated to 27, both integer coordinates can be
reduced modulo 27 before checking a normalized chart. -/
def eisensteinReduceTwentySeven (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 % 27, p.2 % 27)

/-- The cube values relevant to the finite chart tests. -/
def lambdaSearchCubes : List (ℤ × ℤ) :=
  (eisensteinResiduesNine.map fun p =>
    eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine p))).eraseDups

theorem mem_lambdaSearchCubes (a : ℤ × ℤ) :
    a ∈ lambdaSearchCubes ↔ ∃ p : EisensteinModNine,
      eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine p)) = a := by
  simp [lambdaSearchCubes, mem_eisensteinResiduesNine]

theorem length_lambdaSearchCubes : lambdaSearchCubes.length = 21 := by decide

end OEIS.A060748

#print axioms OEIS.A060748.mem_lambdaSearchCubes
#print axioms OEIS.A060748.length_lambdaSearchCubes
