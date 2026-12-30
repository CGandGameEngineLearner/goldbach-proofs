import WeightConsequence166
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace Resolution
variable [FiniteDimensional ℂ E]

def part (B : End ℂ E) (b : Bool) : End ℂ E :=
  if b then imaginaryPart B else realPart B

theorem symmetric (B : End ℂ E) (b : Bool) : (part B b).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
  cases b
  · exact (realPart B).property
  · exact (imaginaryPart B).property

theorem commute_part {B C : End ℂ E} (h : Commute B C) (hs : Commute (star B) C)
    (b : Bool) : Commute (part B b) C := by
  cases b
  · change Commute (realPart B : End ℂ E) C
    rw [realPart_apply_coe]
    exact (h.add_left hs).smul_left _
  · change Commute (imaginaryPart B : End ℂ E) C
    rw [imaginaryPart_apply_coe]
    exact ((h.sub_left hs).smul_left _).smul_left _

def splitOp (T : I → End ℂ E) (a : I × Bool) := part (T a.1) a.2

theorem commute_both {T : I → End ℂ E} (h : ∀ i j, Commute (T i) (T j))
    (hs : ∀ i j, Commute (star (T i)) (T j)) (a b : I × Bool) :
    Commute (splitOp T a) (splitOp T b) := by
  apply commute_part
  · exact (commute_part (h _ _) (hs _ _) _).symm
  · exact (commute_part (hs _ _).symm (h _ _).star_star _).symm

#print axioms symmetric
#print axioms commute_both
