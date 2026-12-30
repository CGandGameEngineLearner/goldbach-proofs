import Highest166
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable {W : Type} [Group W] (P : WeylAction r W)

namespace Chamber
variable {A P}

variable [Fintype W] (C : A.Chamber P)
theorem average_move (v : Lattice C.m) (w : W) :
    P.total (C.pair (C.move w v)) = P.total (C.pair v) := by
  funext x
  change (∑ u, C.pair (C.move w v) (P.act u x)) = ∑ u, C.pair v (P.act u x)
  simp only [C.action,← P.mul]
  exact Equiv.sum_comp (Equiv.mulLeft w) (fun u => C.pair v (P.act u x))

theorem average_rep (a : Lattice r) (z : A.Z) :
    P.total (C.pair (C.rep a z)) = (A.χ z : ℂ) • P.orbitSum a := by
  have h : C.pair (C.lift a z) = (A.χ z : ℂ) • powerFn a := funext (C.restrict a z)
  rw [rep,C.average_move,h,map_smul, WeylAction.orbitSum]

theorem orbit_of_rep (a b : Lattice r) (z : A.Z) (he : C.rep b z = C.rep a 1) :
    (A.χ z : ℂ) • P.orbitSum b = P.orbitSum a := by
  rw [← C.average_rep,he,C.average_rep,map_one,Units.val_one,one_smul]
#print axioms orbit_of_rep
