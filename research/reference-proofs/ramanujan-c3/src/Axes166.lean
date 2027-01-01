import Triangular166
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
variable {A P} {C : A.Chamber P}

theorem axis_value (x : SatTorus r) (i : Fin r) : monomial x (axis164 i) = coords x i := by
  unfold monomial
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [axis164,Pi.basisFun_apply,coords]
  · intro j _ hj
    simp [axis164,Pi.basisFun_apply,hj]

theorem coordinate (w : W) (i : Fin r) (a : Lattice r) (z : A.Z)
    (he : C.move w (C.lift (axis164 i) 1) = C.lift a z) :
    (fun x => coords (P.act w x) i) = (A.χ z : ℂ) • powerFn a := by
  funext x
  have h := C.action w (C.lift (axis164 i) 1) x
  rw [he,C.restrict,C.restrict,map_one,Units.val_one,one_mul,axis_value] at h
  exact h.symm

variable {d : ℕ} (C : A.Chamber P) (p : Lattice r →ₗ[ℤ] Lattice d)
structure QuotientAction where
  mat : W → Lattice r →ₗ[ℤ] Lattice r
  lift : ∀ w a, ∃ z, C.move w (C.lift a 1) = C.lift (mat w a) z
  faithful : ∀ w, p.comp (mat w) = p → w = 1
#print axioms coordinate
