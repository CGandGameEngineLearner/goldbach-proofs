import Places169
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

open CompactLevel
variable [TopologicalSpace G] {B : Type} [Group B] [TopologicalSpace B] {K : Subgroup B}

attribute [local instance] TwoPlaces.add TwoPlaces.ip
namespace TwoPlaces
variable {A} (C : A.TwoPlaces K)

theorem central_level : A.CentralLevel C.spherical := by
  intro z
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((A.central_read C.ρ x.val x.property.2 z).trans (C.central z x.val))

theorem unitary_level : A.UnitaryLevel C.spherical := by
  refine ⟨C.meas,C.borel,C.ν,C.haar,C.inv,C.V,C.add,C.ip,C.ρ,C.level.subtype,
    C.unitAux,fun x y => rfl,fun x => x.property.2,?_⟩
  exact fun b x => A.global_read C.ρ b x.val

theorem commute (T S : BernsteinOperator B) : Commute (C.bernstein T) (C.bernstein S) :=
  central_comm C.π K C.smooth C.ρ A.K C.cross T S

attribute [local instance] TwoPlaces.finite
variable [IsTopologicalGroup B]

theorem commute_star (T S : BernsteinOperator B) :
    Commute (star (C.bernstein T)) (C.bernstein S) :=
  star_comm C.π K C.smooth C.ρ A.K C.cross C.op C.cmp C.unit T S
#print axioms central_level
#print axioms unitary_level
#print axioms commute_star
