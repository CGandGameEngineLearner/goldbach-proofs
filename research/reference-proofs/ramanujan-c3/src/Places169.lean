import Center169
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

structure TwoPlaces (K : Subgroup B) where
  V : Type
  [add : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  π : B →* End ℂ V
  ρ : G →* End ℂ V
  smooth : ∀ x, IsOpen {b : B | π b x = x}
  unit : IsUnitaryAction π
  unitAux : IsUnitaryAction ρ
  cross : ∀ g b, Commute (ρ g) (π b)
  central : ∀ z : A.Z, ∀ x, ρ z.val x = (A.χ z : ℂ) • x
  op : IsOpen (K : Set B)
  cmp : IsCompact (K : Set B)
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  ν : Measure G
  [haar : ν.IsHaarMeasure]
  [inv : ν.IsInvInvariant]
  [finite : FiniteDimensional ℂ (fixed π K ρ A.K)]

attribute [local instance] TwoPlaces.add TwoPlaces.ip
namespace TwoPlaces
variable {A} (C : A.TwoPlaces K)
abbrev level := fixed C.π K C.ρ A.K

def bernstein (T : BernsteinOperator B) : End ℂ C.level :=
  restrictOp C.π K C.smooth C.ρ A.K C.cross T

def spherical (b : A.bi) : End ℂ C.level :=
  (A.globalMap C.ρ b).restrict (by
    intro x hx
    constructor
    · intro k hk
      have he := A.global_commute C.ρ b (C.π k) (fun g => (C.cross g k).symm)
      rw [← mul_apply_eq_comp,he.eq,mul_apply_eq_comp,hx.1 k hk]
    · exact A.global_fixed C.ρ b x hx.2)

theorem mixed (T : BernsteinOperator B) (b : A.bi) : Commute (C.bernstein T) (C.spherical b) := by
  have e := A.global_commute C.ρ b (act C.π C.smooth T)
    (fun g => (natural C.π C.smooth T _ (C.cross g)).symm)
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun e.eq x.val)
#print axioms mixed
