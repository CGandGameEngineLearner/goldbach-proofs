import RestrictDVR
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem dvr_under (w : Ramanujan.Place E) :
    IsDiscreteValuationRing (w.val.comap (algebraMap F E)) := by
  let A := w.val.comap (algebraMap F E)
  let : IsPrincipalIdealRing A := principal_under w _
  constructor
  intro hz
  apply proper_under w (F := F)
  apply top_unique
  intro x _
  by_contra hx
  have hn : x ≠ 0 := by rintro rfl; exact hx A.zero_mem
  let y : A := ⟨x⁻¹,(A.mem_or_inv_mem x).resolve_left hx⟩
  have hy : y ≠ 0 := fun h => inv_ne_zero hn (congrArg Subtype.val h)
  have hu : IsUnit y := by
    by_contra hu
    have h : y ∈ IsLocalRing.maximalIdeal A := hu
    rw [hz,Ideal.mem_bot] at h
    exact hy h
  obtain ⟨z,hz'⟩ := hu.exists_right_inv
  have eq : x⁻¹ * z.val = 1 := congrArg Subtype.val hz'
  exact hx ((inv_mul_eq_one₀ hn).mp eq ▸ z.property)

def underPlace (F : Type) [Field F] [Algebra F E] [FiniteDimensional F E]
    (w : Ramanujan.Place E) : Ramanujan.Place F :=
  ⟨w.val.comap (algebraMap F E),dvr_under w⟩

theorem restriction : PlaceRestriction (underPlace F (E := E)) := fun _ => rfl
