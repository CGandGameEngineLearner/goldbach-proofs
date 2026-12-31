
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Euler

/-! # Cohomology commutes with invariants
In a fixed degree use the differential with codomain restricted to cocycles.
No finite-dimensionality condition is imposed on the cochains.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module
variable {G k A Z : Type*} [Group G] [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup Z] [Module k Z]
  {source : Representation k G A} {cycles : Representation k G Z}

def fixedMap (d : IntertwiningMap source cycles) :
    invariants source →ₗ[k] invariants cycles :=
  d.toLinearMap.restrict (fun x hx g => by
    change cycles g (d x) = d x
    rw [← IntertwiningMap.isIntertwining, (mem_invariants source _).mp hx g])

def toBoundaries (d : IntertwiningMap source cycles) :
    IntertwiningMap source d.range.toRepresentation where
  toLinearMap := d.toLinearMap.rangeRestrict
  isIntertwining' g := LinearMap.ext fun x =>
    Subtype.ext (IntertwiningMap.isIntertwining source cycles d g x)

def classMap (B : Subrepresentation cycles) :
    IntertwiningMap cycles B.quotient where
  toLinearMap := B.toSubmodule.mkQ
  isIntertwining' _ := LinearMap.ext fun _ => rfl

variable [Fintype G] [CharZero k]

theorem fixed_surjective (d : IntertwiningMap source cycles)
    (h : Function.Surjective d) : Function.Surjective (fixedMap d) := by
  intro z
  obtain ⟨x, hx, e⟩ := lift_fixed source cycles d h z.val z.property
  exact ⟨⟨x,hx⟩, Subtype.ext e⟩

theorem fixed_exact (d : IntertwiningMap source cycles) :
    LinearMap.range (fixedMap d) = LinearMap.ker (fixedMap (classMap d.range)) := by
  ext z
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change (∃ x, fixedMap d x = z) ↔ Submodule.Quotient.mk z.val = (0 : Z ⧸ d.range.toSubmodule)
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  intro hz
  have hsur : Function.Surjective (toBoundaries d) := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let b : invariants d.range.toRepresentation :=
    ⟨⟨z.val, hz⟩, fun g => Subtype.ext ((mem_invariants cycles _).mp z.property g)⟩
  obtain ⟨x, hx⟩ := fixed_surjective _ hsur b
  exact ⟨x, Subtype.ext (congrArg (fun a => a.val.val) hx)⟩

def invariantCohomology (d : IntertwiningMap source cycles) :
    (invariants cycles ⧸ LinearMap.range (fixedMap d)) ≃ₗ[k] invariants d.range.quotient :=
  (Submodule.quotEquivOfEq _ _ (fixed_exact d)).trans
    (LinearMap.quotKerEquivOfSurjective _ (fixed_surjective (classMap d.range)
      d.range.toSubmodule.mkQ_surjective))

theorem cocycle_trace (d : IntertwiningMap source cycles)
    [FiniteDimensional k (Z ⧸ d.range.toSubmodule)] :
    (finrank k (invariants cycles ⧸ LinearMap.range (fixedMap d)) : k) =
      mean d.range.quotient.character := by
  rw [(invariantCohomology d).finrank_eq]
  exact (average d.range.quotient).symm

end LanglandsGaloisGeo.GOSDrinfeld
