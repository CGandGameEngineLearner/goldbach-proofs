import Conjectures.TriangleLogSaving.On05.Numbers
import Conjectures.TriangleLogSaving.On05.Selection
import Conjectures.TriangleLogSaving.On05.Transfer
import Conjectures.TriangleLogSaving.Of04.Geometry
import Conjectures.TriangleLogSaving.Of04.Limits

namespace ON05
open Finset OA07Frame OF02Frame OF04 OF05
open scoped Classical

noncomputable def sizes (t : Bool) :=
  (cutsS.powerset.filter fun V => ∀ H ∈ V.powersetCard 2, works t H).image Finset.card

theorem greatest (t : Bool) :
    IsGreatest (↑(sizes t) : Set ℕ) (freeCount t + 19) := by
  have candidate {x} (hx : x ∈ pool t) : x ∈ candidates t := List.mem_toFinset.mp hx
  have inj : Set.InjOn pairSet (↑(pool t) : Set Edge) :=
    fun _ hx _ hy => edge_inj (basic (candidate hx)) (basic (candidate hy))
  refine transfer (pool t) cutsS pairSet (works t) (agrees t) (freeCount t + 19)
    (by omega) inj (fun _ hx => (one (candidate hx)).1) ?_ ?_
    (lower t (interpret t (scan_ok t)).1 (extras_ok t)) (upper t (scan_ok t))
  · intro u hu v hv ne good
    obtain ⟨x,hx,eq⟩ := from_cut (must_one hu hv ne good)
    exact ⟨x,List.mem_toFinset.mpr hx,eq⟩
  · intro x hx y hy ne
    have sep : pairSet x ≠ pairSet y := fun h => ne (inj hx hy h)
    exact ⟨sufficient (candidate hx) (candidate hy) sep,
      necessary (candidate hx) (candidate hy) sep⟩

end ON05
