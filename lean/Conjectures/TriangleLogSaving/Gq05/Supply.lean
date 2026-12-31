import Conjectures.TriangleLogSaving.Gq05.Prepare
import Conjectures.TriangleLogSaving.Gq05.Ready

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace VertexQ

open scoped Topology

open Crown
open EngineQ

theorem supply : ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ m : ℕ, ∃ v : V, ∃ U : USet, ∃ t : Picks, Ready N m v U t ∧ a*N ≤ (m:ℝ)*Real.log N^7 := by
  obtain ⟨a,ha,hh⟩ := selectRows
  refine ⟨a,ha,?_⟩
  filter_upwards [hh,atScale.eventually (banExtra a ha),eventually_ge_atTop 1]
    with T hh hb ht hw
  intro N
  obtain ⟨m,v,U,t,h,hb',hz⟩ := hh hw
  have h1 : a*N ≤ ((U 0).card:ℝ) * root N^14 := by rw [h.size]; exact hb'
  rw [power14] at hb'
  have h2 := fun z => @ready T m z ht hw U t
  generalize grid Var T wheel = G at hz h2
  obtain ⟨z,hz,rfl,h3,h4,h5,h6⟩ := hz
  exact ⟨m,_,U,t,h2 z hz h h3 h4 h5 (hb _ h.toRangeData 0 _ h6 h1),hb'⟩

end VertexQ
