import Conjectures.TriangleLogSaving.Gr06.Prepare
import Conjectures.TriangleLogSaving.Gr06.Ready

-- Adapted from our GQ05 Supply for paired rows.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

theorem supply (harv : ∃ k : ℝ, 0 < k ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ z w : Var → ℕ, z ∈ grid Var T wheel ∧ w ∈ grid Var T wheel ∧
      let v := sample (model T) z
      let u := sample (model T) w
      H v + S v = H u + S u ∧ D v = D u ∧ S v ≠ S u ∧
      (∀ x ∈ arms v, ∀ y ∈ arms v, (S u-S v) ∣ x-y → x=y) ∧
      ∀ i : Fin 7, k*N ≤ ((pool T z i ∩ pool T w i).card:ℝ) * root N^(if i.val < 4 then 20 else 78)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ m : ℕ, ∃ v v' : V, ∃ U : USet, ∃ t : Picks, Both N m v v' U t ∧ a*N ≤ (m:ℝ)*Real.log N^10 := by
  obtain ⟨a,ha,hh⟩ := selectRows harv
  refine ⟨a,ha,?_⟩
  filter_upwards [hh,atScale.eventually (banExtra a ha),eventually_ge_atTop 1]
    with T hh hb ht hw
  intro N
  obtain ⟨m,v,u,U,t,h,h',hs,hd,hn,hsep,hfar,hb',hz⟩ := hh hw
  have h1 : a*N ≤ ((U 0).card:ℝ) * root N^20 := by rw [h.size]; exact hb'
  rw [power20] at hb'
  have h2 := fun z => @ready T m z ht hw U t
  generalize grid Var T wheel = G at hz h2
  obtain ⟨z,w,hz,hw',rfl,rfl,hu,hp,hr,ho⟩ := hz
  refine ⟨m,_,_,U,t,⟨?_,?_,hs,hd,hn,hsep,hfar,
    hb _ _ h.toRangeData h'.toRangeData hs hd hn 0 _ ho h1⟩,hb'⟩
  · exact h2 z hz h (fun i x hx => (mem_inter.mp (hu i hx)).1)
      (fun i => (mem_inter.mp (hp i)).1) hr
  · refine h2 w hw' h' (fun i x hx => (mem_inter.mp (hu i hx)).2)
      (fun i => (mem_inter.mp (hp i)).2) ?_
    simpa only [arms,hd] using hr

end PairV
