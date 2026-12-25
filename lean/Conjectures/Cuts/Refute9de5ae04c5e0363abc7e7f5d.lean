import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1
import Conjectures.Bsd.ClosureP03TowerExistence

open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.MegaC14C15

noncomputable def endpointGs0 (E : Curve) : GaugeSpec E where
  size := fun {_} _ _ _ {_} _ => 0
  isOver := fun _ _ => False
  deck := fun _ _ => 0
  thetaDeck := fun _ _ _ f => f
  normScale := fun _ => 1
  normScale_pos := fun _ => Nat.one_pos
  wallCost := 0
  wallCost_nonneg := le_refl 0
  denom := fun _ => 1
  denom_pos := fun _ => Nat.one_pos

theorem refuteAux9de5 (hx : Conjectures.Bsd.SeedEcTower.Tower.Existence) :
    ¬ (Conjectures.Bsd.LowerWaveBV1.EndpointSplitDescentBundle) := by
  intro h
  obtain ⟨T, -, hL, hLv, ⟨hB⟩⟩ := hx.exists_tower Conjectures.Bsd.SeedEC.Curve.aux
  letI := hL
  letI := hLv
  letI := hB
  let bm : BaseMultSpec T := ⟨fun _ _ _ => 0, fun _ _ _ => Submodule.zero_mem _⟩
  obtain ⟨C, ⟨p⟩⟩ := h.axisPatch.axis T (endpointGs0 T.E) bm (a := 1) Nat.one_pos
  obtain ⟨F, hF⟩ := (p.good true).isOver
  obtain ⟨n, hn, hD⟩ := hF
  exact hD n hn dvd_rfl

theorem Conjectures.Cuts.Refute9de5ae04c5e0363abc7e7f5d : ¬ (Conjectures.Bsd.LowerWaveBV1.EndpointSplitDescentBundle) :=
  refuteAux9de5 Conjectures.Bsd.ClosureP03TowerExistence
