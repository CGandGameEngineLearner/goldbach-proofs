import Mathlib
import Conjectures.Bsd.ClosureLowerHorizEndFixV1

noncomputable section

open Conjectures.Bsd.LowerHorizEndFixV1
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.LowerEndpointGaugeFixV2 :
    (Conjectures.Bsd.LowerHorizEndFixV1.EndpointGaugeFixContract) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E gs hneg h
    let F₀ : NF := (⊥ : NF)
    have h0 : gs.isOver F₀ 0 := h.over_zero F₀
    exact hneg F₀ 0 h0
  · intro E
    let gs : GaugeSpec E :=
      { size := fun _ _ _ _ _ => 0
        isOver := fun _ _ => True
        deck := 0
        thetaDeck := fun _ _ _ f => f
        normScale := fun _ => 1
        normScale_pos := fun _ => by norm_num
        wallCost := 0
        wallCost_nonneg := le_rfl
        denom := fun _ => 1
        denom_pos := fun _ => by norm_num }
    refine ⟨gs, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro F; trivial
    · intro F; trivial
    · intro F f g hf hg; trivial
    · intro F f g hf hg; trivial
    · intro F d i b; trivial
    · intro F i; trivial
  · intro hr ha hs hd
    exact ⟨hr, ha, hs, hd⟩
