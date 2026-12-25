import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureC07InputThm
import Conjectures.Bsd.ClosureC08OptimizerTheory
import Conjectures.Bsd.ClosureTensorPressureTheory
import Conjectures.Bsd.ClosureC08AlgebraTheory
import Conjectures.Bsd.ClosureC08CoreTheory
import Conjectures.Bsd.ClosureC08SectionTheory
import Conjectures.Bsd.ClosureC08RectangleTheory
import Conjectures.Bsd.ClosureC08StarTheory
import Conjectures.Bsd.ClosureC08PriceTheory
import Conjectures.Bsd.ClosureC08Persistence

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C08/Diagonal/Phase.lean.
   Here we instantiate the providers from the verified library, use the
   rotor law in hengbote's ClosureC08Persistence, and compare the two
   costs directly by neutrality of the ambient tape. -/

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureC08PhasePriceTheory : (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.RadcomC08Spine.PhasePriceTheory) := by
  intro ev
  letI : InputThm := ClosureC07InputThm
  letI : RadcomProviders2.PhaseRF.KernelTheory := ClosureC07KernelTheory
  letI : RadcomMegaC07C08.TensorPressureTheory := ClosureTensorPressureTheory
  letI : RadcomMegaC07C08.AlgebraTheory := ClosureC08AlgebraTheory
  letI : RadcomMegaC07C08.CoreTheory := ClosureC08CoreTheory
  letI : SectionTheory := ClosureC08SectionTheory
  letI : RectangleTheory := ClosureC08RectangleTheory
  letI : RadcomC08Spine.OptimizerTheory := ClosureC08OptimizerTheory
  letI : StarTheory.{0} := ClosureC08StarTheory
  letI : PriceTheory := ClosureC08PriceTheory
  constructor
  intro W _ _ _ S G F R h
  have law : (rotor R).Law := ClosureC08PersistenceAux.rotor_law h.rotation_haar
  have tapes : HasTapes (rotor R) := by
    constructor
    intro w hw
    have ht := InputThm.input h w
    have hp := inv_pos.mpr ht.ρ_pos
    obtain ⟨A, _, _, ha, _, hr, _⟩ := Coh.Scaled.exists_scale (W := W) _ hp
    have amp := (RadcomMegaC07C08.CoreTheory.kernel (rotor R)).amplify ht ha
      (hr.symm ▸ hp)
    refine ⟨_, amp, max_eq_left hw, ?_⟩
    change W.r A * (phaseKernel F w).ρ = 1
    rw [hr, inv_mul_cancel₀ ht.ρ_pos.ne']
  have cost (w : ℝ) {P : Profile G} (hp : P.Lsc) :
      F.h w P = (price (rotor R)).cost w P := by
    rw [← (PriceTheory.spec (rotor R)).cost (InputThm.input h w) hp rfl]
    by_cases hr : W.Reg (F.fam.T w) (F.ker w P) <;>
      simp [PhaseRF.h, PhaseRF.cutCost, Kernel.cost, phaseKernel, hr,
        (h.rf.tape.neutral w).eq]
  have k := RadcomProviders2.PhaseRF.KernelTheory.law h.toValid
  refine ⟨tapes, cost, ?_⟩
  intro P
  constructor
  · intro t
    refine ⟨t.lsc, fun w => ?_⟩
    rw [← cost w t.lsc]
    exact F.h_ne_top.mpr (k.reg_ker t.regular w)
  · intro r
    obtain ⟨w, hw⟩ := exists_gt P.mass
    refine ⟨k.regular_of_ker h.interpolates hw (F.h_ne_top.mp ?_), r.lsc⟩
    rw [cost w r.lsc]
    exact r.finite w
