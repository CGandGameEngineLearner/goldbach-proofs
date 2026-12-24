import Conjectures.Bsd.ClosureP15RKernelBalanced
/-! Zero RF diagram laws, actual Slot/Ops/Plus source 8743513731d0af5de56b3d68e56bd6378e8c060d. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open ClosureP15RKernelBalancedAux

private theorem arrowsIntoZeroEqR518 {C : Sheet} {f g : C.Arr}
    (hs : f.src = g.src) (hf : f.tgt = 0) (hg : g.tgt = 0) : f = g := by
  refine Arr.ext hs (hf.trans hg.symm) fun x => ?_
  have a := f.apply_mem x
  have b := g.apply_mem x
  rw [hf,Ob.full_zero] at a
  rw [hg,Ob.full_zero] at b
  exact ((memBot _).mp a).trans ((memBot _).mp b).symm

private theorem radialLawsZeroR518 (C : Sheet) (P : GoodSet) :
    (0 : C.Radial).RadialLaws P := by
  refine ⟨Table.valid_zero, ?_, ?_, ?_, ?_⟩
  · intro p u v h
    exact arrowsIntoZeroEqR518 rfl rfl rfl
  · intro p hp u
    rfl
  · intro p u v w hu hv
    exact arrowsIntoZeroEqR518 rfl rfl rfl
  · intro p q u v v' w h
    exact arrowsIntoZeroEqR518 rfl rfl rfl

theorem rfLawsZeroR518 (C : Sheet) (P : GoodSet) : (0 : C.RF).RFLaws P := by
  refine ⟨radialLawsZeroR518 C P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    exact radialLawsZeroR518 C P
  · intro B
    refine ⟨fun i => ⟨rfl,rfl⟩, ?_⟩
    intro e
    exact arrowsIntoZeroEqR518 rfl rfl rfl
  · intro B A
    refine ⟨fun i => ⟨rfl,rfl⟩, ?_⟩
    intro e
    exact arrowsIntoZeroEqR518 rfl rfl rfl
  · intro B A h w
    exact arrowsIntoZeroEqR518 rfl rfl rfl
  · intro B w
    rfl
  · intro B A D ha hd w
    exact arrowsIntoZeroEqR518 rfl rfl rfl
  · intro B A ha w
    exact arrowsIntoZeroEqR518 rfl rfl rfl
end Dot3Private
