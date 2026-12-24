import Conjectures.Bsd.ClosureP15RRightNeutral

/-! Private saturated edge stability cut from C03/Coh/Saturation.lean 1d7db3cb430fc037ee1876d5a7c5fc07fd694953.
Actual sat_spec ClosureP02DomChargeSpec 9cf10e5e4bc74872bf1ccf8aa5b58f05ea5183a9,
RNeutral.below_sat 3816d76ac40d7c3dd575b2b12c6393385d59881b.
Full3 definitions transitive only, no vacuous Full3 theorem or BookKeep. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open Sheet.Map.Total

theorem mapSaturatedCutLeR500 {W : Coh} [W.Here]
    {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.C.Arr}
    (hx : W.Reg A X) (hy : W.Reg B Y) (hf : f.On A B)
    (h : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y := by
  obtain ⟨sx,ex⟩ := ClosureP02DomChargeSpecAux.sat_spec hx
  have hu : W.sat A X ≤ f.src.full := by
    rw [hf.src]
    exact sx.le
  have hv : f.map (W.sat A X) ≤ B.full := by
    rw [← hf.tgt]
    exact f.map_le_full _
  apply RNeutral.below_sat hy hv
  rw [W.η.cut_map f (W.sat A X) (all _) (all _) hu, ex]
  exact h

theorem saturatedFamilyIsCutR500 {W : Coh} [W.Here]
    {F : W.C.RF} (hf : F.Valid) (V : SlotV → W.G.Cut)
    (hr : ∀ i, W.Reg (F.obj i) (V i))
    (hs : ∀ e, (W.η.arr (F.arr e)).map (V (rfNet.src e)) ≤
      V (rfNet.tgt e)) :
    F.IsCut (fun i => W.sat (F.obj i) (V i)) := by
  refine ⟨fun i => (ClosureP02DomChargeSpecAux.sat_spec (hr i)).1.le, ?_⟩
  intro e
  exact mapSaturatedCutLeR500 (hr _) (hr _) (hf e) (hs e)
end Dot3Private
