import Conjectures.Bsd.ClosureExportRadcomC06Ext7
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-! Private exact bundle kernel reflection prerequisite from C03/Coh/Basic.lean 64aef80fd8b8af817f2109ae0305151a481b09bf,
accepted Ext7 8eed82431b2f5189a7eb4c40a082999cf2d70476 Arr.map_eq_bot_iff, C03V2 actual PP/bundle.
No epsilon sat validity or saturation existence claimed. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem eta_cut_mono_R499 {W : Coh} {U V : W.C.Cut} (hle : U ≤ V) :
    W.η.cut U ≤ W.η.cut V := by
  have e := Sheet.Map.PP.sup (F:=W.η) U V
  rw [sup_eq_right.mpr hle] at e
  exact le_sup_left.trans_eq e.symm

theorem bundle_le_ker_R499 {W : Coh} {B : W.C.Ob} (hb : W.Bundle B)
    (f : W.C.Arr) (ht : f.tgt = B) {U : W.C.Cut}
    (hu : U ≤ f.src.full) (he : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  have hηu : W.η.cut U ≤ (W.η.arr f).src.full := by
    rw [W.η.src_arr, ← Sheet.Map.PP.full (F:=W.η) f.src (Sheet.Map.Total.all _)]
    exact eta_cut_mono_R499 hu
  apply (Sheet.Arr.map_eq_bot_iff hu).mp
  apply (W.bundle_iff B).mp hb
  · rw [← ht]
    exact Sheet.Arr.map_le_full f U
  · have hmap : W.η.cut (f.map U) = (W.η.arr f).map (W.η.cut U) :=
      Sheet.Map.PP.map (F:=W.η) f U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hu
    exact hmap.trans ((Sheet.Arr.map_eq_bot_iff (f:=W.η.arr f) hηu).mpr he)
end Dot3Private
