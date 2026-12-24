import Conjectures.Bsd.ClosureExportRadcomC06Ext9
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-! Private direct regular and charge transport cuts. Original Saturation
1d7db3cb430fc037ee1876d5a7c5fc07fd694953, IntervalIntegral dbe9e03477bff52c370d3d5d9ca3e1a8f4dd1f24.
Accepted C03V2 f11c4f723417491991d28dc6fbfcb95443e6d063 actual lift/PP/charge.
Not degree or saturation transport. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem reg_map_directR498 {W : Coh} {A B : W.C.Ob} {X : W.G.Cut}
    (f : W.C.Arr) (hf : Sheet.Arr.On f A B) (hb : W.Bundle B)
    (hx : W.Reg A X) : W.Reg B ((W.η.arr f).map X) := by
  obtain ⟨U,hU,hEq⟩ := hx.lift
  have hs : U ≤ f.src.full := by rw [hf.src]; exact hU
  have ht : (W.η.arr f).tgt = W.η.ob B := by rw [W.η.tgt_arr,hf.tgt]
  refine ⟨⟨hb,?_⟩,⟨f.map U,?_,?_⟩⟩
  · rw [← ht]
    exact (Sheet.Arr.map_le_im ..).trans (W.η.arr f).im_le_full
  · rw [← hf.tgt]
    exact (Sheet.Arr.map_le_im ..).trans f.im_le_full
  · have hmap : W.η.cut (f.map U) = (W.η.arr f).map (W.η.cut U) :=
      Sheet.Map.PP.map (F:=W.η) f U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hs
    exact hmap.trans (congrArg (fun Z : W.G.Cut => (W.η.arr f).map Z) hEq)

theorem mono_charge_map_R498 {C : Sheet} (q : C.Charge) (f : C.Arr)
    (hm : f.Mono) {U : C.Cut} (hU : U ≤ f.src.full) : q (f.map U) = q U := by
  have e := q.map f hU
  rw [show f.ker = ⊥ from hm, inf_bot_eq, q.zero, add_zero] at e
  exact e
end Dot3Private
