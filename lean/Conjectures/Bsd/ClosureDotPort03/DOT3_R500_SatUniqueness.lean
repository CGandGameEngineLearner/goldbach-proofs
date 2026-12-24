import Conjectures.Bsd.ClosureDotPort03.DOT3_R499_BundleKernel
import Conjectures.Bsd.ClosureP15RRightNeutral

/-! Private saturated uniqueness using actual quotient and kernel reflection.
Original C03/Coh/Saturation.lean 1d7db3cb430fc037ee1876d5a7c5fc07fd694953.
Actual accepted ClosureP02DomChargeSpecAux.sat_spec 9cf10e5e4bc74872bf1ccf8aa5b58f05ea5183a9
already proves existence for Reg. No reproof or epsilon validity assumed. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem proj_src_R500 {C : Sheet} [C.Coker] (A : C.Ob) (U : C.Cut) : (A.proj U).src = A := by
  unfold Sheet.Ob.proj
  exact Sheet.Coker.proj_src ..

theorem proj_ker_R500 {C : Sheet} [C.Coker] (A : C.Ob) (U : C.Cut)
    (u : U ≤ A.full) : (A.proj U).ker = U := by
  unfold Sheet.Ob.proj
  rw [Sheet.Coker.proj_ker, inf_eq_left.mpr u]

theorem eta_ker_R500 (W : Coh) (f : W.C.Arr) : W.η.cut f.ker = (W.η.arr f).ker :=
  ClosureP02DomChargeSpecAux.cut_ker W.η f

theorem saturated_le_iff_R500 {W : Coh} {A : W.C.Ob} {U V : W.C.Cut}
    (h : W.Saturated A U) (v : V ≤ A.full) : V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨eta_cut_mono_R499, fun e => ?_⟩
  have v' : V ≤ (A.proj U).src.full := by rw [proj_src_R500 A U]; exact v
  have e' : W.η.cut V ≤ (W.η.arr (A.proj U)).ker := by
    rw [← eta_ker_R500 W (A.proj U), proj_ker_R500 A U h.le]
    exact e
  have z := bundle_le_ker_R499 h.bundle (A.proj U) rfl v' e'
  rwa [proj_ker_R500 A U h.le] at z

theorem saturated_eq_R500 {W : Coh} {A : W.C.Ob} {U V : W.C.Cut}
    (h : W.Saturated A U) (k : W.Saturated A V) (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((saturated_le_iff_R500 k h.le).mpr e.le)
    ((saturated_le_iff_R500 h k.le).mpr e.ge)

theorem sat_eq_for_reg_R500 {W : Coh} {A : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut}
    (r : W.Reg A X) (h : W.Saturated A U) (e : W.η.cut U = X) : W.sat A X = U := by
  obtain ⟨k,l⟩ := ClosureP02DomChargeSpecAux.sat_spec r
  exact saturated_eq_R500 k h (l.trans e.symm)
theorem sat_map_epi_mono_R500 {W : Coh} {A B : W.C.Ob} {X : W.G.Cut}
    (f : W.C.Arr) (hf : Sheet.Arr.On f A B) (ep : f.Epi)
    (monoη : (W.η.arr f).Mono) (hx : W.Reg A X)
    (hy : W.Reg B ((W.η.arr f).map X)) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) := by
  obtain ⟨hs,es⟩ := ClosureP02DomChargeSpecAux.sat_spec hx
  obtain ⟨ht,et⟩ := ClosureP02DomChargeSpecAux.sat_spec hy
  have us : W.sat A X ≤ f.src.full := by rw [hf.src]; exact hs.le
  have vt : W.sat B ((W.η.arr f).map X) ≤ f.tgt.full := by rw [hf.tgt]; exact ht.le
  have xsrc : X ≤ (W.η.arr f).src.full := by rw [W.η.src_arr,hf.src]; exact hx.le
  have one : f.map (W.sat A X) ≤ W.sat B ((W.η.arr f).map X) := by
    apply RNeutral.below_sat hy
    · rw [← hf.tgt]; exact Sheet.Arr.map_le_full ..
    · have hm : W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map (W.η.cut (W.sat A X)) :=
        Sheet.Map.PP.map (F:=W.η) f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) us
      exact (hm.trans (congrArg (fun Z : W.G.Cut => (W.η.arr f).map Z) es)).le
  have two : f.comap (W.sat B ((W.η.arr f).map X)) ≤ W.sat A X := by
    apply RNeutral.below_sat hx
    · rw [← hf.src]; exact Sheet.Arr.comap_le_full ..
    · have hm : W.η.cut (f.comap (W.sat B ((W.η.arr f).map X))) =
          (W.η.arr f).comap (W.η.cut (W.sat B ((W.η.arr f).map X))) :=
        Sheet.Map.PP.comap (F:=W.η) f _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) vt
      exact (hm.trans ((congrArg (fun Z : W.G.Cut => (W.η.arr f).comap Z) et).trans
        (Sheet.Arr.Mono.comap_map monoη xsrc))).le
  have two' := Sheet.Arr.map_mono f two
  rw [Sheet.Arr.Epi.map_comap ep vt] at two'
  exact le_antisymm two' one
end Dot3Private
