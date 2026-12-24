import Conjectures.Bsd.ClosureDotPort03.DOT3_R500_SatUniqueness
import Conjectures.Bsd.ClosureDotPort03.DOT3_R498_RegCharge
import Conjectures.Bsd.ClosureDotPort03.DOT3_R497_PressureMap

/-! Private genuine degree and pressure iso receiver on actual SeedC03 carrier.
Original Hub/Compare/PressureIso 04e57aed8c4d6fc31943560f71d316528f7c6d45,
C03/Coh/IntervalIntegral dbe9e03477bff52c370d3d5d9ca3e1a8f4dd1f24.
No assumed degree or regular-cut transport. Actual arrow Iso and both bundles explicit. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem eta_mono_R501 (W : Coh) (f : W.C.Arr) (m : f.Mono) : (W.η.arr f).Mono := by
  change (W.η.arr f).ker = ⊥
  exact (eta_ker_R500 W f).symm.trans ((congrArg (fun U : W.C.Cut => W.η.cut U) (show f.ker = ⊥ from m)).trans (ClosureP02DomChargeSpecAux.cut_bot W.η))

theorem eta_epi_R501 (W : Coh) (f : W.C.Arr) (e : f.Epi) : (W.η.arr f).Epi := by
  have hs : W.η.cut f.src.full = (W.η.arr f).src.full :=
    (show W.η.cut f.src.full = (W.η.ob f.src).full from Sheet.Map.PP.full (F:=W.η) f.src (Sheet.Map.Total.all _)).trans
      (congrArg (fun X : W.G.Ob => X.full) (W.η.src_arr f)).symm
  have ht : W.η.cut f.tgt.full = (W.η.arr f).tgt.full :=
    (show W.η.cut f.tgt.full = (W.η.ob f.tgt).full from Sheet.Map.PP.full (F:=W.η) f.tgt (Sheet.Map.Total.all _)).trans
      (congrArg (fun X : W.G.Ob => X.full) (W.η.tgt_arr f)).symm
  have hm : W.η.cut f.im = (W.η.arr f).map (W.η.cut f.src.full) := Sheet.Map.PP.map (F:=W.η) f f.src.full (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) le_rfl
  have hi : W.η.cut f.im = (W.η.arr f).im := hm.trans (congrArg (fun Z : W.G.Cut => (W.η.arr f).map Z) hs)
  change (W.η.arr f).im = (W.η.arr f).tgt.full
  exact hi.symm.trans ((congrArg (fun Z : W.C.Cut => W.η.cut Z) (show f.im = f.tgt.full from e)).trans ht)

theorem deg_map_iso_R501 {W : Coh} {A B : W.C.Ob} {X : W.G.Cut}
    (f : W.C.Arr) (hf : Sheet.Arr.On f A B) (iso : f.Iso)
    (hb : W.Bundle B) (hx : W.Reg A X) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  have hy := reg_map_directR498 f hf hb hx
  have us : W.sat A X ≤ f.src.full := by
    rw [hf.src]
    exact (ClosureP02DomChargeSpecAux.sat_spec hx).1.le
  change W.charge (W.sat B ((W.η.arr f).map X)) = W.charge (W.sat A X)
  rw [sat_map_epi_mono_R500 f hf iso.2 (eta_mono_R501 W f iso.1) hx hy]
  exact mono_charge_map_R498 W.charge f iso.1 us

theorem reg_comap_direct_R501 {W : Coh} {A B : W.C.Ob} {Y : W.G.Cut}
    (f : W.C.Arr) (hf : Sheet.Arr.On f A B) (ha : W.Bundle A)
    (hy : W.Reg B Y) : W.Reg A ((W.η.arr f).comap Y) := by
  obtain ⟨U,hU,hEq⟩ := hy.lift
  have ht : U ≤ f.tgt.full := by rw [hf.tgt]; exact hU
  have hs : (W.η.arr f).src = W.η.ob A := by rw [W.η.src_arr,hf.src]
  refine ⟨⟨ha,?_⟩,⟨f.comap U,?_,?_⟩⟩
  · rw [← hs]
    exact Sheet.Arr.comap_le_full ..
  · rw [← hf.src]
    exact Sheet.Arr.comap_le_full ..
  · have hm : W.η.cut (f.comap U) = (W.η.arr f).comap (W.η.cut U) := Sheet.Map.PP.comap (F:=W.η) f U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) ht
    exact hm.trans (congrArg (fun Z : W.G.Cut => (W.η.arr f).comap Z) hEq)

theorem reg_map_surj_iso_R501 {W : Coh} {A B : W.C.Ob}
    (f : W.C.Arr) (hf : Sheet.Arr.On f A B) (iso : f.Iso) (ha : W.Bundle A)
    {Y : W.G.Cut} (hy : W.Reg B Y) : ∃ X, W.Reg A X ∧ (W.η.arr f).map X = Y := by
  refine ⟨(W.η.arr f).comap Y,reg_comap_direct_R501 f hf ha hy,?_⟩
  apply Sheet.Arr.Epi.map_comap (eta_epi_R501 W f iso.2)
  rw [W.η.tgt_arr,hf.tgt]
  exact hy.le

theorem bundle_pressure_iso_R501 {W : Coh} {A B : W.C.Ob}
    {ι : Type*} [Fintype ι] (f : W.C.Arr) (hf : Sheet.Arr.On f A B)
    (iso : f.Iso) (ha : W.Bundle A) (hb : W.Bundle B) (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map (W.η.arr f).map) t = (W.D A).P p t := by
  apply mono_pressure_map_R497 (W.η.arr f) (eta_mono_R501 W f iso.1) (W.D A) (W.D B) p t
  · intro X hX
    change W.Reg A X at hX
    rw [W.η.src_arr,hf.src]
    exact hX.le
  · intro X hX
    change W.Reg A X at hX
    exact reg_map_directR498 f hf hb hX
  · intro Y hY
    change W.Reg B Y at hY
    exact reg_map_surj_iso_R501 f hf iso ha hY
  · intro X hX
    change W.Reg A X at hX
    exact deg_map_iso_R501 f hf iso hb hX
end Dot3Private
