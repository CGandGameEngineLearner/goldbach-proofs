import Conjectures.Bsd.ClosureDotPort03.DOT3_R511_GraphIntegralInverse
import Conjectures.Bsd.ClosureP02DomChargeSpec
import Conjectures.Bsd.ClosureExportRadcomC06Ext10
/-! Actual saturated rational graph construction, original C03/Coh/Interval 6fa835f7447f6d53e2ed17c18680d7665dc49b80 L56–77 and Domain 22fbea7cb07a1bb2954e8f7f7dbb53550dea5421 L82–118. Genuine W.Strict, not assumed Integral. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem graph_left_iso_R512 {C : Sheet} (p i : C.Arr)
    (it : i.tgt = p.src.plus p.tgt) (mi : i.Mono) (im : i.im = p.graph) :
    ((p.src.fst p.tgt).comp i).Iso := by
  refine ⟨?_,?_⟩
  · change ((p.src.fst p.tgt).comp i).ker = ⊥
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hx, hz⟩ := Sheet.Arr.mem_ker.mp hx
    change x ∈ i.src.full at hx
    change p.src.fst p.tgt (i x) = 0 at hz
    have hg : i x ∈ p.graph := im ▸ i.apply_mem_im x
    obtain ⟨hb,he⟩ := Sheet.Arr.mem_graph.mp hg
    have h2 : p.src.snd p.tgt (i x) = 0 := by
      rw [← he,hz]; exact map_zero p.run
    have hzero : i x = 0 := by
      calc
        i x = p.src.zip p.tgt (p.src.fst p.tgt (i x)) (p.src.snd p.tgt (i x)) :=
          (Sheet.Ob.unzip (z:=i x) hb).symm
        _ = 0 := by rw [hz,h2,Sheet.Ob.zip_zero_zero]
    have hk : x ∈ i.ker := Sheet.Arr.mem_ker.mpr ⟨hx,hzero⟩
    change i.ker = ⊥ at mi
    exact mi ▸ hk
  · change ((p.src.fst p.tgt).comp i).im = p.src.full
    apply le_antisymm (Sheet.Arr.im_le_full _) _
    intro x hx
    have hg : p.src.zip p.tgt x (p x) ∈ p.graph :=
      (Sheet.Arr.zip_mem_graph (f:=p) (p.apply_mem x)).mpr rfl
    rw [← im] at hg
    obtain ⟨y,hy,he⟩ := Sheet.Arr.mem_im.mp hg
    apply Sheet.Arr.mem_im.mpr
    refine ⟨y,hy,?_⟩
    change p.src.fst p.tgt (i y) = x
    calc
      p.src.fst p.tgt (i y) = p.src.fst p.tgt (p.src.zip p.tgt x (p x)) :=
        congrArg (fun z : C.El => p.src.fst p.tgt z) he
      _ = p.src.id x := Sheet.Ob.fst_zip (X := p.src) (Y := p.tgt) x (p x)
      _ = x := Sheet.Ob.id_apply hx

theorem graph_projection_comm_R512 {C : Sheet} (p i : C.Arr)
    (im : i.im = p.graph) : (p.src.snd p.tgt).comp i = p.comp ((p.src.fst p.tgt).comp i) := by
  refine Sheet.Arr.ext rfl rfl fun x => ?_
  exact ((Sheet.Arr.mem_graph.mp (im ▸ i.apply_mem_im x)).2).symm

theorem bundle_mono_source_R512 {W : Coh} (i : W.C.Arr) (mi : i.Mono) (hb : W.Bundle i.tgt) : W.Bundle i.src := by
  apply (W.bundle_iff _).mpr
  intro V hv ev
  have hm : W.η.cut (i.map V) = (W.η.arr i).map (W.η.cut V) :=
    Sheet.Map.PP.map (F:=W.η) i V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hv
  have e : W.η.cut (i.map V) = ⊥ :=
    hm.trans ((congrArg (fun Z : W.G.Cut => (W.η.arr i).map Z) ev).trans (Sheet.Arr.map_bot _))
  have v0 := (W.bundle_iff _).mp hb (Sheet.Arr.map_le_full ..) e
  have le := (Sheet.Arr.map_eq_bot_iff (f:=i) hv).mp v0
  change i.ker = ⊥ at mi
  rw [mi] at le
  exact le_antisymm le bot_le

theorem rational_integral_zero_R512 {W : Coh} [W.Strict] {A B : W.C.Ob} {p : W.G.Arr}
    (h : W.Rational A B p) (pole0 : W.pole A B p = 0) : W.Integral A B p := by
  let C0 := A.plus B
  let U := W.sat C0 p.graph
  let i := C0.incl U
  obtain ⟨hu,eu⟩ := ClosureP02DomChargeSpecAux.sat_spec h.graph
  have it : i.tgt = C0 := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have im : i.im = U := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr hu.le)
  have hb : W.Bundle i.tgt := it.symm ▸ h.graph.bundle
  have hL := bundle_mono_source_R512 i mi hb
  have dg : W.d i.src = W.deg C0 p.graph := by
    change W.charge i.src.full = W.charge U
    exact (mono_charge_map_R498 W.charge i mi le_rfl).symm.trans
      (congrArg (fun Z : W.C.Cut => W.charge Z) im)
  have gi : (W.η.arr i).Mono := eta_mono_R501 W i mi
  have gim : (W.η.arr i).im = p.graph :=
    (eta_cut_im_R505 W i).symm.trans ((congrArg (fun Z : W.C.Cut => W.η.cut Z) im).trans eu)
  let l := (A.fst B).comp i
  let r := (A.snd B).comp i
  have hl : Sheet.Arr.On l i.src A := ⟨rfl,rfl⟩
  have hr : Sheet.Arr.On r i.src B := ⟨rfl,rfl⟩
  have fl : W.η.arr l = (p.src.fst p.tgt).comp (W.η.arr i) := by
    unfold l
    rw [W.η.arr_comp' _ _ it (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
      Sheet.Map.StrictAdd.fst (F:=W.η) A B (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
      ← h.on.src, ← h.on.tgt]
  have fr : W.η.arr r = (p.src.snd p.tgt).comp (W.η.arr i) := by
    unfold r
    rw [W.η.arr_comp' _ _ it (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
      Sheet.Map.StrictAdd.snd (F:=W.η) A B (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
      ← h.on.src, ← h.on.tgt]
  have git : (W.η.arr i).tgt = p.src.plus p.tgt := by
    calc
      _ = W.η.ob C0 := (W.η.tgt_arr i).trans (congrArg W.η.ob it)
      _ = (W.η.arr (A.fst B)).src := (W.η.src_arr (A.fst B)).symm
      _ = _ := by rw [Sheet.Map.StrictAdd.fst (F:=W.η) A B (Sheet.Map.Total.all _) (Sheet.Map.Total.all _),
        ← h.on.src, ← h.on.tgt]; rfl
  have gl : (W.η.arr l).Iso := fl.symm ▸ graph_left_iso_R512 p (W.η.arr i) git gi gim
  have compat : W.η.arr r = p.comp (W.η.arr l) :=
    fr.trans ((graph_projection_comm_R512 p (W.η.arr i) gim).trans (congrArg p.comp fl.symm))
  exact integral_of_graph_zero_with_inverse_R511 h pole0 l r hL hl hr gl dg compat
end Dot3Private
