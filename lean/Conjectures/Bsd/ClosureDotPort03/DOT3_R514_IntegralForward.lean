import Conjectures.Bsd.ClosureDotPort03.DOT3_R513_SaturatedGraph
/-! Actual forward Integral→Rational and pole zero, original Plus 98c5f9a1f27a80b23f05c54dfc9d7be1c9fbda00 and Domain 22fbea7cb07a1bb2954e8f7f7dbb53550dea5421, true strict projections and actual graph saturation. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem eta_graph_R514 (W : Coh) [W.Strict] (f : W.C.Arr) :
    W.η.cut f.graph = (W.η.arr f).graph := by
  let j := f.src.id.pair f
  let t := W.η.arr j
  let p := W.η.arr f
  let X := W.η.ob f.src
  let Y := W.η.ob f.tgt
  let a := f.src.fst f.tgt
  let b := f.src.snd f.tgt
  have ha : W.η.arr a = X.fst Y := Sheet.Map.StrictAdd.fst (F:=W.η) _ _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)
  have hb : W.η.arr b = X.snd Y := Sheet.Map.StrictAdd.snd (F:=W.η) _ _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)
  have eplus : W.η.ob (f.src.plus f.tgt) = X.plus Y :=
    (W.η.src_arr a).symm.trans (congrArg (fun k : W.G.Arr => k.src) ha)
  have ts : t.src = X := W.η.src_arr j
  have tt : t.tgt = X.plus Y := (W.η.tgt_arr j).trans eplus
  have ps : p.src = X := W.η.src_arr f
  have pt : p.tgt = Y := W.η.tgt_arr f
  have fa : a.comp j = f.src.id := Sheet.Arr.fst_comp_pair f.src.id f
  have fb : b.comp j = f := by
    refine Sheet.Arr.extA (b.comp j) f rfl rfl ?_
    intro z
    change f.src.snd f.tgt ((f.src.id.pair f) z) = f z
    calc
      _ = f.src.snd f.tgt (f.src.zip f.tgt (f.src.id z) (f z)) :=
        congrArg (fun w : W.C.El => f.src.snd f.tgt w) (Sheet.Arr.pair_apply_id f z)
      _ = f.tgt.id (f z) := Sheet.Ob.snd_zip (X:=f.src) (Y:=f.tgt) (f.src.id z) (f z)
      _ = f z := Sheet.Ob.id_apply (f.apply_mem z)
  have ta : (X.fst Y).comp t = X.id := calc
    _ = (W.η.arr a).comp (W.η.arr j) := by rw [ha]
    _ = W.η.arr (a.comp j) := (W.η.arr_comp' a j rfl (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)).symm
    _ = W.η.arr f.src.id := congrArg W.η.arr fa
    _ = _ := W.η.arr_id' _ (Sheet.Map.Total.all _)
  have tb : (X.snd Y).comp t = p := calc
    _ = (W.η.arr b).comp (W.η.arr j) := by rw [hb]
    _ = W.η.arr (b.comp j) := (W.η.arr_comp' b j rfl (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)).symm
    _ = p := congrArg W.η.arr fb
  have tj : t = p.src.id.pair p := by
    refine Sheet.Arr.extA t (p.src.id.pair p) (ts.trans ps.symm) (tt.trans (congrArg₂ (fun X Y : W.G.Ob => X.plus Y) ps pt).symm) ?_
    intro z
    have hz : t z ∈ (X.plus Y).full := tt ▸ t.apply_mem z
    calc
      _ = X.zip Y (X.fst Y (t z)) (X.snd Y (t z)) := (Sheet.Ob.unzip (z:=t z) hz).symm
      _ = X.zip Y (X.id z) (p z) :=
        congrArg₂ (X.zip Y) (Sheet.Arr.congr_apply ta z) (Sheet.Arr.congr_apply tb z)
      _ = (p.src.id.pair p) z := by rw [Sheet.Arr.pair_apply_id,ps,pt]
  change W.η.cut j.im = (p.src.id.pair p).im
  exact (eta_cut_im_R505 W j).trans (congrArg (fun k : W.G.Arr => k.im) tj)

theorem bundle_plus_R514 {W : Coh} {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B) : W.Bundle (A.plus B) := by
  apply (W.bundle_iff _).mpr
  intro U hu eu
  let a := A.fst B
  let b := A.snd B
  have am : W.η.cut (a.map U) = (W.η.arr a).map (W.η.cut U) := Sheet.Map.PP.map (F:=W.η) a U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hu
  have bm : W.η.cut (b.map U) = (W.η.arr b).map (W.η.cut U) := Sheet.Map.PP.map (F:=W.η) b U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hu
  have az : a.map U = ⊥ := (W.bundle_iff A).mp ha (Sheet.Arr.map_le_full a U)
    (am.trans ((congrArg (fun Z : W.G.Cut => (W.η.arr a).map Z) eu).trans (Sheet.Arr.map_bot _)))
  have bz : b.map U = ⊥ := (W.bundle_iff B).mp hb (Sheet.Arr.map_le_full b U)
    (bm.trans ((congrArg (fun Z : W.G.Cut => (W.η.arr b).map Z) eu).trans (Sheet.Arr.map_bot _)))
  apply le_antisymm _ bot_le
  intro x hx
  have ax : a x ∈ a.map U := Sheet.Arr.mem_map_of_mem a hx
  have bx : b x ∈ b.map U := Sheet.Arr.mem_map_of_mem b hx
  rw [az] at ax
  rw [bz] at bx
  apply Sheet.Cut.mem_bot.mpr
  calc
    x = A.zip B (a x) (b x) := (Sheet.Ob.unzip (z:=x) (hu hx)).symm
    _ = 0 := by rw [Sheet.Cut.mem_bot.mp ax,Sheet.Cut.mem_bot.mp bx,Sheet.Ob.zip_zero_zero]

theorem integral_rational_pole_R514 {W : Coh} [W.Strict] {A B : W.C.Ob} {p : W.G.Arr}
    (h : W.Integral A B p) : W.Rational A B p ∧ W.pole A B p = 0 := by
  obtain ⟨f,hf,ef⟩ := h.lift
  have st : W.Saturated (A.plus B) f.graph := by
    have s := saturated_graph_bundle_R513 f (hf.tgt.symm ▸ h.right)
    rw [hf.src,hf.tgt] at s
    exact s
  have eu : W.η.cut f.graph = p.graph := (eta_graph_R514 W f).trans (congrArg (fun q : W.G.Arr => q.graph) ef)
  have hb := bundle_plus_R514 h.left h.right
  have le : p.graph ≤ (W.η.ob (A.plus B)).full := by
    have v : W.η.cut f.graph ≤ W.η.cut (A.plus B).full := eta_cut_mono_R499 st.le
    have full : W.η.cut (A.plus B).full = (W.η.ob (A.plus B)).full :=
      Sheet.Map.PP.full (F:=W.η) _ (Sheet.Map.Total.all _)
    rw [eu,full] at v
    exact v
  have rg : W.Reg (A.plus B) p.graph := ⟨⟨hb,le⟩,⟨f.graph,st.le,eu⟩⟩
  refine ⟨⟨h.left,h.right,h.on,rg⟩,?_⟩
  have se := sat_eq_for_reg_R500 rg st eu
  have ch : W.charge f.graph = W.d A := by
    change W.charge (f.src.id.pair f).im = W.d A
    have eq := mono_charge_map_R498 W.charge (f.src.id.pair f) (Sheet.Arr.Mono.pair_left (Sheet.Ob.mono_id f.src) f) le_rfl
    change W.charge (f.src.id.pair f).im = W.charge f.src.full at eq
    exact eq.trans (congrArg (fun X : W.C.Ob => W.d X) hf.src)
  change W.d A - W.charge (W.sat (A.plus B) p.graph) = 0
  rw [se,ch,sub_self]

theorem integral_transport_R514 {W V : Coh} [W.Strict] [V.Strict]
    {A C : W.C.Ob} {B D : V.C.Ob} {p : W.G.Arr} {q : V.G.Arr}
    (h : W.Integral A C p) (hb : V.Bundle B) (hd : V.Bundle D)
    (hq : Sheet.Arr.On q (V.η.ob B) (V.η.ob D))
    (d : V.d B = W.d A)
    (transfer : W.Reg (A.plus C) p.graph → V.Reg (B.plus D) q.graph ∧
      V.deg (B.plus D) q.graph = W.deg (A.plus C) p.graph) : V.Integral B D q := by
  obtain ⟨r,pz⟩ := integral_rational_pole_R514 h
  obtain ⟨rg,de⟩ := transfer r.graph
  have rt : V.Rational B D q := ⟨hb,hd,hq,rg⟩
  apply rational_integral_zero_R512 rt
  change V.d B - V.deg (B.plus D) q.graph = 0
  rw [d,de]
  exact pz
end Dot3Private
