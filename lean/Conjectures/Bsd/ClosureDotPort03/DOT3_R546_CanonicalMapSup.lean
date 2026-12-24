import Conjectures.Bsd.ClosureDotPort03.DOT3_R545_CanonicalImage
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem canonicalAct_map_R546 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    (f : C.Arr) (a : F.Dom f.src) (b : F.Dom f.tgt) {U : C.Cut} (u : U ≤ f.src.full) :
    canonicalAct_R544 F f.tgt (f.map U) = (F.arr f).map (canonicalAct_R544 F f.src U) := by
  let i := f.src.incl U
  have it : i.tgt = f.src := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im = U := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr u)
  have di : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mi (it.symm ▸ a)
  have hcomp : (f.comp i).im = f.map U := (Sheet.Arr.im_comp f i).trans (congrArg f.map ii)
  have hsrc : F.Dom (f.comp i).src := di
  have htgt : F.Dom (f.comp i).tgt := b
  calc
    _ = canonicalAct_R544 F (f.comp i).tgt (f.comp i).im := congrArg (canonicalAct_R544 F f.tgt) hcomp.symm
    _ = (F.arr (f.comp i)).im := canonicalAct_image_R545 F _ hsrc htgt
    _ = ((F.arr f).comp (F.arr i)).im := congrArg (fun z : D.Arr => z.im) (F.arr_comp' f i it di (it.symm ▸ a) b)
    _ = _ := Sheet.Arr.im_comp (F.arr f) (F.arr i)

theorem canonicalAct_mono_R546 {C D : Sheet} [C.Reg] (F : C.Map D) [F.ClosedSub]
    {X : C.Ob} (d : F.Dom X) {U V : C.Cut} (h : U ≤ V) (v : V ≤ X.full) :
    canonicalAct_R544 F X U ≤ canonicalAct_R544 F X V := by
  let i := X.incl U
  let j := X.incl V
  have it : i.tgt=X := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have jt : j.tgt=X := by unfold j Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have mj : j.Mono := by unfold j Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im=U := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr (h.trans v))
  have ji : j.im=V := by unfold j Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr v)
  have le : i.im ≤ j.im := by rw [ii,ji]; exact h
  obtain ⟨k,ko,ke⟩ := factor_mono_R545 i j mj (it.trans jt.symm) le
  have di : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mi (it.symm ▸ d)
  have dj : F.Dom j.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mj (jt.symm ▸ d)
  have eq : (F.arr j).comp (F.arr k)=F.arr i := (F.arr_comp' j k ko.tgt (ko.src.symm ▸ di) (ko.tgt.symm ▸ dj) (jt.symm ▸ d)).symm.trans (congrArg F.arr ke)
  change (F.arr i).im ≤ (F.arr j).im
  rw [← eq]
  exact Sheet.Arr.im_comp_le_im _ _

theorem canonicalAct_sup_R547 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    {X : C.Ob} (d : F.Dom X) {U V : C.Cut} (u : U ≤ X.full) (v : V ≤ X.full) :
    canonicalAct_R544 F X (U ⊔ V) = canonicalAct_R544 F X U ⊔ canonicalAct_R544 F X V := by
  let i := X.incl U
  let j := X.incl V
  have it : i.tgt=X := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have jt : j.tgt=X := by unfold j Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have mj : j.Mono := by unfold j Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im=U := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr u)
  have ji : j.im=V := by unfold j Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr v)
  have di : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mi (it.symm ▸ d)
  have dj : F.Dom j.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mj (jt.symm ▸ d)
  let l := i.src.fst j.src
  let r := i.src.snd j.src
  let a := i.comp l
  let b := j.comp r
  let k := a+b
  have par : a.Par b := ⟨rfl,it.trans jt.symm⟩
  have dt : F.Dom (i.src.plus j.src) := F.dom_plus di dj
  have dkt : F.Dom k.tgt := it.symm ▸ d
  have him : k.im=U ⊔ V := by
    apply le_antisymm
    · calc
        _ ≤ a.im ⊔ b.im := Sheet.Arr.im_add_le a b
        _ ≤ i.im ⊔ j.im := sup_le_sup (Sheet.Arr.im_comp_le_im i l) (Sheet.Arr.im_comp_le_im j r)
        _ = _ := congrArg₂ (· ⊔ ·) ii ji
    · apply sup_le
      · intro x hx
        obtain ⟨y,hy,he⟩ := Sheet.Arr.mem_im.mp (ii.symm ▸ hx)
        apply Sheet.Arr.mem_im.mpr
        refine ⟨i.src.zip j.src y 0,Sheet.Ob.zip_mem _ _,?_⟩
        change (a+b) (i.src.zip j.src y 0) = x
        rw [Sheet.Arr.add_apply par]
        change i (i.src.fst j.src (i.src.zip j.src y 0)) + j (i.src.snd j.src (i.src.zip j.src y 0)) = x
        rw [Sheet.Ob.fst_zip,Sheet.Ob.snd_zip,Sheet.Ob.id_apply hy]
        change i y + j.run (j.src.id.run 0) = x
        simp only [map_zero,add_zero]
        exact he
      · intro x hx
        obtain ⟨y,hy,he⟩ := Sheet.Arr.mem_im.mp (ji.symm ▸ hx)
        apply Sheet.Arr.mem_im.mpr
        refine ⟨i.src.zip j.src 0 y,Sheet.Ob.zip_mem _ _,?_⟩
        change (a+b) (i.src.zip j.src 0 y) = x
        rw [Sheet.Arr.add_apply par]
        change i (i.src.fst j.src (i.src.zip j.src 0 y)) + j (i.src.snd j.src (i.src.zip j.src 0 y)) = x
        rw [Sheet.Ob.fst_zip,Sheet.Ob.snd_zip,Sheet.Ob.id_apply hy]
        change i.run (i.src.id.run 0) + j y = x
        simp only [map_zero,zero_add]
        exact he
  have e : canonicalAct_R544 F X (U ⊔ V) = (F.arr k).im := by
    have h := canonicalAct_image_R545 F k dt dkt
    change canonicalAct_R544 F i.tgt k.im = (F.arr k).im at h
    rwa [it,him] at h
  apply le_antisymm
  · rw [e]
    have hsum : F.arr k = F.arr a + F.arr b := F.arr_add' a b par dt dkt
    have ha : F.arr a = (F.arr i).comp (F.arr l) := F.arr_comp' i l rfl dt di (it.symm ▸ d)
    have hb : F.arr b = (F.arr j).comp (F.arr r) := F.arr_comp' j r rfl dt dj (jt.symm ▸ d)
    rw [hsum,ha,hb]
    exact (Sheet.Arr.im_add_le _ _).trans (sup_le_sup (Sheet.Arr.im_comp_le_im _ _) (Sheet.Arr.im_comp_le_im _ _))
  · exact sup_le (canonicalAct_mono_R546 F d le_sup_left (sup_le u v)) (canonicalAct_mono_R546 F d le_sup_right (sup_le u v))
end Dot3Private
