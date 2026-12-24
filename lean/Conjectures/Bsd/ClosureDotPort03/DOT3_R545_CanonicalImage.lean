import Conjectures.Bsd.ClosureDotPort03.DOT3_R544_CanonicalKernel
import Conjectures.Bsd.ClosureExportRadcomC06Ext9
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem factor_mono_R545 {C : Sheet} (f i : C.Arr)
    (mi : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    ∃ j : C.Arr, j.On f.src i.src ∧ i.comp j = f := by
  classical
  have ex : ∀ x : C.El, ∃ y ∈ i.src.full, i y = f x := fun x => Sheet.Arr.mem_im.mp (h (f.apply_mem_im x))
  choose j hj ej using ex
  have proj : ∀ x : C.El, j (f.src.id x) = j x := by
    intro x
    apply mi.inj (hj _) (hj _)
    exact (ej _).trans ((Sheet.Arr.apply_id (f:=f) rfl x).trans (ej _).symm)
  let J : C.El →+ C.El := {
    toFun := j
    map_zero' := by
      apply mi.inj (hj _) (Sheet.Cut.zero_mem _)
      exact (ej 0).trans ((map_zero f.run).trans (map_zero i.run).symm)
    map_add' := by
      intro x y
      apply mi.inj (hj _) (Sheet.Cut.add_mem _ (hj _) (hj _))
      calc
        _ = f (x+y) := ej _
        _ = f x + f y := map_add f.run _ _
        _ = i (j x) + i (j y) := congrArg₂ (· + ·) (ej x).symm (ej y).symm
        _ = i (j x+j y) := (map_add i.run _ _).symm }
  let a := f.comp (f.src.fst i.src)
  let b := i.comp (f.src.snd i.src)
  let R := (a-b).ker
  have par : a.Par b := ⟨rfl,t⟩
  have mem (z : C.El) : z ∈ R ↔ z ∈ (f.src.plus i.src).full ∧ f (f.src.fst i.src z) = i (f.src.snd i.src z) := by
    change z ∈ (a-b).ker ↔ _
    rw [Sheet.Arr.mem_ker,Sheet.Arr.sub_apply par]
    change (z ∈ (f.src.plus i.src).full ∧ f (f.src.fst i.src z)-i (f.src.snd i.src z)=0) ↔ _
    exact and_congr_right (fun _ => ⟨sub_eq_zero.mp,sub_eq_zero.mpr⟩)
  have hsg : (C.fiber f.src).map (C.inl f.src i.src + (C.inr f.src i.src).comp J) = R.sg := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,exz⟩ := AddSubgroup.mem_map.mp hz
      change x ∈ f.src.full at hx
      change f.src.zip i.src x (j x) = z at exz
      have q : f.src.zip i.src x (j x) ∈ R := (mem _).mpr ⟨Sheet.Ob.zip_mem _ _,by
        rw [Sheet.Ob.fst_zip,Sheet.Ob.snd_zip,Sheet.Ob.id_apply hx,Sheet.Ob.id_apply (hj x)]
        exact (ej x).symm⟩
      exact exz ▸ q
    · intro hz
      change z ∈ R at hz
      obtain ⟨zh,ze⟩ := (mem z).mp hz
      let x := f.src.fst i.src z
      let y := f.src.snd i.src z
      have hx : x ∈ f.src.full := Sheet.Ob.fst_mem _
      have hy : y ∈ i.src.full := Sheet.Ob.snd_mem _
      have jy : j x = y := mi.inj (hj x) hy ((ej x).trans ze)
      apply AddSubgroup.mem_map.mpr
      refine ⟨x,hx,?_⟩
      change f.src.zip i.src x (j x) = z
      exact (congrArg (fun u : C.El => f.src.zip i.src x u) jy).trans (Sheet.Ob.unzip (z:=z) zh)
  have good : J ∈ C.arrows f.src i.src := C.graph_rule _ _ J proj hj (hsg.symm ▸ R.adm)
  let a' : C.Arr := ⟨f.src,i.src,J,good⟩
  refine ⟨a',⟨rfl,rfl⟩,?_⟩
  refine Sheet.Arr.extA (i.comp a') f rfl t.symm ?_
  intro x
  change i (j x)=f x
  exact ej x

theorem map_epi_dom_R545 {C D : Sheet} (F : C.Map D) [F.MidExact]
    (f : C.Arr) (a : F.Dom f.src) (b : F.Dom f.tgt) (e : f.Epi) : (F.arr f).Epi := by
  let z := f.tgt.zero f.tgt
  have ex : Sheet.Exact f z := ⟨rfl,(show f.im = f.tgt.full from e).trans (Sheet.Ob.ker_zero _ _).symm⟩
  have em := (Sheet.Map.MidExact.mid (F:=F) ex a b b).eq
  change (F.arr f).im = (F.arr f).tgt.full
  exact em.trans ((congrArg (fun w : D.Arr => w.ker) (map_zero_dom_R544 F b b)).trans ((Sheet.Ob.ker_zero _ _).trans (congrArg (fun T : D.Ob => T.full) (F.tgt_arr f)).symm))

theorem canonicalAct_image_R545 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    (f : C.Arr) (a : F.Dom f.src) (b : F.Dom f.tgt) :
    canonicalAct_R544 F f.tgt f.im = (F.arr f).im := by
  let i := f.tgt.incl f.im
  have it : i.tgt = f.tgt := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have mi : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im = f.im := by unfold i Sheet.Ob.incl; exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr f.im_le_full)
  have di : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) mi (it.symm ▸ b)
  obtain ⟨j,jo,je⟩ := factor_mono_R545 f i mi it.symm ii.ge
  have epi : j.Epi := by
    apply Sheet.Arr.epi_iff.mpr
    intro y hy
    have hy' : y ∈ i.src.full := jo.tgt ▸ hy
    have him : i y ∈ f.im := ii ▸ i.apply_mem_im y
    obtain ⟨x,hx,he⟩ := Sheet.Arr.mem_im.mp him
    have hj : j x ∈ i.src.full := jo.apply_mem x
    have ev : i (j x) = i y := (Sheet.Arr.congr_apply je x).trans he
    exact ⟨x,jo.src.symm ▸ hx,mi.inj hj hy' ev⟩
  have dj0 : F.Dom j.src := jo.src.symm ▸ a
  have dj1 : F.Dom j.tgt := jo.tgt.symm ▸ di
  have ej := map_epi_dom_R545 F j dj0 dj1 epi
  have comp : (F.arr i).comp (F.arr j) = F.arr f :=
    (F.arr_comp' i j jo.tgt dj0 dj1 (it.symm ▸ b)).symm.trans (congrArg F.arr je)
  have mid : (F.arr j).tgt=(F.arr i).src := (F.tgt_arr j).trans ((congrArg F.ob jo.tgt).trans (F.src_arr i).symm)
  change (F.arr i).im = (F.arr f).im
  exact (Sheet.Arr.Epi.im_comp ej mid).symm.trans (congrArg (fun w : D.Arr => w.im) comp)
end Dot3Private
