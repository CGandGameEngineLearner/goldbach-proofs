import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Factor

/- Short exact sequences on subobjects, proved using explicit factorizations. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {C : Sheet} [C.Ab] {X Y : C.Ob} {f : C.Arr} {U V : C.Cut}

theorem sub_inf (X : C.Ob) (U : C.Cut) : X.sub (U ⊓ X.full) = X.sub U := by
  unfold Ob.sub Ob.incl
  simp [inf_assoc]

theorem sub_full [C.StrictZero] (X : C.Ob) : X.sub X.full = X := by
  rw [Ob.sub,StrictZero.incl_full,Ob.src_id]

theorem sub_bot [C.StrictZero] (X : C.Ob) : X.sub ⊥ = 0 := by
  apply StrictZero.eq_zero
  have i := X.mono_incl ⊥
  rw [Ob.sub,← Arr.comap_im,Ob.im_incl bot_le,Arr.comap_bot,i]

theorem local_seq (a : f.On X Y) (U : C.Cut) :
    SES (X.sub (U ⊓ f.ker)) (X.sub U) (Y.sub (f.map U)) := by
  let i := X.incl U
  let j := X.incl (U ⊓ f.ker)
  let q := Y.incl (f.map U)
  have hi := X.incl_on U
  have hj := X.incl_on (U ⊓ f.ker)
  have hq := Y.incl_on (f.map U)
  have im : i.im = U ⊓ X.full := Ob.im_incl_inf ..
  have jm : j.im = (U ⊓ f.ker) ⊓ X.full := Ob.im_incl_inf ..
  have qm : q.im = f.map U := Ob.im_incl (by rw [← a.tgt];exact f.map_le_full _)
  have l : j.im ≤ i.im := by rw [im,jm]; exact inf_le_inf_right _ inf_le_left
  have r : (f.comp i).im = q.im := by
    rw [Arr.im_comp,im,qm,← a.src,Arr.map_inf_src]
  obtain ⟨g,hg,_,kg,ig⟩ := factor_mono (i := i) (X.mono_incl U)
    (f := j) (hj.tgt.trans hi.tgt.symm) l
  obtain ⟨p,hp,_,kp,ip⟩ := factor_mono (i := q) (Y.mono_incl _)
    (f := f.comp i) (a.tgt.trans hq.tgt.symm) r.le
  refine ⟨g,p,hg,hp,⟨⟨hg.tgt.trans hp.src.symm,?_⟩,kg.trans (X.mono_incl _),?_⟩⟩
  · rw [ig,kp,Arr.ker_comp (hi.tgt.trans a.src.symm),jm,inf_right_comm,← im,
      Arr.comap_inf,Arr.comap_im,inf_eq_right.mpr (Arr.comap_le_full ..)]
  · exact ip.trans (by rw [r,Arr.comap_im,hp.tgt])

theorem proj_seq (X : C.Ob) (U V : C.Cut) :
    SES (X.sub (U ⊓ V)) (X.sub U) ((X.quot V).sub ((X.proj V).map U)) := by
  have e := local_seq (X.proj_on V) U
  rwa [Ob.ker_proj_inf,← inf_assoc,sub_inf] at e

theorem seq_im [C.StrictZero] (f : C.Arr) :
    SES (f.src.sub f.ker) f.src (f.tgt.sub f.im) := by
  have e := local_seq (Arr.on_self f) f.src.full
  rwa [inf_eq_right.mpr f.ker_le_full,sub_full] at e

theorem copair_im {i j : C.Arr} (h : i.tgt = j.tgt) :
    (i.copair j).im = i.im ⊔ j.im := by
  have eval (x : C.El) :
      (i.copair j) x = i (i.src.fst j.src x) + j (i.src.snd j.src x) :=
    Arr.add_apply (show (i.comp (i.src.fst j.src)).Par (j.comp (i.src.snd j.src))
      from ⟨rfl,h⟩) x
  apply le_antisymm
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Arr.mem_im.mp hz
    rw [eval]
    exact Cut.add_mem_sup (i.apply_mem_im _) (j.apply_mem_im _)
  · intro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := Cut.mem_sup.mp hz
    obtain ⟨a,ha,rfl⟩ := Arr.mem_im.mp hu
    obtain ⟨b,hb,rfl⟩ := Arr.mem_im.mp hw
    refine Arr.mem_im.mpr ⟨_,Ob.zip_mem a b,?_⟩
    rw [eval,Ob.fst_zip,Ob.snd_zip,Ob.id_apply ha,Ob.id_apply hb]

variable {W : Coh} [W.Strict] {v : W.Place} [Layers v]

theorem image_local {f : W.C.Arr} (h : v.Local f.src) : v.Local (f.tgt.sub f.im) :=
  (seq_im f).right h

theorem local_sub_mono {A : W.C.Ob} {U V : W.C.Cut} (h : U ≤ V) (hv : v.Local (A.sub V)) :
    v.Local (A.sub U) := by
  have e := (proj_seq A V U).left hv
  rwa [inf_eq_right.mpr h] at e

theorem local_sub_sup {A : W.C.Ob} {U V : W.C.Cut} (hu : v.Local (A.sub U))
    (hv : v.Local (A.sub V)) : v.Local (A.sub (U ⊔ V)) := by
  let p := (A.incl U).copair (A.incl V)
  have e := image_local (f := p) (Layers.sum hu hv)
  have t : p.tgt = A := A.tgt_incl _
  have b : p.im = (U ⊔ V) ⊓ A.full := by
    rw [Cut.sup_inf_full_distrib,← A.im_incl_inf,← A.im_incl_inf]
    exact copair_im ((A.tgt_incl U).trans (A.tgt_incl V).symm)
  rwa [t,b,sub_inf] at e

end EvalReduction.Core
