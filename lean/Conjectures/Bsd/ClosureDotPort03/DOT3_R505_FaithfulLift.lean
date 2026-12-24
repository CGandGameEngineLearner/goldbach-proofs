import Conjectures.Bsd.ClosureDotPort03.DOT3_R499_BundleKernel
/-! Private actual envelope arrow faithfulness and unique existing Integral lift.
Original C03/Coh/Basic 64aef80fd8b8af817f2109ae0305151a481b09bf and Integral a2883e56f8c6151ddf60c732a647a4d69be2e337.
No assumed ordinary envelope map or existence of integral lift. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem eta_cut_im_R505 (W : Coh) (f : W.C.Arr) : W.η.cut f.im = (W.η.arr f).im := by
  have hmap : W.η.cut (f.map f.src.full) = (W.η.arr f).map (W.η.cut f.src.full) :=
    Sheet.Map.PP.map (F:=W.η) f f.src.full (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) le_rfl
  have hfull : W.η.cut f.src.full = (W.η.ob f.src).full :=
    Sheet.Map.PP.full (F:=W.η) f.src (Sheet.Map.Total.all _)
  have hsrc : W.η.cut f.src.full = (W.η.arr f).src.full :=
    hfull.trans (congrArg (fun X : W.G.Ob => X.full) (W.η.src_arr f)).symm
  exact hmap.trans (congrArg (fun Z : W.G.Cut => (W.η.arr f).map Z) hsrc)

theorem bundle_eta_faithful_R505 {W : Coh} {A B : W.C.Ob} {f g : W.C.Arr}
    (hb : W.Bundle B) (hf : Sheet.Arr.On f A B) (hg : Sheet.Arr.On g A B)
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have p : f.Par g := Sheet.Arr.On.par hf hg
  have e1 := W.η.arr_add' f (-g) (show f.Par (-g) from p)
    (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)
  have e2 := W.η.arr_add' g (-g) (show g.Par (-g) from Sheet.Arr.Par.refl g)
    (Sheet.Map.Total.all _) (Sheet.Map.Total.all _)
  have ez : W.η.arr (f-g) = W.η.arr (A.zero B) := by
    change W.η.arr (f + -g) = _
    rw [e1,e,← e2,Sheet.Arr.add_neg_arr,hg.src,hg.tgt]
  have hon : Sheet.Arr.On (f-g) A B := ⟨hf.src,hf.tgt⟩
  have hbim : (f-g).im ≤ B.full := by rw [← hon.tgt]; exact (f-g).im_le_full
  have him : (f-g).im = ⊥ := by
    apply (W.bundle_iff B).mp hb hbim
    calc
      W.η.cut (f-g).im = (W.η.arr (f-g)).im := eta_cut_im_R505 W _
      _ = (W.η.arr (A.zero B)).im := congrArg (fun k : W.G.Arr => k.im) ez
      _ = W.η.cut (A.zero B).im := (eta_cut_im_R505 W _).symm
      _ = W.η.cut ⊥ := congrArg (fun Z : W.C.Cut => W.η.cut Z) (Sheet.Ob.im_zero A B)
      _ = ⊥ := Sheet.Map.PP.bot (F:=W.η)
  have zero := (Sheet.Arr.eq_zero_iff_im hon).mpr him
  apply Sheet.Arr.extA
  · exact p.src
  · exact p.tgt
  · intro x
    apply sub_eq_zero.mp
    rw [← Sheet.Arr.sub_apply p,zero,Sheet.Ob.zero_apply]

theorem lift_eq_R505 {W : Coh} {A B : W.C.Ob} {g : W.G.Arr}
    (h : W.Integral A B g) (i : W.C.Arr) (hi : Sheet.Arr.On i A B)
    (e : W.η.arr i = g) : W.lift A B g = i := by
  classical
  unfold Coh.lift
  rw [dif_pos h]
  exact bundle_eta_faithful_R505 h.right h.lift.choose_spec.1 hi (h.lift.choose_spec.2.trans e.symm)
end Dot3Private
