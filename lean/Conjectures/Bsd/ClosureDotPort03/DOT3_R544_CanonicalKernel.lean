import Conjectures.Bsd.ClosureExportRadcomC06Ext10
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

def canonicalAct_R544 {C D : Sheet} [C.Reg] (F : C.Map D) (X : C.Ob) (U : C.Cut) : D.Cut :=
  (F.arr (X.incl U)).im

theorem canonicalAct_kernel_R544 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    (f : C.Arr) (a : F.Dom f.src) (b : F.Dom f.tgt) :
    canonicalAct_R544 F f.src f.ker = (F.arr f).ker := by
  let i := f.src.incl f.ker
  have it : i.tgt = f.src := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_tgt ..
  have im : i.Mono := by unfold i Sheet.Ob.incl; exact Sheet.Reg.incl_mono ..
  have ii : i.im = f.ker := by
    unfold i Sheet.Ob.incl
    exact (Sheet.Reg.incl_im ..).trans (inf_eq_left.mpr f.ker_le_full)
  have di : F.Dom i.src := Sheet.Map.ClosedSub.sub_closed (F:=F) im (it.symm ▸ a)
  have ex : Sheet.Exact i f := ⟨it,ii⟩
  exact (Sheet.Map.MidExact.mid (F:=F) ex di (it.symm ▸ a) b).eq

theorem map_zero_dom_R544 {C D : Sheet} (F : C.Map D) {X Y : C.Ob} (x : F.Dom X) (y : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  let z := X.zero Y
  let u := F.arr z
  have za : z+z=z := Sheet.Arr.add_zero_arr z X Y
  have eq : u=u+u := (congrArg F.arr za).symm.trans (F.arr_add' z z (Sheet.Arr.Par.refl z) x y)
  refine Sheet.Arr.extA u ((F.ob X).zero (F.ob Y)) (F.src_arr z) (F.tgt_arr z) ?_
  intro t
  change u t = 0
  have e : u t = u t + u t := (Sheet.Arr.congr_apply eq t).trans (Sheet.Arr.add_apply (Sheet.Arr.Par.refl u) t)
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem canonicalAct_bot_R544 {C D : Sheet} [C.Reg] (F : C.Map D) [F.MidExact] [F.ClosedSub]
    (X : C.Ob) (d : F.Dom X) : canonicalAct_R544 F X ⊥ = ⊥ := by
  have k := canonicalAct_kernel_R544 F X.id d d
  rw [Sheet.Ob.ker_id,F.arr_id' X d,Sheet.Ob.ker_id] at k
  exact k

theorem canonicalAct_full_R544 {C D : Sheet} [C.Ab] [C.StrictZero] (F : C.Map D)
    (X : C.Ob) (d : F.Dom X) : canonicalAct_R544 F X X.full = (F.ob X).full := by
  unfold canonicalAct_R544
  rw [Sheet.StrictZero.incl_full,F.arr_id' X d,Sheet.Ob.im_id]
end Dot3Private
