import Conjectures.Bsd.ClosureExportRadcomC06Ext10
/-! Actual inverse construction from true C03V2 graph_rule f11c4f723417491991d28dc6fbfcb95443e6d063 and Ext7/Ext10. Mono+Epi supply restricted unique preimage; swapped admissible graph is the arrow witness. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem inverse_of_iso_R511 {C : Sheet} (f : C.Arr) (hi : f.Iso) :
    ∃ g : C.Arr, g.On f.tgt f.src ∧ g.comp f = f.src.id ∧ f.comp g = f.tgt.id := by
  classical
  have inj : ∀ {x y : C.El}, x ∈ f.src.full → y ∈ f.src.full → f x = f y → x = y := by
    intro x y hx hy e
    have hk : x-y ∈ f.ker := Sheet.Arr.mem_ker.mpr ⟨Sheet.Cut.sub_mem _ hx hy, by
      change f.run (x-y) = 0
      rw [map_sub]; exact sub_eq_zero.mpr e⟩
    rw [hi.1] at hk
    exact sub_eq_zero.mp (Sheet.Cut.mem_bot.mp hk)
  have ex : ∀ y : C.El, ∃ x ∈ f.src.full, f x = f.tgt.id y := by
    intro y
    apply Sheet.Arr.mem_im.mp
    rw [hi.2]
    exact Sheet.Ob.id_mem _ _
  choose g hm he using ex
  have gid : ∀ y : C.El, g (f.tgt.id y) = g y := by
    intro y
    apply inj (hm _) (hm _)
    rw [he (f.tgt.id y), he y, Sheet.Ob.id_apply (Sheet.Ob.id_mem _ _)]
  have gf : ∀ x : C.El, g (f x) = f.src.id x := by
    intro x
    apply inj (hm _) (Sheet.Ob.id_mem _ _)
    rw [he, Sheet.Arr.id_apply_apply rfl, Sheet.Arr.apply_id rfl]
  let G : C.El →+ C.El := {
    toFun := g
    map_zero' := by
      apply inj (hm _) (Sheet.Cut.zero_mem _)
      rw [he]; change f.tgt.id.run 0 = f.run 0
      rw [map_zero,map_zero]
    map_add' := by
      intro a b
      apply inj (hm _) (Sheet.Cut.add_mem _ (hm _) (hm _))
      rw [he]
      change f.tgt.id.run (a+b) = f.run (g a + g b)
      rw [map_add,map_add]
      exact congrArg₂ (· + ·) (he a).symm (he b).symm }
  let s := (f.src.snd f.tgt).pair (f.src.fst f.tgt)
  let U := s.map f.graph
  have sw : ∀ x y : C.El, x ∈ f.src.full → y ∈ f.tgt.full →
      s (f.src.zip f.tgt x y) = f.tgt.zip f.src y x := by
    intro x y hx hy
    calc
      s (f.src.zip f.tgt x y) = f.tgt.zip f.src
          (f.src.snd f.tgt (f.src.zip f.tgt x y))
          (f.src.fst f.tgt (f.src.zip f.tgt x y)) :=
        Sheet.Arr.pair_apply (f:=f.src.snd f.tgt) (g:=f.src.fst f.tgt) rfl _
      _ = f.tgt.zip f.src (f.tgt.id y) (f.src.id x) :=
        congrArg₂ (fun a b : C.El => f.tgt.zip f.src a b)
          (Sheet.Ob.snd_zip (X:=f.src) (Y:=f.tgt) x y)
          (Sheet.Ob.fst_zip (X:=f.src) (Y:=f.tgt) x y)
      _ = f.tgt.zip f.src y x :=
        congrArg₂ (fun a b : C.El => f.tgt.zip f.src a b)
          (Sheet.Ob.id_apply hy) (Sheet.Ob.id_apply hx)
  have hsg : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp G) = U.sg := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hz⟩ := AddSubgroup.mem_map.mp hz
      change y ∈ f.tgt.full at hy
      change f.tgt.zip f.src y (g y) = z at hz
      change z ∈ s.map f.graph
      apply Sheet.Arr.mem_map.mpr
      refine ⟨f.src.zip f.tgt (g y) y, ?_, (sw _ _ (hm y) hy).trans hz⟩
      change _ ∈ (f.src.id.pair f).im
      apply Sheet.Arr.mem_im.mpr
      refine ⟨g y,hm y,?_⟩
      rw [Sheet.Arr.pair_apply_id, Sheet.Ob.id_apply (hm y),he,Sheet.Ob.id_apply hy]
    · intro hz
      change z ∈ s.map f.graph at hz
      obtain ⟨w,hw,hz⟩ := Sheet.Arr.mem_map.mp hz
      change w ∈ (f.src.id.pair f).im at hw
      obtain ⟨x,hx,hxw⟩ := Sheet.Arr.mem_im.mp hw
      change x ∈ f.src.full at hx
      rw [Sheet.Arr.pair_apply_id,Sheet.Ob.id_apply hx] at hxw
      apply AddSubgroup.mem_map.mpr
      refine ⟨f x,f.apply_mem x,?_⟩
      change f.tgt.zip f.src (f x) (g (f x)) = z
      rw [gf,Sheet.Ob.id_apply hx]
      exact (sw x (f x) hx (f.apply_mem x)).symm.trans ((congrArg (fun t => s t) hxw).trans hz)
  have good : G ∈ C.arrows f.tgt f.src := C.graph_rule _ _ G gid hm (hsg.symm ▸ U.adm)
  let a : C.Arr := ⟨f.tgt,f.src,G,good⟩
  refine ⟨a,⟨rfl,rfl⟩,?_,?_⟩
  · refine Sheet.Arr.extA (a.comp f) f.src.id rfl rfl ?_
    intro x
    change g (f x) = f.src.id x
    exact gf x
  · refine Sheet.Arr.extA (f.comp a) f.tgt.id rfl rfl ?_
    intro x
    change f (g x) = f.tgt.id x
    exact he x
end Dot3Private
