import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation

/-!
Auto-ported bundle `M02_CatCore` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
instance {C : Sheet} : HasPlus C.Arr := ⟨Arr.plus⟩
@[simp] theorem hp_ob_eq {C : Sheet} (X Y : C.Ob) : HasPlus.plus X Y = X.plus Y := rfl
@[simp] theorem hp_arr_eq {C : Sheet} (f g : C.Arr) : HasPlus.plus f g = f.plus g := rfl
@[simp] theorem _s_src_neg {C : Sheet} (f : C.Arr) : (-f).src = f.src := rfl
@[simp] theorem _s_tgt_neg {C : Sheet} (f : C.Arr) : (-f).tgt = f.tgt := rfl
@[simp] theorem _s_src_add {C : Sheet} (f g : C.Arr) : (f + g).src = f.src := rfl
@[simp] theorem _s_tgt_add {C : Sheet} (f g : C.Arr) : (f + g).tgt = f.tgt := rfl
@[simp] theorem _s_src_sub {C : Sheet} (f g : C.Arr) : (f - g).src = f.src := rfl
@[simp] theorem _s_tgt_sub {C : Sheet} (f g : C.Arr) : (f - g).tgt = f.tgt := rfl
@[simp] theorem _s_src_comp {C : Sheet} (f g : C.Arr) : (Arr.comp f g).src = g.src := rfl
@[simp] theorem _s_tgt_comp {C : Sheet} (f g : C.Arr) : (Arr.comp f g).tgt = f.tgt := rfl
@[simp] theorem _s_src_pair {C : Sheet} (f g : C.Arr) : (f.pair g).src = f.src := rfl
@[simp] theorem _s_tgt_pair {C : Sheet} (f g : C.Arr) : (f.pair g).tgt = f.tgt.plus g.tgt := rfl
@[simp] theorem _s_src_plus {C : Sheet} (f g : C.Arr) : (f.plus g).src = f.src.plus g.src := rfl
@[simp] theorem _s_tgt_plus {C : Sheet} (f g : C.Arr) : (f.plus g).tgt = f.tgt.plus g.tgt := rfl
@[simp] theorem _s_src_id {C : Sheet} (X : C.Ob) : X.id.src = X := rfl
@[simp] theorem _s_tgt_id {C : Sheet} (X : C.Ob) : X.id.tgt = X := rfl
@[simp] theorem _s_src_zero {C : Sheet} (X Y : C.Ob) : (X.zero Y).src = X := rfl
@[simp] theorem _s_tgt_zero {C : Sheet} (X Y : C.Ob) : (X.zero Y).tgt = Y := rfl
@[simp] theorem _s_src_fst {C : Sheet} (X Y : C.Ob) : (X.fst Y).src = X.plus Y := rfl
@[simp] theorem _s_tgt_fst {C : Sheet} (X Y : C.Ob) : (X.fst Y).tgt = X := rfl
@[simp] theorem _s_src_snd {C : Sheet} (X Y : C.Ob) : (X.snd Y).src = X.plus Y := rfl
@[simp] theorem _s_tgt_snd {C : Sheet} (X Y : C.Ob) : (X.snd Y).tgt = Y := rfl
@[simp] theorem _s_src_inl {C : Sheet} (X Y : C.Ob) : (X.inl Y).src = X := rfl
@[simp] theorem _s_tgt_inl {C : Sheet} (X Y : C.Ob) : (X.inl Y).tgt = X.plus Y := rfl
@[simp] theorem _s_src_inr {C : Sheet} (X Y : C.Ob) : (X.inr Y).src = Y := rfl
@[simp] theorem _s_tgt_inr {C : Sheet} (X Y : C.Ob) : (X.inr Y).tgt = X.plus Y := rfl
@[simp] theorem _s_map_src_arr {C D : Sheet} (F : C.Map D) (f : C.Arr) : (F.arr f).src = F.ob f.src := F.src_arr f
@[simp] theorem _s_map_tgt_arr {C D : Sheet} (F : C.Map D) (f : C.Arr) : (F.arr f).tgt = F.ob f.tgt := F.tgt_arr f
@[simp] theorem _s_fst_inl {C : Sheet} (X Y : C.Ob) : Arr.comp (X.fst Y) (X.inl Y) = X.id := Ob.fst_inl
@[simp] theorem _s_snd_inr {C : Sheet} (X Y : C.Ob) : Arr.comp (X.snd Y) (X.inr Y) = Y.id := Ob.snd_inr
@[simp] theorem _s_fst_inr {C : Sheet} (X Y : C.Ob) : Arr.comp (X.fst Y) (X.inr Y) = Y.zero X := Ob.fst_inr
@[simp] theorem _s_snd_inl {C : Sheet} (X Y : C.Ob) : Arr.comp (X.snd Y) (X.inl Y) = X.zero Y := Ob.snd_inl
@[simp] theorem _s_zero_apply {C : Sheet} (X Y : C.Ob) (x : C.El) : (X.zero Y).run x = 0 := rfl
@[simp] theorem _s_full_zero {C : Sheet} : (0 : C.Ob).full = ⊥ := Ob.full_zero
@[simp] theorem _s_id_zero {C : Sheet} (x : C.El) : (0 : C.Ob).id x = 0 := by
  have hx := (0 : C.Ob).id_mem x; rw [Ob.full_zero, Cut.mem_bot] at hx; exact hx
@[simp] theorem _s_par_refl {C : Sheet} (f : C.Arr) : f.Par f := ⟨rfl, rfl⟩
@[simp] theorem _s_fst_comp_pair {C : Sheet} (f g : C.Arr) : Arr.comp (f.tgt.fst g.tgt) (f.pair g) = f := Arr.fst_comp_pair f g
@[simp] theorem _s_dom_plus {C D : Sheet} (F : C.Map D) {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : F.Dom (X.plus Y) := F.dom_plus d e
@[simp] theorem _s_src_incl {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).src = X.sub U := Ob.src_incl X U
@[simp] theorem _s_tgt_incl {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X := Ob.tgt_incl X U
@[simp] theorem _s_src_proj {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).src = X := Ob.src_proj X U
@[simp] theorem _s_tgt_proj {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).tgt = X.quot U := Ob.tgt_proj X U
@[simp] theorem _s_src_subMap {C : Sheet} [C.Reg] (f : C.Arr) (U V : C.Cut) : (f.subMap U V).src = f.src.sub U := Arr.src_subMap f U V
@[simp] theorem _s_tgt_subMap {C : Sheet} [C.Reg] (f : C.Arr) (U V : C.Cut) : (f.subMap U V).tgt = f.tgt.sub V := Arr.tgt_subMap f U V
@[simp] theorem _s_src_quotMap {C : Sheet} [C.Coker] (f : C.Arr) (U V : C.Cut) : (f.quotMap U V).src = f.src.quot U := Arr.src_quotMap f U V
@[simp] theorem _s_tgt_quotMap {C : Sheet} [C.Coker] (f : C.Arr) (U V : C.Cut) : (f.quotMap U V).tgt = f.tgt.quot V := Arr.tgt_quotMap f U V
@[simp] theorem _s_src_into {C : Sheet} (f i : C.Arr) : (f.into i).src = f.src := Arr.src_into f i
@[simp] theorem _s_tgt_into {C : Sheet} (f i : C.Arr) : (f.into i).tgt = i.src := Arr.tgt_into f i
@[simp] theorem _s_src_outOf {C : Sheet} (f p : C.Arr) : (f.outOf p).src = p.tgt := Arr.src_outOf f p
@[simp] theorem _s_tgt_outOf {C : Sheet} (f p : C.Arr) : (f.outOf p).tgt = f.tgt := Arr.tgt_outOf f p
@[simp] theorem _s_src_inv {C : Sheet} (f : C.Arr) : f.inv.src = f.tgt := Arr.src_inv f
@[simp] theorem _s_tgt_inv {C : Sheet} (f : C.Arr) : f.inv.tgt = f.src := Arr.tgt_inv f
@[simp] theorem _s_id_comp_self {C : Sheet} (f : C.Arr) : Arr.comp f.tgt.id f = f := Arr.id_comp rfl
@[simp] theorem _s_comp_id_self {C : Sheet} (f : C.Arr) : Arr.comp f f.src.id = f := Arr.comp_id rfl
@[simp] theorem _s_tgt_copair {C : Sheet} (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
@[simp] theorem _s_src_copair {C : Sheet} (f g : C.Arr) : (f.copair g).src = f.src.plus g.src := rfl
@[simp] theorem id_apply_self {C : Sheet} (f : C.Arr) (x : C.El) : f.tgt.id (f x) = f x := Ob.id_apply (f.apply_mem x)
@[simp] theorem apply_id_self {C : Sheet} (f : C.Arr) (x : C.El) : f (f.src.id x) = f x := Arr.apply_id rfl x
@[simp] theorem id_fst_apply {C : Sheet} (X Y : C.Ob) (z : C.El) : X.id (X.fst Y z) = X.fst Y z := id_apply_self (X.fst Y) z
@[simp] theorem id_snd_apply {C : Sheet} (X Y : C.Ob) (z : C.El) : Y.id (X.snd Y z) = X.snd Y z := id_apply_self (X.snd Y) z
@[simp] theorem _zero_apply {C : Sheet} (X Y : C.Ob) (x : C.El) : (X.zero Y).run x = 0 := rfl
@[simp] theorem _plus_zip_arr {C : Sheet} {X Y : C.Ob} {f g : C.Arr} (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    (f.plus g).run (X.zip Y x y) = f.tgt.zip g.tgt (f.run x) (g.run y) := by
  rw [Arr.plus_apply, hf, hg, Ob.fst_zip, Ob.snd_zip, Arr.apply_id hf, Arr.apply_id hg]

open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

variable (X Y)

theorem zip_sub (x x' y y' : C.El) :
    X.zip Y (x-x') (y-y') = X.zip Y x y - X.zip Y x' y' := by
  simp only [sub_eq_add_neg, zip_add, zip_neg]

variable {X Y}

theorem exists_zip (hz : z ∈ ((HasPlus.plus (X) (Y))).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_, fst_mem .., _, snd_mem .., unzip _ hz⟩

theorem plus_ext (hx : x ∈ ((HasPlus.plus (X) (Y))).full) (hy : y ∈ ((HasPlus.plus (X) (Y))).full)
    (h : X.fst Y x = X.fst Y y) (k : X.snd Y x = X.snd Y y) : x = y :=
  (unzip _ hx).symm.trans ((congrArg₂ _ h k).trans (unzip _ hy))

theorem zip_eq_iff (hx : x ∈ X.full) (hy : y ∈ Y.full)
    (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · simpa only [fst_zip, id_apply hx, id_apply hx'] using congrArg (X.fst Y).run h
    · simpa only [snd_zip, id_apply hy, id_apply hy'] using congrArg (X.snd Y).run h
  · rintro ⟨rfl, rfl⟩; rfl

end Ob

namespace Arr

@[simp] theorem src_copair (f g : C.Arr) : (f.copair g).src = (HasPlus.plus (f.src) (g.src)) := rfl
@[simp] theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := rfl
theorem On.pair (hf : (Arr.On (f) (X) (Y))) (hg : (Arr.On (g) (X) (Z))) :
    (Arr.On (f.pair g) (X) ((HasPlus.plus (Y) (Z)))) := ⟨hf.src, by rw [tgt_pair, hf.tgt, hg.tgt]; rfl⟩

theorem On.copair (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (Z))) :
    (Arr.On (f.copair g) ((HasPlus.plus (X) (Y))) (Z)) := ⟨by simp [hf.src, hg.src], hf.tgt⟩

theorem On.plus {W : C.Ob} (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (W))) :
    (Arr.On ((HasPlus.plus (f) (g))) ((HasPlus.plus (X) (Y))) ((HasPlus.plus (Z) (W)))) :=
  ⟨by rw [hp_arr_eq, hp_ob_eq, src_plus, hf.src, hg.src], by rw [hp_arr_eq, hp_ob_eq, tgt_plus, hf.tgt, hg.tgt]⟩

theorem On.pair_apply (hf : (Arr.On (f) (X) (Y))) (hg : (Arr.On (g) (X) (Z))) (x : C.El) :
    f.pair g x = Y.zip Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem copair_apply' (f g : C.Arr) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
  congrArg (fun t => _ + f.tgt.id (g t)) (apply_id (f := f.src.snd g.src) rfl z)

theorem copair_apply (h : f.tgt = g.tgt) (z : C.El) :
    f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z) := by
  rw [copair_apply', id_apply_apply h.symm]

@[simp] theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

@[simp] theorem plus_zip (hf : f.src = X) (hg : g.src = Y) (x y : C.El) :
    ((HasPlus.plus (f) (g))) (X.zip Y x y) = f.tgt.zip g.tgt (f x) (g y) := by
  rw [hp_arr_eq, plus_apply, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem On.plus_zip {W : C.Ob} (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (W))) (x y : C.El) :
    ((HasPlus.plus (f) (g))) (X.zip Y x y) = Z.zip W (f x) (g y) := by
  rw [Arr.plus_zip hf.src hg.src, hf.tgt, hg.tgt]

@[simp] theorem fst_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y) (x : C.El) :
    X.fst Y (f.pair g x) = f x := by
  subst X Y
  simp [pair_apply']

@[simp] theorem copair_inl_apply (hf : f.src = X) (hg : g.src = Y) (x : C.El) :
    f.copair g (X.inl Y x) = f x := by
  subst X Y
  simp [copair_apply']

@[simp] theorem copair_inl (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (f.copair g) (X.inl Y)) = f :=
  Arr.ext hf.symm rfl (copair_inl_apply hf hg)

@[simp] theorem snd_comp_pair_apply (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) (x : C.El) :
    X.snd Y (f.pair g x) = g x := by
  subst X Y
  simp [pair_apply h]

@[simp] theorem snd_comp_pair (hf : f.tgt = X) (hg : g.tgt = Y)
    (h : f.src = g.src) :
    (Arr.comp (X.snd Y) (f.pair g)) = g :=
  Arr.ext h hg.symm (snd_comp_pair_apply hf hg h)

@[simp] theorem copair_inr_apply (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) (x : C.El) :
    f.copair g (X.inr Y x) = g x := by
  subst X Y
  simp [copair_apply h]

@[simp] theorem copair_inr (hf : f.src = X) (hg : g.src = Y)
    (h : f.tgt = g.tgt) :
    (Arr.comp (f.copair g) (X.inr Y)) = g :=
  Arr.ext hg.symm h (copair_inr_apply hf hg h)

@[simp] theorem pair_fst_snd_id (X Y : C.Ob) : (X.fst Y).pair (X.snd Y) = ((HasPlus.plus (X) (Y))).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [pair_apply (f := X.fst Y) (g := X.snd Y) rfl, tgt_fst, tgt_snd, zip_fst_snd]
  rfl

@[simp] theorem copair_inl_inr (X Y : C.Ob) : (X.inl Y).copair (X.inr Y) = ((HasPlus.plus (X) (Y))).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [copair_apply]
  · exact zip_fst_snd ..
  · rfl

theorem inl_fst_add_inr_snd (X Y : C.Ob) :
    (Arr.comp (X.inl Y) (X.fst Y)) + (Arr.comp (X.inr Y) (X.snd Y)) = ((HasPlus.plus (X) (Y))).id :=
  pair_fst_snd_id X Y

@[simp] theorem id_plus_id (X Y : C.Ob) : (HasPlus.plus (X.id) (Y.id)) = ((HasPlus.plus (X) (Y))).id := by
  refine Arr.ext rfl rfl ?_
  intro z
  rw [hp_arr_eq, plus_apply]
  change X.zip Y (X.id (X.fst Y z)) (Y.id (X.snd Y z)) = (X.plus Y).id z
  rw [id_fst_apply, id_snd_apply, zip_fst_snd]

theorem pair_comp (h : f.src = g.src) (a : C.Arr) :
    (Arr.comp (f.pair g) (a)) = ((Arr.comp (f) (a))).pair ((Arr.comp (g) (a))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply h, pair_apply] <;> rfl

theorem comp_copair (a : C.Arr) (h : f.tgt = g.tgt) :
    (Arr.comp (a) (f.copair g)) = ((Arr.comp (a) (f))).copair ((Arr.comp (a) (g))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply h, copair_apply, map_add] <;> rfl

@[simp] theorem plus_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (((HasPlus.plus (f) (g)))) (a.pair b)) = ((Arr.comp (f) (a))).pair ((Arr.comp (g) (b))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, pair_apply', pair_apply', plus_zip ha.symm hb.symm]
  rfl

@[simp] theorem copair_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (f.copair g) (((HasPlus.plus (a) (b))))) = ((Arr.comp (f) (a))).copair ((Arr.comp (g) (b))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', copair_apply', hp_arr_eq,
    fst_plus_apply ha hb, snd_plus_apply ha hb]
  rfl

@[simp] theorem plus_comp_plus (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (((HasPlus.plus (f) (g)))) (((HasPlus.plus (a) (b))))) = (HasPlus.plus (((Arr.comp (f) (a)))) (((Arr.comp (g) (b))))) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, hp_arr_eq, hp_arr_eq, hp_arr_eq, Arr.plus_apply a, _plus_zip_arr ha.symm hb.symm, Arr.plus_apply]
  rfl

theorem copair_pair (ha : a.tgt = f.src) (hb : b.tgt = g.src) :
    (Arr.comp (f.copair g) (a.pair b)) = (Arr.comp (f) (a)) + (Arr.comp (g) (b)) := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [comp_apply, copair_apply', pair_apply', ha, hb, fst_zip, snd_zip,
    apply_id rfl, apply_id rfl]
  rfl

@[simp] theorem pair_eta (h : f.tgt = (HasPlus.plus (X) (Y))) :
    ((Arr.comp (X.fst Y) (f))).pair ((Arr.comp (X.snd Y) (f))) = f := by
  rw [← pair_comp, pair_fst_snd_id, id_comp h]
  rfl

@[simp] theorem copair_eta (h : f.src = (HasPlus.plus (X) (Y))) :
    ((Arr.comp (f) (X.inl Y))).copair ((Arr.comp (f) (X.inr Y))) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id h]
  rfl

theorem tgt_plus_ext (hf : f.tgt = (HasPlus.plus (X) (Y))) (hg : g.tgt = (HasPlus.plus (X) (Y)))
    (h : (Arr.comp (X.fst Y) (f)) = (Arr.comp (X.fst Y) (g))) (k : (Arr.comp (X.snd Y) (f)) = (Arr.comp (X.snd Y) (g))) : f = g :=
  (pair_eta hf).symm.trans ((congrArg₂ _ h k).trans (pair_eta hg))

theorem src_plus_ext (hf : f.src = (HasPlus.plus (X) (Y))) (hg : g.src = (HasPlus.plus (X) (Y)))
    (h : (Arr.comp (f) (X.inl Y)) = (Arr.comp (g) (X.inl Y))) (k : (Arr.comp (f) (X.inr Y)) = (Arr.comp (g) (X.inr Y))) : f = g :=
  (copair_eta hf).symm.trans ((congrArg₂ _ h k).trans (copair_eta hg))

theorem plus_eq_pair (f g : C.Arr) :
    (HasPlus.plus (f) (g)) = ((Arr.comp (f) (f.src.fst g.src))).pair ((Arr.comp (g) (f.src.snd g.src))) := rfl

theorem plus_eq_copair (f g : C.Arr) :
    (HasPlus.plus (f) (g)) = ((Arr.comp (f.tgt.inl g.tgt) (f))).copair ((Arr.comp (f.tgt.inr g.tgt) (g))) := rfl

theorem pair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.pair (X.zero Y) = (Arr.comp (f.tgt.inl Y) (f)) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [pair_apply', comp_apply]
  change f.tgt.zip Y (f x) 0 = f.tgt.inl Y (f x)
  rw [Ob.zip_zero_right]

theorem pair_zero_left (Y : C.Ob) (h : f.src = X) :
    (X.zero Y).pair f = (Arr.comp (Y.inr f.tgt) (f)) := by
  refine Arr.ext h.symm rfl fun x => ?_
  rw [pair_apply', comp_apply]
  change Y.zip f.tgt 0 (f (X.id x)) = Y.inr f.tgt (f x)
  rw [← h, apply_id_self, Ob.zip_zero_left]

theorem copair_zero_right (f : C.Arr) (X Y : C.Ob) :
    f.copair (X.zero Y) = (Arr.comp (f) (f.src.fst X)) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [copair_apply', comp_apply]
  change f (f.src.fst X x) + f.tgt.id 0 = f (f.src.fst X x)
  simp

theorem copair_zero_left (X : C.Ob) (h : f.tgt = Y) :
    (X.zero Y).copair f = (Arr.comp (f) (X.snd f.src)) := by
  refine Arr.ext rfl h.symm fun x => ?_
  rw [copair_apply', comp_apply]
  change 0 + Y.id (f (X.snd f.src x)) = f (X.snd f.src x)
  rw [← h, zero_add, id_apply_self]

@[simp] theorem pair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).pair (Z.zero W) = X.zero ((HasPlus.plus (Y) (W))) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [pair_apply', _zero_apply, _zero_apply, zip_zero_zero]
  rfl

@[simp] theorem copair_zero_zero (X Y Z W : C.Ob) :
    (X.zero Y).copair (Z.zero W) = ((HasPlus.plus (X) (Z))).zero Y := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [copair_apply', _zero_apply, _zero_apply, map_zero, add_zero]
  rfl

@[simp] theorem zero_plus_zero (X Y Z W : C.Ob) :
    (HasPlus.plus (X.zero Y) (Z.zero W)) = ((HasPlus.plus (X) (Z))).zero ((HasPlus.plus (Y) (W))) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [hp_arr_eq, plus_apply, _zero_apply, _zero_apply, zip_zero_zero]
  rfl

end Arr
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Graph --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

 
theorem Cut.le_of_zip (hu : U ≤ ((HasPlus.plus (X) (Y))).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U → X.zip Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
  exact h _ hx _ hy hz

theorem Cut.ext_zip (hu : U ≤ ((HasPlus.plus (X) (Y))).full) (hv : V ≤ ((HasPlus.plus (X) (Y))).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V :=
  le_antisymm (le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)

namespace Arr

theorem On.mem_graph_apply (hf : (Arr.On (f) (X) (Y))) (x : C.El) : X.zip Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph (hf.apply_mem _)).mpr rfl

@[simp] theorem mem_graph_apply (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt x (f x) ∈ f.graph := f.on_self.mem_graph_apply x

end Arr
namespace Ob

 
theorem exists_arr (X Y : C.Ob) (hu : U ≤ ((HasPlus.plus (X) (Y))).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f, ((Arr.On (f) (X) (Y))) ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by rw [zip_zero_zero]; exact Cut.zero_mem _)
    map_add' := fun x x' => uniq (Cut.add_mem _ (mem x) (mem x')) (by
      rw [zip_add]
      exact U.add_mem (zipval x) (zipval x'))
  }

  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : (Arr.On (f) (X) (Y)) := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

 
structure IsGraph (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ ((HasPlus.plus (X) (Y))).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

theorem IsGraph.exists_unique (h : X.IsGraph Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
  have : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := this
  have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [unzip z (h.le_full hz)]
    exact hz
  refine ⟨_, ⟨snd_mem z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub := U.sub_mem hzip' hzip
  rw [← zip_sub, sub_self, zip_zero_left] at hsub
  have : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem Y.full hy (snd_mem z), hsub⟩
  rwa [h.single, Cut.mem_bot, sub_eq_zero] at this

theorem IsGraph.exists_arr (h : X.IsGraph Y U) : ∃ f, ((Arr.On (f) (X) (Y))) ∧ f.graph = U :=
  Ob.exists_arr X Y h.le_full fun _ hx => h.exists_unique hx

end Ob
namespace Arr

theorem On.isGraph (hf : (Arr.On (f) (X) (Y))) : X.IsGraph Y f.graph := by
  refine ⟨hf.graph_le_full, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact fst_mem z
  · intro x hx
    exact ⟨_, hf.mem_graph_apply x, by rw [fst_zip, id_apply hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← zip_zero_left, hf.zip_mem_graph hy.1, map_zero] at hz
    exact hz.symm

theorem isGraph (f : C.Arr) : f.src.IsGraph f.tgt f.graph := f.on_self.isGraph

end Arr

theorem Ob.isGraph_iff : X.IsGraph Y U ↔ ∃ f, ((Arr.On (f) (X) (Y))) ∧ f.graph = U := by
  refine ⟨IsGraph.exists_arr, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact hf.isGraph

namespace Ob

open scoped Classical in
 
def ofGraph (X Y : C.Ob) (U : C.Cut) : C.Arr :=
  if h : X.IsGraph Y U then h.exists_arr.choose else X.zero Y

theorem on_ofGraph (X Y : C.Ob) (U : C.Cut) : (Arr.On (X.ofGraph Y U) (X) (Y)) := by
  unfold ofGraph
  split
  · rename_i h; exact h.exists_arr.choose_spec.1
  · exact ⟨rfl, rfl⟩

@[simp] theorem src_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).src = X :=
  (on_ofGraph ..).src

@[simp] theorem tgt_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).tgt = Y :=
  (on_ofGraph ..).tgt

theorem graph_ofGraph (h : X.IsGraph Y U) : (X.ofGraph Y U).graph = U := by
  rw [ofGraph, dite_eq_left h]
  exact h.exists_arr.choose_spec.2

@[simp] theorem ofGraph_graph (hf : (Arr.On (f) (X) (Y))) : X.ofGraph Y f.graph = f :=
  (graph_inj ((on_ofGraph ..).par hf)).mp (graph_ofGraph hf.isGraph)

theorem ofGraph_apply (h : X.IsGraph Y U) (hy : y ∈ Y.full) :
    X.ofGraph Y U x = y ↔ X.zip Y x y ∈ U := by
  rw [← (on_ofGraph X Y U).zip_mem_graph hy, graph_ofGraph h]

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Box --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

namespace Ob

variable (X Y)

theorem box_inf_full_left (U V : C.Cut) :
    X.box Y (U ⊓ X.full) V = X.box Y U V := by
  erw [box, box, map_inf_src (X.inl Y)]

theorem map_fst_box (U V : C.Cut) :
    (X.fst Y).map (X.box Y U V) = U ⊓ X.full := by
  rw [box, map_sup, ← map_comp, ← map_comp, fst_inl, fst_inr, map_id]
  exact sup_eq_left.mpr (le_inf (by rintro _ ⟨_, _, rfl⟩; exact Cut.zero_mem _) (by rintro _ ⟨_, _, rfl⟩; exact Cut.zero_mem _))

theorem comap_inl_box (U V : C.Cut) :
    (X.inl Y).comap (X.box Y U V) = U ⊓ X.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_inl, snd_inl,
    comap_id, comap_zero_arr, inf_eq_left.mpr inf_le_right] <;> rfl

@[simp] theorem ker_inl : (X.inl Y).ker = ⊥ := mono_inl
@[simp] theorem im_fst : (X.fst Y).im = X.full := epi_fst

theorem box_inf_full_right (U V : C.Cut) :
    X.box Y U (V ⊓ Y.full) = X.box Y U V := by
  erw [box, box, map_inf_src (X.inr Y)]

theorem map_snd_box (U V : C.Cut) :
    (X.snd Y).map (X.box Y U V) = V ⊓ Y.full := by
  rw [box, map_sup, ← map_comp, ← map_comp, snd_inl, snd_inr, map_id]
  exact sup_eq_right.mpr (le_inf (by rintro _ ⟨_, _, rfl⟩; exact Cut.zero_mem _) (by rintro _ ⟨_, _, rfl⟩; exact Cut.zero_mem _))

theorem comap_inr_box (U V : C.Cut) :
    (X.inr Y).comap (X.box Y U V) = V ⊓ Y.full := by
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, snd_inr, fst_inr,
    comap_id, comap_zero_arr, inf_eq_right.mpr inf_le_right] <;> rfl

@[simp] theorem ker_inr : (X.inr Y).ker = ⊥ := mono_inr
@[simp] theorem im_snd : (X.snd Y).im = Y.full := epi_snd

variable {X Y}

theorem le_box_iff {W : C.Cut} (hw : W ≤ ((HasPlus.plus (X) (Y))).full) :
    W ≤ X.box Y U V ↔ (X.fst Y).map W ≤ U ∧ (X.snd Y).map W ≤ V := by
  rw [box_eq, le_inf_iff, map_le_iff_le_comap, map_le_iff_le_comap] <;> exact hw

theorem box_le_iff {W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ W ↔ U ≤ (X.inl Y).comap W ∧ V ≤ (X.inr Y).comap W := by
  rw [box, sup_le_iff, map_le_iff_le_comap, map_le_iff_le_comap]
  · exact hv
  · exact hu

theorem box_le_box_iff {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.box Y U V ≤ X.box Y W T ↔ U ≤ W ∧ V ≤ T := by
  rw [le_box_iff (box_le_full ..), map_fst_box, map_snd_box,
    inf_eq_left.mpr hu, inf_eq_left.mpr hv]

theorem box_inj {W T : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ X.full) (ht : T ≤ Y.full) :
    X.box Y U V = X.box Y W T ↔ U = W ∧ V = T := by
  rw [le_antisymm_iff, box_le_box_iff hu hv, box_le_box_iff hw ht,
    and_and_and_comm, ← le_antisymm_iff, ← le_antisymm_iff]

end Ob

namespace Arr

theorem comap_pair_box (hf : f.tgt = X) (hg : g.tgt = Y) (h : f.src = g.src)
    (U V : C.Cut) :
    (f.pair g).comap (X.box Y U V) = f.comap U ⊓ g.comap V := by
  subst X Y
  rw [box_eq, comap_inf, ← comap_comp, ← comap_comp, fst_comp_pair, snd_comp_pair]
  all_goals first | assumption | rfl

theorem map_copair_box (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (U V : C.Cut) :
    (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V := by
  rw [box, map_sup, ← map_comp, ← map_comp, copair_inl hf hg, copair_inr hf hg h]

theorem im_copair (h : f.tgt = g.tgt) : (f.copair g).im = f.im ⊔ g.im := by
  rw [im, src_copair, hp_ob_eq, ← box_full_full, map_copair_box rfl rfl h]
  rfl

theorem On.map_plus_box {W : C.Ob} (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (W))) (U V : C.Cut) :
    ((HasPlus.plus (f) (g))).map (X.box Y U V) = Z.box W (f.map U) (g.map V) := by
  rw [hp_arr_eq, Arr.map_plus_box f g hf.src hg.src, hf.tgt, hg.tgt]

theorem On.comap_plus_box {W : C.Ob} (hf : (Arr.On (f) (X) (Z))) (hg : (Arr.On (g) (Y) (W))) (U V : C.Cut) :
    ((HasPlus.plus (f) (g))).comap (Z.box W U V) = X.box Y (f.comap U) (g.comap V) := by
  rw [hp_arr_eq, Arr.comap_plus_box f g hf.tgt hg.tgt, hf.src, hg.src]

@[simp] theorem mono_plus : ((HasPlus.plus (f) (g))).Mono ↔ f.Mono ∧ g.Mono := by
  simp only [hp_arr_eq]; rw [Mono, ker_plus, ← box_bot_bot (X := f.src) (Y := g.src),
    box_inj f.ker_le_full g.ker_le_full bot_le bot_le]
  rfl

@[simp] theorem epi_plus : ((HasPlus.plus (f) (g))).Epi ↔ f.Epi ∧ g.Epi := by
  simp only [hp_arr_eq]; rw [Epi, im_plus, tgt_plus, ← box_full_full,
    box_inj f.im_le_full g.im_le_full le_rfl le_rfl]
  rfl

@[simp] theorem iso_plus : ((HasPlus.plus (f) (g))).Iso ↔ f.Iso ∧ g.Iso := by
  rw [Iso, mono_plus, epi_plus, and_and_and_comm]
  rfl

theorem Mono.plus (hf : f.Mono) (hg : g.Mono) : ((HasPlus.plus (f) (g))).Mono := mono_plus.mpr ⟨hf, hg⟩
theorem Epi.plus (hf : f.Epi) (hg : g.Epi) : ((HasPlus.plus (f) (g))).Epi := epi_plus.mpr ⟨hf, hg⟩
theorem Iso.plus (hf : f.Iso) (hg : g.Iso) : ((HasPlus.plus (f) (g))).Iso := iso_plus.mpr ⟨hf, hg⟩

theorem Epi.copair_left (hf : f.Epi) (g : C.Arr) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inl g.src) (by simpa)

theorem Epi.copair_right (hg : g.Epi) (h : f.tgt = g.tgt) : (f.copair g).Epi :=
  Epi.of_comp (f := f.src.inr g.src) (by rwa [copair_inr rfl rfl h])

end Arr

theorem Exact.plus (p : Exact f a) (q : Exact g b) : Exact ((HasPlus.plus (f) (g))) ((HasPlus.plus (a) (b))) where
  mid := by simp only [hp_arr_eq]; rw [tgt_plus, src_plus, p.mid, q.mid]
  eq := by simp only [hp_arr_eq]; rw [im_plus, ker_plus, p.eq, q.eq, p.mid, q.mid]

theorem ShortExact.plus (p : ShortExact f a) (q : ShortExact g b) :
    ShortExact ((HasPlus.plus (f) (g))) ((HasPlus.plus (a) (b))) :=
  ⟨p.toExact.plus q.toExact, p.mono.plus q.mono, p.epi.plus q.epi⟩

namespace Arr

theorem mono_copair (h : f.tgt = g.tgt) :
    (f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im := by
  constructor
  · intro m
    have hl : f.im = (f.copair g).map (f.src.inl g.src).im := by
      rw [← im_comp, copair_inl rfl rfl]
    have hr : g.im = (f.copair g).map (f.src.inr g.src).im := by
      rw [← im_comp, copair_inr rfl rfl h]
    refine ⟨?_, ?_, ?_⟩
    · simpa using m.comp (mono_inl) rfl
    · simpa only [copair_inr rfl rfl h] using m.comp (mono_inr) rfl
    · rw [disjoint_iff, hl, hr, ← m.map_inf, disjoint_iff.mp (disjoint_im_inl_inr ..), map_bot]
  · rintro ⟨mf, mg, hd⟩
    apply mono_iff.mpr
    intro z hz he
    rw [src_copair] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    rw [copair_zip rfl rfl h] at he
    have hxy : f x ∈ f.im ⊓ g.im := by
      refine ⟨f.apply_mem_im x, ?_⟩
      rw [eq_neg_of_add_eq_zero_left he]
      exact Cut.neg_mem _ (g.apply_mem_im y)
    rw [disjoint_iff.mp hd, Cut.mem_bot] at hxy
    rw [hxy, zero_add] at he
    rw [mono_iff.mp mf hx hxy, mono_iff.mp mg hy he, zip_zero_zero]

theorem epi_pair (h : f.src = g.src) :
    (f.pair g).Epi ↔ f.Epi ∧ g.Epi ∧ f.ker ⊔ g.ker = f.src.full := by
  constructor
  · intro e
    have hl : f.ker = (f.pair g).comap (f.tgt.fst g.tgt).ker := by
      rw [← ker_comp, fst_comp_pair]; rfl
    have hr : g.ker = (f.pair g).comap (f.tgt.snd g.tgt).ker := by
      rw [← ker_comp, snd_comp_pair rfl rfl h]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa only [fst_comp_pair f g] using (epi_fst).comp e rfl
    · simpa only [snd_comp_pair rfl rfl h] using (epi_snd).comp e rfl
    · rw [hl, hr, ← e.comap_sup, ker_fst, ker_snd, ← box_sup, bot_sup_eq, sup_bot_eq,
        box_full_full, comap_full, src_pair]
      rfl
  · rintro ⟨ef, eg, he⟩
    apply epi_iff.mpr
    intro z hz
    rw [tgt_pair] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip hz
    obtain ⟨s, hs, rfl⟩ := ef.surj hx
    obtain ⟨t, ht, rfl⟩ := eg.surj hy
    have : s - t ∈ f.ker ⊔ g.ker := he.symm ▸ Cut.sub_mem _ hs (h.symm ▸ ht)
    obtain ⟨u, hu, v, hv, hst⟩ := Cut.mem_sup.mp this
    obtain ⟨hu, hfu⟩ := mem_ker.mp hu
    obtain ⟨_, hgv⟩ := mem_ker.mp hv

    have heq : s - u = v + t := by
      rw [sub_eq_iff_eq_add, add_comm _ u, ← add_assoc, hst, sub_add_cancel]
    refine ⟨s-u, Cut.sub_mem _ hs hu, ?_⟩
    rw [pair_apply h, map_sub, hfu, sub_zero, heq, map_add, hgv, zero_add]

 
theorem map_graph_le_iff (ha : (Arr.On (a) (f.src) (g.src))) (hb : (Arr.On (b) (f.tgt) (g.tgt))) :
    ((HasPlus.plus (a) (b))).map f.graph ≤ g.graph ↔ (Arr.comp (b) (f)) = (Arr.comp (g) (a)) := by
  constructor
  · intro h
    refine Arr.ext ha.src.symm hb.tgt fun x => ?_
    have hxy := h (mem_map_of_mem ((HasPlus.plus (a) (b))) (f.mem_graph_apply x))
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _)] at hxy
    exact hxy.symm
  · intro h
    rw [map_le_iff]
    intro z hz
    obtain ⟨x, _, y, hy, rfl⟩ := exists_zip (f.graph_le_full hz)
    rw [zip_mem_graph hy] at hz
    rw [ha.plus_zip hb, zip_mem_graph (hb.apply_mem _), ← hz]
    exact congr_apply h.symm x

 
theorem map_via_graph (f : C.Arr) (U : C.Cut) :
    f.map U = (f.src.snd f.tgt).map (f.graph ⊓ (f.src.fst f.tgt).comap U) := by
  have hf1 : Arr.comp (f.src.fst f.tgt) (f.src.id.pair f) = f.src.id := Arr.ext rfl rfl (fst_comp_pair_apply rfl rfl)
  have hs1 : Arr.comp (f.src.snd f.tgt) (f.src.id.pair f) = f := Arr.ext rfl rfl (snd_comp_pair_apply rfl rfl rfl)
  rw [graph, ← map_comap, ← map_comp, ← comap_comp, hs1, hf1, comap_id, map_inf_src]
  rfl

theorem comap_via_graph (f : C.Arr) (V : C.Cut) :
    f.comap V = (f.src.fst f.tgt).map (f.graph ⊓ (f.src.snd f.tgt).comap V) := by
  have hf1 : Arr.comp (f.src.fst f.tgt) (f.src.id.pair f) = f.src.id := Arr.ext rfl rfl (fst_comp_pair_apply rfl rfl)
  have hs1 : Arr.comp (f.src.snd f.tgt) (f.src.id.pair f) = f := Arr.ext rfl rfl (snd_comp_pair_apply rfl rfl rfl)
  rw [graph, ← map_comap, ← map_comp, ← comap_comp, hs1, hf1, map_id, inf_eq_left.mpr (comap_le_full ..)]
  rfl

theorem im_via_graph (f : C.Arr) : f.im = (f.src.snd f.tgt).map f.graph := by
  have hs1 : Arr.comp (f.src.snd f.tgt) (f.src.id.pair f) = f := Arr.ext rfl rfl (snd_comp_pair_apply rfl rfl rfl)
  rw [graph, ← im_comp, hs1]

theorem ker_via_graph (f : C.Arr) : f.ker = (f.src.inl f.tgt).comap f.graph := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_) <;>
    simpa [mem_ker, mem_comap, src_inl, ← zip_zero_right, zip_mem_graph (Cut.zero_mem _)] using hx

theorem graph_eq_ker (f : C.Arr) : f.graph = (f.copair (-f.tgt.id)).ker := by
  refine le_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · rw [mem_graph] at hz; rw [mem_ker]; refine ⟨hz.1, ?_⟩
    rw [copair_apply (f := f) (g := -f.tgt.id) rfl, neg_apply, ← sub_eq_add_neg, sub_eq_zero]
    exact hz.2.trans (Ob.id_apply (snd_mem z)).symm
  · rw [mem_ker] at hz; rw [mem_graph]; refine ⟨hz.1, ?_⟩
    have h := hz.2; rw [copair_apply (f := f) (g := -f.tgt.id) rfl, neg_apply, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h.trans (Ob.id_apply (snd_mem z))

end Arr
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Factor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut Ob

section
variable {i : C.Arr}

 
theorem comp_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (Arr.comp (i) (f.into i)) = f := by
  apply pick_spec (P := fun g => (Arr.comp (i) (g)) = f)
  
  let R := (f.copair (-i)).ker
  have mem {x y} : f.src.zip i.src x y ∈ R ↔ f x = i y := by
    rw [show R = (f.copair (-i)).ker from rfl, mem_ker, copair_zip rfl (Arr.src_neg i) (by rw [Arr.tgt_neg, t]), Arr.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
    exact and_iff_right (Ob.zip_mem x y)
  have total (x : C.El) :
      ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ R := by
    obtain ⟨y,hy,e⟩ := mem_im.mp (h (f.apply_mem_im x))
    exact ⟨y,⟨hy,mem.mpr e.symm⟩,
      fun _ hy' => m.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g,hg,he⟩ := f.src.exists_arr i.src (U := R)
    (by simpa [R, Arr.src_neg] using ker_le_full (f.copair (-i))) (fun x _ => total x)
  have eq : (Arr.comp (i) (g)) = f := by
    refine ext hg.src t.symm (fun x => ?_)
    exact (mem.mp (he ▸ hg.mem_graph_apply x)).symm
  exact ⟨g,⟨hg,eq⟩,fun _ h => m.cancel h.1.tgt hg.tgt (h.2.trans eq.symm)⟩

theorem apply_into_apply (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) (x : C.El) :
    i (f.into i x) = f x := congr_apply (comp_into m t h) x

theorem into_eq (m : i.Mono) (mid : g.tgt = i.src) (e : (Arr.comp (i) (g)) = f) : f.into i = g := by
  subst f
  exact m.cancel (tgt_into ..) mid (comp_into m rfl (im_comp_le_im ..))

theorem exists_comp_eq_iff (m : i.Mono) (t : f.tgt = i.tgt) :
    (∃ g, ((Arr.On (g) (f.src) (i.src))) ∧ (Arr.comp (i) (g)) = f) ↔ f.im ≤ i.im := by
  constructor
  · rintro ⟨g,_,rfl⟩; exact im_comp_le_im ..
  · intro h; exact ⟨_, ⟨src_into .., tgt_into ..⟩, comp_into m t h⟩

end
section
variable {p : C.Arr}

 
theorem outOf_comp (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (Arr.comp (f.outOf p) (p)) = f := by
  apply pick_spec (P := fun g => (Arr.comp (g) (p)) = f)
  let R := (p.pair f).im
  have mem (x : C.El) : p.tgt.zip f.tgt (p x) (f x) ∈ R := by
    simpa only [pair_apply s.symm] using (p.pair f).apply_mem_im x
  have total (y : C.El) (hy : y ∈ p.tgt.full) :
      ∃! z, z ∈ f.tgt.full ∧ p.tgt.zip f.tgt y z ∈ R := by
    obtain ⟨x,hx,rfl⟩ := e.surj hy
    refine ⟨f x, ⟨f.apply_mem x,mem x⟩, ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨x',hx',eq⟩ := mem_im.mp hz'
    rw [pair_apply s.symm, zip_eq_iff (p.apply_mem x') (f.apply_mem x') hy hz] at eq
    have hk : x' - x ∈ p.ker :=
      mem_ker.mpr ⟨Cut.sub_mem _ hx' hx, by rw [map_sub,eq.1,sub_self]⟩
    simpa only [map_sub,eq.2,sub_eq_zero] using (mem_ker.mp (h hk)).2
  obtain ⟨g,hg,he⟩ := p.tgt.exists_arr f.tgt (U := R)
    (im_le_full (p.pair f)) total
  have eq : (Arr.comp (g) (p)) = f :=
    ext s.symm hg.tgt fun x =>
      (hg.zip_mem_graph (f.apply_mem x)).mp (he.symm ▸ mem x)
  exact ⟨g,⟨hg,eq⟩,fun _ h => e.cancel h.1.src.symm hg.src.symm (h.2.trans eq.symm)⟩

theorem outOf_apply_apply (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) (x : C.El) :
    f.outOf p (p x) = f x := congr_apply (outOf_comp e s h) x

theorem outOf_eq (e : p.Epi) (mid : p.tgt = g.src) (he : (Arr.comp (g) (p)) = f) : f.outOf p = g := by
  subst f
  exact e.cancel (src_outOf ..).symm mid (outOf_comp e rfl (ker_le_ker_comp ..))

theorem exists_eq_comp_iff (e : p.Epi) (s : f.src = p.src) :
    (∃ g, ((Arr.On (g) (p.tgt) (f.tgt))) ∧ (Arr.comp (g) (p)) = f) ↔ p.ker ≤ f.ker := by
  constructor
  · rintro ⟨g,_,rfl⟩; exact ker_le_ker_comp ..
  · intro h; exact ⟨_, ⟨src_outOf .., tgt_outOf ..⟩, outOf_comp e s h⟩
end

theorem Iso.comp_inv (i : f.Iso) : (Arr.comp (f) (f.inv)) = f.tgt.id :=
  comp_into i.mono rfl (by rw [i.epi.im,im_id])

theorem Iso.inv_comp (i : f.Iso) : (Arr.comp (f.inv) (f)) = f.src.id := by
  apply i.mono.cancel (by rw [tgt_comp, tgt_inv]) (by rw [Ob.tgt_id])
  rw [← comp_assoc,i.comp_inv, id_comp rfl, comp_id rfl]

theorem Iso.inv (i : f.Iso) : f.inv.Iso := by
  refine ⟨mono_of_left_inv (g := f) ?_, epi_of_right_inv (g := f) ?_⟩
  · rw [i.comp_inv,src_inv]
  · rw [i.inv_comp,tgt_inv]

theorem Iso.inv_eq_of_right (i : f.Iso) (mid : g.tgt = f.src)
    (e : (Arr.comp (f) (g)) = f.tgt.id) : f.inv = g := into_eq i.mono mid e

theorem Iso.inv_eq_of_left (i : f.Iso) (mid : f.tgt = g.src)
    (e : (Arr.comp (g) (f)) = f.src.id) : f.inv = g :=
  i.epi.cancel (src_inv f).symm mid (i.inv_comp.trans e.symm)

theorem Iso.inv_inv (i : f.Iso) : f.inv.inv = f :=
  i.inv.inv_eq_of_right (src_inv f).symm (by rw [i.inv_comp,tgt_inv])

theorem Iso.inv_comp_apply (i : f.Iso) (x : C.El) : f.inv (f x) = f.src.id x :=
  congr_apply i.inv_comp x

theorem Iso.comp_inv_apply (i : f.Iso) (y : C.El) : f (f.inv y) = f.tgt.id y :=
  congr_apply i.comp_inv y

theorem Iso.inv_apply_apply (i : f.Iso) (hx : x ∈ f.src.full) : f.inv (f x) = x :=
  (i.inv_comp_apply x).trans (Ob.id_apply hx)

theorem Iso.apply_inv_apply (i : f.Iso) (hy : y ∈ f.tgt.full) : f (f.inv y) = y :=
  (i.comp_inv_apply y).trans (Ob.id_apply hy)

theorem inv_comp_eq (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    ((Arr.comp (g) (f))).inv = (Arr.comp (f.inv) (g.inv)) := by
  apply (ig.comp i mid).inv_eq_of_right (by simp)
  rw [comp_assoc,← comp_assoc f,i.comp_inv,mid,id_comp (tgt_inv _),ig.comp_inv]
  rfl

theorem Iso.map_inv (i : f.Iso) (V : C.Cut) : f.inv.map V = f.comap V := by
  have hu : f.inv.map V ≤ f.src.full := by rw [← tgt_inv f]; exact map_le_full ..
  apply (i.mono.map_inj hu (comap_le_full ..)).mp
  rw [← map_comp,i.comp_inv,map_id,map_comap,i.epi.im,inf_comm]

theorem Iso.comap_inv (i : f.Iso) (U : C.Cut) : f.inv.comap U = f.map U := by
  rw [← i.inv.map_inv,i.inv_inv]

end Arr
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr
variable {C D E : Sheet}

namespace Map
variable (F : C.Map D)
variable {X Y : C.Ob} {f g : C.Arr}

theorem dom_all [F.Total] (X) : F.Dom X := Total.all X

theorem arr_on (h : (Arr.On (f) (X) (Y))) : (Arr.On (F.arr f) (F.ob X) (F.ob Y)) :=
  ⟨by rw [F.src_arr, h.src], by rw [F.tgt_arr, h.tgt]⟩

theorem arr_par (h : f.Par g) : (F.arr f).Par (F.arr g) :=
  ⟨by rw [F.src_arr, F.src_arr, h.src], by rw [F.tgt_arr, F.tgt_arr, h.tgt]⟩

theorem arr_id (d : F.Dom X) : F.arr X.id = (F.ob X).id := F.arr_id' X d

theorem arr_add (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f + g) = F.arr f + F.arr g := F.arr_add' f g p d e

theorem arr_comp (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    F.arr ((Arr.comp (g) (f))) = (Arr.comp (F.arr g) (F.arr f)) := F.arr_comp' g f m d e k

theorem arr_zero (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have h := congr_apply (F.arr_add (Par.refl (X.zero Y)) d e) x
  rw [add_zero_arr, add_apply (Par.refl _)] at h
  simpa using h.symm

theorem arr_neg (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr (-f) = -F.arr f := by
  refine Arr.ext (by simp) (by simp) (fun x => ?_)
  have p : f.Par (-f) := ⟨rfl, rfl⟩
  have h := congr_apply (F.arr_add p d e) x
  rw [add_neg_arr, arr_zero F d e, Ob.zero_apply, add_apply (F.arr_par p)] at h
  rw [neg_apply]
  exact neg_eq_of_add_eq_zero_right h.symm |>.symm

theorem arr_sub (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f - g) = F.arr f - F.arr g := by
  have q : f.Par (-g) := ⟨p.src, p.tgt⟩
  calc F.arr (f - g) = F.arr (f + -g) := rfl
    _ = F.arr f + F.arr (-g) := F.arr_add q d e
    _ = F.arr f + -F.arr g := by rw [F.arr_neg (p.src ▸ d) (p.tgt ▸ e)]
    _ = F.arr f - F.arr g := rfl

theorem dom_iso_iff (i : f.Iso) : F.Dom f.src ↔ F.Dom f.tgt :=
  ⟨F.dom_iso i, by simpa using F.dom_iso i.inv⟩

theorem iso_arr (i : f.Iso) (d : F.Dom f.src) : (F.arr f).Iso := by
  have e := F.dom_iso i d
  refine ⟨mono_of_left_inv (g := F.arr f.inv) ?_, epi_of_right_inv (g := F.arr f.inv) ?_⟩
  · rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]
  · rw [← arr_comp, i.comp_inv, arr_id F e, tgt_arr] <;> simp [d, e]

theorem arr_inv (i : f.Iso) (d : F.Dom f.src) :
    F.arr f.inv = (F.arr f).inv := by
  have e := F.dom_iso i d
  refine ((F.iso_arr i d).inv_eq_of_left (by simp) ?_).symm
  rw [← arr_comp, i.inv_comp, arr_id F d, src_arr] <;> simp [d, e]

theorem full_ob_zero : (F.ob 0).full = ⊥ := by
  have h : (0 : C.Ob).id = (0 : C.Ob).zero 0 := by
    refine Arr.ext rfl rfl (fun x => ?_)
    have hx := (0 : C.Ob).id_mem x
    rw [Ob.full_zero, Cut.mem_bot] at hx
    exact hx
  have k := congrArg F.arr h
  rw [arr_id F F.dom_zero, arr_zero F F.dom_zero F.dom_zero] at k
  apply le_bot_iff.mp
  intro x hx
  rw [← id_apply hx, k, Ob.zero_apply]
  exact Cut.zero_mem _

theorem zero_iso : ((F.ob 0).zero 0).Iso := by
  constructor
  · rw [mono_iff]; intro x hx _; rw [src_zero, full_ob_zero, Cut.mem_bot] at hx; exact hx
  · rw [epi_iff]; intro y hy; rw [tgt_zero, Ob.full_zero, Cut.mem_bot] at hy; exact ⟨0, Cut.zero_mem _, hy.symm⟩

 
def addator (X Y : C.Ob) : D.Arr :=
  (F.arr (X.fst Y)).pair (F.arr (X.snd Y))

@[simp] theorem src_addator (X Y) : (F.addator X Y).src = F.ob ((HasPlus.plus (X) (Y))) := by
  simp [addator]
@[simp] theorem tgt_addator (X Y) : (F.addator X Y).tgt = (HasPlus.plus (F.ob X) (F.ob Y)) := by
  simp [addator]
@[simp] theorem fst_addator (X Y) :
    (Arr.comp ((F.ob X).fst (F.ob Y)) (F.addator X Y)) = F.arr (X.fst Y) := by
  refine Arr.ext (by simp [addator]) (by simp) fun x => ?_
  rw [comp_apply, addator, Arr.pair_apply (by simp), F.tgt_arr, F.tgt_arr, Ob.tgt_fst, Ob.tgt_snd, Ob.fst_zip, Ob.id_apply (by have := (F.arr (X.fst Y)).apply_mem x; rwa [F.tgt_arr] at this)]
@[simp] theorem snd_addator (X Y) :
    (Arr.comp ((F.ob X).snd (F.ob Y)) (F.addator X Y)) = F.arr (X.snd Y) := by
  refine Arr.ext (by simp [addator]) (by simp) fun x => ?_
  rw [comp_apply, addator, Arr.pair_apply (by simp), F.tgt_arr, F.tgt_arr, Ob.tgt_fst, Ob.tgt_snd, Ob.snd_zip, Ob.id_apply (by have := (F.arr (X.snd Y)).apply_mem x; rwa [F.tgt_arr] at this)]

theorem addator_inl (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (F.addator X Y) (F.arr (X.inl Y))) = (F.ob X).inl (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inl, arr_id, fst_inl] <;>
      first | rfl | exact d | exact F.dom_plus d e
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inl, arr_zero, snd_inl] <;>
      first | rfl | exact d | exact e | exact F.dom_plus d e

theorem addator_inr (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp (F.addator X Y) (F.arr (X.inr Y))) = (F.ob X).inr (F.ob Y) := by
  refine tgt_plus_ext ?_ rfl ?_ ?_
  · simp
  · rw [← comp_assoc, fst_addator, ← arr_comp, fst_inr, arr_zero, fst_inr] <;>
      first | rfl | exact d | exact e | exact F.dom_plus d e
  · rw [← comp_assoc, snd_addator, ← arr_comp, snd_inr, arr_id, snd_inr] <;>
      first | rfl | exact e | exact F.dom_plus d e

theorem iso_addator (d : F.Dom X) (e : F.Dom Y) : (F.addator X Y).Iso := by
  have dp : F.Dom (X.plus Y) := F.dom_plus d e
  let g := (F.arr (X.inl Y)).copair (F.arr (X.inr Y))
  refine ⟨mono_of_left_inv (g := g) ?_, epi_of_right_inv (g := g) ?_⟩
  · rw [src_addator]
    unfold g addator
    rw [copair_pair (by simp) (by simp),
        ← F.arr_comp (by simp) dp d dp,
        ← F.arr_comp (by simp) dp e dp,
        ← F.arr_add ⟨by simp, by simp⟩ dp dp,
        inl_fst_add_inr_snd]
    exact F.arr_id dp
  · rw [tgt_addator]
    unfold g
    rw [comp_copair _ (by simp), addator_inl F d e, addator_inr F d e, copair_inl_inr]

section StrictAdd
variable [F.StrictAdd]
theorem ob_zero : F.ob 0 = 0 := StrictAdd.zero
theorem arr_fst (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) := StrictAdd.fst X Y d e
theorem arr_snd (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) := StrictAdd.snd X Y d e
theorem addator_eq_id (d : F.Dom X) (e : F.Dom Y) :
    F.addator X Y = ((HasPlus.plus (F.ob X) (F.ob Y))).id := by
  rw [addator, arr_fst F d e, arr_snd F d e, pair_fst_snd_id]
theorem ob_plus (d : F.Dom X) (e : F.Dom Y) :
    F.ob ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.ob X) (F.ob Y)) := by
  simpa using congrArg Arr.src (F.arr_fst d e)
theorem arr_inl (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
  have h := F.addator_inl d e
  rw [addator_eq_id F d e, id_comp (by rw [F.tgt_arr, Ob.tgt_inl, ← hp_ob_eq, ob_plus F d e])] at h
  exact h
theorem arr_inr (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
  have h := F.addator_inr d e
  rw [addator_eq_id F d e, id_comp (by rw [F.tgt_arr, Ob.tgt_inr, ← hp_ob_eq, ob_plus F d e])] at h
  exact h
end StrictAdd

end Map

 
class AdditiveDomain (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P ((HasPlus.plus (X) (Y)))
  iso {f : C.Arr} : f.Iso → P f.src → P f.tgt

instance (F : C.Map D) : AdditiveDomain F.Dom :=
  ⟨F.dom_zero, F.dom_plus, F.dom_iso⟩
instance : AdditiveDomain (C := C) (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩

namespace Map
section
variable (P : C.Ob → Prop) [AdditiveDomain P]

 
def inclusion : C.Map C where
  Dom := P
  dom_zero := AdditiveDomain.zero
  dom_plus := AdditiveDomain.plus
  dom_iso := AdditiveDomain.iso
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

@[simp] theorem inclusion_dom (X) : (inclusion P).Dom X ↔ P X := Iff.rfl
@[simp] theorem inclusion_ob (X) : (inclusion P).ob X = X := rfl
@[simp] theorem inclusion_arr (f) : (inclusion P).arr f = f := rfl
instance : (inclusion P).StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl
end

 
abbrev incl (F : C.Map D) : C.Map C := inclusion F.Dom

end Map

 
abbrev idMap (C : Sheet) : C.Map C := Map.inclusion (fun _ => True)
instance : C.idMap.Total := ⟨fun _ => trivial⟩

namespace Map
variable (G : D.Map E) (F : C.Map D)

 
def comp : C.Map E where
  Dom X := F.Dom X ∧ G.Dom (F.ob X)
  dom_zero := by
    refine ⟨F.dom_zero, ?_⟩
    simpa using (G.dom_iso_iff F.zero_iso).mpr G.dom_zero
  dom_plus d e := by
    refine ⟨F.dom_plus d.1 e.1, ?_⟩
    have h := G.dom_iso_iff (F.iso_addator d.1 e.1)
    rw [src_addator, tgt_addator] at h
    exact h.mpr (G.dom_plus d.2 e.2)
  dom_iso i d := by
    refine ⟨F.dom_iso i d.1, ?_⟩
    have h := G.dom_iso (F.iso_arr i d.1)
    rw [src_arr, tgt_arr] at h
    exact h d.2
  ob X := G.ob (F.ob X)
  arr f := G.arr (F.arr f)
  src_arr _ := by simp
  tgt_arr _ := by simp
  arr_id' _ d := by rw [F.arr_id d.1, G.arr_id d.2]
  arr_add' _ _ p d e := by
    rw [F.arr_add p d.1 e.1, G.arr_add (F.arr_par p)] <;> simp [d.2, e.2]
  arr_comp' _ _ m d e k := by
    rw [F.arr_comp m d.1 e.1 k.1, G.arr_comp (by simp [m])] <;>
      simp [d.2, e.2, k.2]

@[simp] theorem comp_dom (X) : (G.comp F).Dom X ↔ F.Dom X ∧ G.Dom (F.ob X) := Iff.rfl
@[simp] theorem comp_ob (X) : (G.comp F).ob X = G.ob (F.ob X) := rfl
@[simp] theorem comp_arr (f) : (G.comp F).arr f = G.arr (F.arr f) := rfl

theorem comp_addator {X Y} (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (G.comp F).addator X Y =
      Arr.comp (G.addator (F.ob X) (F.ob Y)) (G.arr (F.addator X Y)) := by
  have hd_gfp : G.Dom (F.addator X Y).src := by rw [src_addator]; exact ((G.comp F).dom_plus d e).2
  have hd_gp : G.Dom (F.addator X Y).tgt := by rw [tgt_addator]; exact G.dom_plus d.2 e.2
  refine tgt_plus_ext (tgt_addator ..) (by simp) ?_ ?_
  · rw [fst_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [fst_addator, ← G.arr_comp (by simp) hd_gfp hd_gp d.2, fst_addator]
  · rw [snd_addator, comp_arr, ← comp_assoc]
    simp only [comp_ob]
    rw [snd_addator, ← G.arr_comp (by simp) hd_gfp hd_gp e.2, snd_addator]

instance [F.Total] [G.Total] : (G.comp F).Total := ⟨fun X => ⟨F.dom_all X, G.dom_all _⟩⟩

instance [F.StrictAdd] [G.StrictAdd] : (G.comp F).StrictAdd where
  zero := by simp [ob_zero]
  fst _ _ d e := by
    rw [comp_arr, F.arr_fst d.1 e.1, G.arr_fst d.2 e.2]
    rfl
  snd _ _ d e := by
    rw [comp_arr, F.arr_snd d.1 e.1, G.arr_snd d.2 e.2]
    rfl

end Map

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.SubMap --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Ob

theorem comp_map_le (hf : f.map U ≤ V) (hg : g.map V ≤ W) : ((Arr.comp (g) (f))).map U ≤ W := by
  rw [map_comp]; exact (g.map_mono hf).trans hg

section
variable [C.Reg]

theorem im_comp_incl (s : f.src = X) (U : C.Cut) : ((Arr.comp (f) (X.incl U))).im = f.map U := by
  rw [im_comp,im_incl_inf,← s,map_inf_src]

theorem incl_subMap (h : f.map U ≤ V) :
    (Arr.comp (f.tgt.incl V) (f.subMap U V)) = (Arr.comp (f) (f.src.incl U)) :=
  comp_into (mono_incl ..) (by simp)
    (by rw [im_comp_incl rfl,le_im_incl_iff]; exact ⟨h,map_le_full ..⟩)

theorem On.subMap (hf : (Arr.On (f) (X) (Y))) (U V : C.Cut) :
    (Arr.On (f.subMap U V) (X.sub U) (Y.sub V)) := ⟨by rw [src_subMap, hf.src], by rw [tgt_subMap, hf.tgt]⟩

theorem On.incl_subMap (hf : (Arr.On (f) (X) (Y))) (h : f.map U ≤ V) :
    (Arr.comp (Y.incl V) (f.subMap U V)) = (Arr.comp (f) (X.incl U)) := by
  rw [← hf.src,← hf.tgt]
  exact Arr.incl_subMap h

theorem incl_subMap_apply (h : f.map U ≤ V) (x : C.El) :
    f.tgt.incl V (f.subMap U V x) = f (f.src.incl U x) :=
  congr_apply (incl_subMap h) x

theorem subMap_eq (t : g.tgt = f.tgt.sub V)
    (sq : (Arr.comp (f.tgt.incl V) (g)) = (Arr.comp (f) (f.src.incl U))) :
    f.subMap U V = g :=
  into_eq (mono_incl ..) t sq

theorem map_le_of_incl_square
    (sq : (Arr.comp (Y.incl V) (g)) = (Arr.comp (f) (f.src.incl U))) : f.map U ≤ V := by
  rw [← im_comp_incl rfl, ← sq]
  exact (im_comp_le_im ..).trans ((im_incl_inf ..).le.trans inf_le_left)

theorem subMap_comp (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    ((Arr.comp (g) (f))).subMap U W = (Arr.comp (g.subMap V W) (f.subMap U V)) := by
  apply subMap_eq (by simp)
  rw [tgt_comp,src_comp,← comp_assoc,incl_subMap hg,
      comp_assoc,← mid,incl_subMap hf,comp_assoc]

@[simp] theorem subMap_id (X : C.Ob) (U : C.Cut) : X.id.subMap U U = (X.sub U).id := by
  apply subMap_eq (by simp); rw [Ob.tgt_id, Ob.src_id, comp_id (Ob.src_incl ..), id_comp (Ob.tgt_incl ..)]

theorem ker_subMap (h : f.map U ≤ V) :
    (f.subMap U V).ker = (f.src.incl U).comap f.ker := by
  rw [← (mono_incl f.tgt V).ker_comp (by simp),incl_subMap h,ker_comp (by simp)]

theorem im_subMap (h : f.map U ≤ V) :
    (f.subMap U V).im = (f.tgt.incl V).comap (f.map U) := by
  rw [← im_comp_incl rfl,← incl_subMap h,im_comp]
  apply Eq.symm
  apply (mono_incl ..).comap_map
  simpa using im_le_full (f.subMap U V)

theorem Mono.subMap (m : f.Mono) (h : f.map U ≤ V) : (f.subMap U V).Mono := by
  unfold Mono
  rw [ker_subMap h, m.ker, comap_bot, (mono_incl ..).ker]

theorem epi_subMap (h : f.map U = V) : (f.subMap U V).Epi := by
  unfold Epi; rw [im_subMap h.le]
  have he : f.map U = (f.tgt.incl V).im :=
    h.trans (im_incl (h.ge.trans (map_le_full ..))).symm
  rw [he,comap_im,src_incl,tgt_subMap]

theorem Iso.subMap (i : f.Iso) (h : f.map U = V) : (f.subMap U V).Iso :=
  ⟨i.mono.subMap h.le, epi_subMap h⟩

end
section
variable [C.Coker]

theorem ker_proj_comp (t : f.tgt = Y) (V : C.Cut) :
    ((Arr.comp (Y.proj V) (f))).ker = f.comap V := by
  rw [ker_comp (by simp [t]),ker_proj_inf, ← t, comap_inf_tgt]

theorem quotMap_proj (h : f.map U ≤ V) :
    (Arr.comp (f.quotMap U V) (f.src.proj U)) = (Arr.comp (f.tgt.proj V) (f)) :=
  outOf_comp (epi_proj ..) (by simp)
    (by rw [ker_proj_comp rfl,ker_proj_inf]; exact map_le_iff_inf_le_comap.mp h)

theorem On.quotMap (hf : (Arr.On (f) (X) (Y))) (U V : C.Cut) :
    (Arr.On (f.quotMap U V) (X.quot U) (Y.quot V)) := ⟨by rw [src_quotMap, hf.src], by rw [tgt_quotMap, hf.tgt]⟩

theorem On.quotMap_proj (hf : (Arr.On (f) (X) (Y))) (h : f.map U ≤ V) :
    (Arr.comp (f.quotMap U V) (X.proj U)) = (Arr.comp (Y.proj V) (f)) := by
  rw [← hf.src,← hf.tgt]; exact Arr.quotMap_proj h

theorem quotMap_proj_apply (h : f.map U ≤ V) (x : C.El) :
    f.quotMap U V (f.src.proj U x) = f.tgt.proj V (f x) :=
  congr_apply (quotMap_proj h) x

theorem quotMap_eq (s : g.src = f.src.quot U)
    (sq : (Arr.comp (g) (f.src.proj U)) = (Arr.comp (f.tgt.proj V) (f))) :
    f.quotMap U V = g :=
  outOf_eq (epi_proj ..) s.symm sq

theorem map_le_of_proj_square
    (sq : (Arr.comp (g) (f.src.proj U)) = (Arr.comp (f.tgt.proj V) (f))) : f.map U ≤ V := by
  rw [map_le_iff_inf_le_comap, ← ker_proj_comp rfl, ← sq, ← ker_proj_inf]
  exact ker_le_ker_comp ..

theorem quotMap_comp (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    ((Arr.comp (g) (f))).quotMap U W = (Arr.comp (g.quotMap V W) (f.quotMap U V)) := by
  apply quotMap_eq (by simp)
  rw [tgt_comp,src_comp, comp_assoc,quotMap_proj hf,mid,
      ← comp_assoc,quotMap_proj hg,comp_assoc]

@[simp] theorem quotMap_id (X : C.Ob) (U : C.Cut) :
    X.id.quotMap U U = (X.quot U).id := by
  apply quotMap_eq (by simp); rw [Ob.tgt_id, Ob.src_id, id_comp (Ob.tgt_proj ..), comp_id (Ob.src_proj ..)]

theorem im_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).im = (f.tgt.proj V).map f.im := by
  rw [← (epi_proj f.src U).im_comp (by simp),quotMap_proj h,im_comp]

theorem ker_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).ker = (f.src.proj U).map (f.comap V) := by
  rw [← ker_proj_comp rfl,← quotMap_proj h,ker_comp (by simp)]
  apply Eq.symm
  apply (epi_proj ..).map_comap
  simpa using ker_le_full (f.quotMap U V)

theorem Epi.quotMap (e : f.Epi) (h : f.map U ≤ V) : (f.quotMap U V).Epi := by
  apply Epi.of_comp (f := f.src.proj U)
  rw [quotMap_proj h]
  exact (epi_proj ..).comp e (by simp)

theorem mono_quotMap (h : f.comap V = U) : (f.quotMap U V).Mono := by
  unfold Mono
  rw [ker_quotMap (by rw [map_le_iff_inf_le_comap, h]; exact inf_le_left), h,
      ← map_inf_src, Ob.src_proj, ← Ob.ker_proj_inf, map_ker]

theorem Iso.quotMap_of_comap (i : f.Iso) (h : f.comap V = U) :
    (f.quotMap U V).Iso := by
  refine ⟨mono_quotMap h, i.epi.quotMap ?_⟩
  rw [map_le_iff_inf_le_comap,h]; exact inf_le_left

theorem Iso.quotMap (i : f.Iso) (hu : U ≤ f.src.full) (h : f.map U = V) :
    (f.quotMap U V).Iso :=
  i.quotMap_of_comap (by rw [← h, i.mono.comap_map hu])

end
end Arr
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Arr

variable {C : Sheet} {f i p : C.Arr}

theorem ker_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).ker = f.ker := by rw [← m.ker_comp (tgt_into f i), comp_into m t h]
theorem im_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).im = i.comap f.im := by
  have k : (f.into i).im ≤ i.src.full := by simpa using (f.into i).im_le_full
  have a := m.comap_map k
  rw [← im_comp, comp_into m t h] at a
  exact a.symm

theorem im_outOf (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).im = f.im := by rw [← e.im_comp (src_outOf f p).symm, outOf_comp e s h]
theorem ker_outOf (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).ker = p.map f.ker := by
  have k : (f.outOf p).ker ≤ p.tgt.full := by simpa using (f.outOf p).ker_le_full
  have a := e.map_comap k
  rw [← ker_comp (src_outOf f p).symm, outOf_comp e s h] at a
  exact a.symm

theorem mono_into (a : f.Mono) (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).Mono := by rw [Mono, ker_into m t h, a.ker]
theorem epi_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im = i.im) :
    (f.into i).Epi := by rw [Epi, im_into m t h.le, h, comap_im, tgt_into]
theorem iso_into (a : f.Mono) (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im = i.im) :
    (f.into i).Iso := ⟨mono_into a m t h.le, epi_into m t h⟩

theorem mono_outOf (e : p.Epi) (s : f.src = p.src) (h : f.ker = p.ker) :
    (f.outOf p).Mono := by rw [Mono, ker_outOf e s h.ge, h, map_ker]
theorem epi_outOf (a : f.Epi) (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).Epi := by rw [Epi, im_outOf e s h, a.im, tgt_outOf]
theorem iso_outOf (a : f.Epi) (e : p.Epi) (s : f.src = p.src) (h : f.ker = p.ker) :
    (f.outOf p).Iso := ⟨mono_outOf e s h, epi_outOf a e s h.ge⟩

end Conjectures.Bsd.SeedC03.Sheet.Arr

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X : C.Ob} {U : C.Cut} {f : C.Arr}

theorem Arr.Mono.src_full_eq_bot (m : f.Mono) :
    f.src.full = ⊥ ↔ f.im = ⊥ := by
  simpa only [Arr.map_bot, Arr.map_full] using (m.map_inj le_rfl bot_le).symm

theorem Arr.Epi.tgt_full_eq_bot (e : f.Epi) :
    f.tgt.full = ⊥ ↔ f.ker = f.src.full := by
  rw [eq_comm, ← e.comap_inj bot_le le_rfl, Arr.comap_bot, Arr.comap_full rfl]

theorem Ob.full_sub_eq_bot [C.Reg] (h : U ≤ X.full) :
    (X.sub U).full = ⊥ ↔ U = ⊥ := by
  simpa only [src_incl, im_incl h] using (X.mono_incl U).src_full_eq_bot

theorem Ob.full_quot_eq_bot [C.Coker] (h : U ≤ X.full) :
    (X.quot U).full = ⊥ ↔ U = X.full := by
  simpa only [src_proj, tgt_proj, ker_proj h] using (X.epi_proj U).tgt_full_eq_bot

variable [C.Ab] [C.StrictZero]

namespace Ob

theorem full_eq_bot : X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero _, fun h => h ▸ full_zero⟩

theorem full_ne_bot : X.full ≠ ⊥ ↔ X ≠ 0 := not_congr full_eq_bot

theorem sub_eq_zero (h : U ≤ X.full) :
    X.sub U = 0 ↔ U = ⊥ :=
  full_eq_bot.symm.trans (full_sub_eq_bot h)

theorem quot_eq_zero (h : U ≤ X.full) :
    X.quot U = 0 ↔ U = X.full :=
  full_eq_bot.symm.trans (full_quot_eq_bot h)

variable (X)

theorem sub_bot : X.sub ⊥ = 0 := (sub_eq_zero bot_le).mpr rfl

theorem quot_full : X.quot X.full = 0 := (quot_eq_zero le_rfl).mpr rfl

theorem incl_bot : X.incl ⊥ = (0 : C.Ob).zero X := by
  rw [← sub_bot X, Arr.eq_zero_iff_im (X.incl_on ⊥)]
  exact im_incl bot_le

theorem proj_full : X.proj X.full = X.zero 0 := by
  rw [← quot_full X, Arr.eq_zero_iff_ker (X.proj_on X.full)]
  exact ker_proj le_rfl

theorem incl_full : X.incl X.full = X.id :=
  StrictZero.incl_full X

theorem proj_bot : X.proj ⊥ = X.id :=
  StrictZero.proj_bot X

theorem sub_full : X.sub X.full = X := by
  simpa using congrArg Arr.src X.incl_full

theorem quot_bot : X.quot ⊥ = X := by
  simpa using congrArg Arr.tgt X.proj_bot

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr

variable {C : Sheet} [C.Tensor]
variable {X X' Y Y' Z : C.Ob} {f g h k : C.Arr}

theorem Ob.id_one : (1 : C.Ob).id = 1 := Tensor.id_one
theorem Ob.id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id := Tensor.id_mul ..

namespace Arr

@[simp] theorem src_one : (1 : C.Arr).src = 1 := by rw [← id_one, src_id]
@[simp] theorem tgt_one : (1 : C.Arr).tgt = 1 := by rw [← id_one, tgt_id]

theorem one_on : (Arr.On ((1 : C.Arr)) (1) (1)) := ⟨src_one, tgt_one⟩

@[simp] theorem iso_one : (1 : C.Arr).Iso := by rw [← id_one]; exact iso_id _
@[simp] theorem epi_one : (1 : C.Arr).Epi := iso_one.epi
@[simp] theorem mono_one : (1 : C.Arr).Mono := iso_one.mono

@[simp] theorem src_mul (f g : C.Arr) : (f*g).src = f.src * g.src := Tensor.src_mul ..
@[simp] theorem tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..

theorem On.mul (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (Y'))) :
    Arr.On (f * g) (X*Y) (X'*Y') := ⟨by rw [src_mul, hf.src, hg.src], by rw [tgt_mul, hf.tgt, hg.tgt]⟩

theorem Par.mul (hf : f.Par h) (hg : g.Par k) : (f*g).Par (h*k) :=
  ⟨by rw [src_mul, src_mul, hf.src, hg.src], by rw [tgt_mul, tgt_mul, hf.tgt, hg.tgt]⟩

@[simp] theorem comp_one (e : f.src = 1) : (Arr.comp (f) (1)) = f := by
  rw [← id_one, comp_id e]

@[simp] theorem one_comp (e : f.tgt = 1) : (Arr.comp (1) (f)) = f := by
  rw [← id_one, id_comp e]

theorem comp_mul_comp (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    ((Arr.comp (f) (g))) * ((Arr.comp (h) (k))) = Arr.comp (f * h) (g * k) :=
  Tensor.comp_mul_comp e e'

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    ((Arr.comp (f) (g))) * X.id = Arr.comp (f * X.id) (g * X.id) := by
  rw [← comp_mul_comp e rfl, comp_id (src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * ((Arr.comp (f) (g))) = Arr.comp (X.id * f) (X.id * g) := by
  rw [← comp_mul_comp rfl e, comp_id (src_id X)]

theorem mul_eq_comp (f g : C.Arr) :
    f * g = Arr.comp (f * g.tgt.id) (f.src.id * g) := by
  rw [← comp_mul_comp rfl rfl, comp_id rfl, id_comp rfl]

theorem mul_eq_comp' (f g : C.Arr) :
    f * g = Arr.comp (f.tgt.id * g) (f * g.src.id) := by
  rw [← comp_mul_comp rfl rfl, id_comp rfl, comp_id rfl]

end Arr

namespace Ob

theorem swap_on (X Y : C.Ob) : Arr.On (X.swap Y) (X*Y) (Y*X) :=
  Tensor.braid_on ..

@[simp] theorem src_swap (X Y : C.Ob) : (X.swap Y).src = X*Y := (swap_on ..).src
@[simp] theorem tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y*X := (swap_on ..).tgt

@[simp] theorem swap_swap (X Y : C.Ob) : (Arr.comp (X.swap Y) (Y.swap X)) = (Y*X).id :=
  Tensor.braid_braid ..

@[simp] theorem mono_swap (X Y : C.Ob) : (X.swap Y).Mono :=
  mono_of_left_inv (g := Y.swap X) (by rw [swap_swap, src_swap])

@[simp] theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  epi_of_right_inv (g := Y.swap X) (by rw [swap_swap, tgt_swap])

@[simp] theorem iso_swap (X Y : C.Ob) : (X.swap Y).Iso := ⟨mono_swap .., epi_swap ..⟩

theorem swap_nat (f g : C.Arr) :
    Arr.comp (f.tgt.swap g.tgt) (f * g) = Arr.comp (g * f) (f.src.swap g.src) :=
  Tensor.braid_nat ..

theorem swap_nat_on (hf : (Arr.On (f) (X) (X'))) (hg : (Arr.On (g) (Y) (Y'))) :
    Arr.comp (X'.swap Y') (f * g) = Arr.comp (g * f) (X.swap Y) := by
  rw [← hf.tgt, ← hg.tgt, swap_nat, hf.src, hg.src]

theorem swap_nat_of_tgt (hf : f.tgt = X) (hg : g.tgt = Y) :
    Arr.comp (X.swap Y) (f * g) = Arr.comp (g * f) (f.src.swap g.src) := by
  rw [← hf, ← hg, swap_nat]

theorem swap_nat_of_src (hf : f.src = X) (hg : g.src = Y) :
    Arr.comp (f.tgt.swap g.tgt) (f * g) = Arr.comp (g * f) (X.swap Y) := by
  rw [swap_nat, hf, hg]

theorem swap_conj (f g : C.Arr) :
    Arr.comp (f.tgt.swap g.tgt) (Arr.comp (f * g) (g.src.swap f.src)) = g * f := by
  rw [← comp_assoc, swap_nat, comp_assoc, swap_swap, comp_id (src_mul ..)]

theorem swap_mul_left (X Y Z : C.Ob) :
    (X*Y).swap Z = Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z) :=
  Tensor.braid_mul ..

theorem swap_mul_right (X Y Z : C.Ob) :
    X.swap (Y*Z) = Arr.comp (Y.id * X.swap Z) (X.swap Y * Z.id) := by
  apply (epi_swap (Y*Z) X).cancel (by simp) (by simp [mul_assoc])
  rw [swap_swap, swap_mul_left, comp_assoc,
      ← comp_assoc (X.swap Y * Z.id), ← comp_mul_id, swap_swap, ← id_mul,
      id_comp, ← id_mul_comp, swap_swap, ← id_mul, mul_assoc]
  all_goals simp [mul_assoc]

@[simp] theorem swap_one_left (X : C.Ob) :
    (1 : C.Ob).swap X = X.id := by
  apply (epi_swap 1 X).cancel (by simp) (by simp)
  rw [id_comp (by simp)]
  simpa only [one_mul,id_one,mul_one] using (swap_mul_left 1 1 X).symm

@[simp] theorem swap_one_right (X : C.Ob) :
    X.swap 1 = X.id := by
  simpa only [swap_one_left,comp_id (show (X.swap 1).src = X from by simp),one_mul]
    using swap_swap X 1

theorem swap_braid (X Y Z : C.Ob) :
    Arr.comp (Y.swap Z * X.id) (Arr.comp (Y.id * X.swap Z) (X.swap Y * Z.id)) =
      Arr.comp (Z.id * X.swap Y) (Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z)) := by
  calc Arr.comp (Y.swap Z * X.id) (Arr.comp (Y.id * X.swap Z) (X.swap Y * Z.id))
      = Arr.comp (Arr.comp (Y.swap Z * X.id) (Y.id * X.swap Z)) (X.swap Y * Z.id) := (comp_assoc ..).symm
    _ = Arr.comp ((Y * X).swap Z) (X.swap Y * Z.id) := by rw [← swap_mul_left]
    _ = Arr.comp (Z.id * X.swap Y) ((X * Y).swap Z) := by
          have h := swap_nat (X.swap Y) Z.id
          simpa only [tgt_swap, tgt_id, src_swap, src_id] using h
    _ = Arr.comp (Z.id * X.swap Y) (Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z)) := by
          rw [swap_mul_left]

theorem Apart.swap (p : X.Apart Y) : X.swap Y = (X*Y).id := p

theorem Apart.eq (p : X.Apart Y) : X*Y = Y*X := by
  simpa using congrArg Arr.tgt p.swap.symm

theorem Apart.commute (p : X.Apart Y) : Commute X Y := p.eq

theorem Apart.symm (p : X.Apart Y) : Y.Apart X := by
  have h := swap_swap X Y
  rwa [p.swap, id_comp (tgt_swap ..)] at h

theorem apart_comm : X.Apart Y ↔ Y.Apart X := ⟨Apart.symm,Apart.symm⟩

@[simp] theorem one_apart (X : C.Ob) : (1 : C.Ob).Apart X := by simp [Apart]
@[simp] theorem apart_one (X : C.Ob) : X.Apart 1 := by simp [Apart]

theorem Apart.mul_left (p : X.Apart Z) (q : Y.Apart Z) : (X*Y).Apart Z := by
  unfold Apart
  rw [swap_mul_left, p.swap, q.swap, ← id_mul, ← id_mul,
      mul_assoc, ← q.eq, id_comp (tgt_id _), mul_assoc]

theorem Apart.mul_right (p : X.Apart Y) (q : X.Apart Z) : X.Apart (Y*Z) :=
  (p.symm.mul_left q.symm).symm

 
def Central (X : C.Ob) : Prop := ∀ Y, X.Apart Y

@[simp] theorem central_one : (1 : C.Ob).Central := one_apart

theorem Central.mul (p : X.Central) (q : Y.Central) : (X*Y).Central :=
  fun Z => (p Z).mul_left (q Z)

end Ob

namespace Arr

theorem commute_of_apart (s : f.src.Apart g.src) (t : f.tgt.Apart g.tgt) :
    Commute f g := by
  have h := swap_nat f g
  rwa [s.swap,t.swap,id_comp (tgt_mul ..),s.eq,comp_id (src_mul ..)] at h

 

theorem add_mul_arr (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h := Tensor.add_mul p h

theorem mul_add_arr (h : C.Arr) (p : f.Par g) :
    h * (f + g) = h * f + h * g := by
  apply (mono_swap h.tgt f.tgt).cancel (by simp) (by simp)
  rw [comp_add _ ((Par.refl h).mul p), swap_nat h f,
      swap_nat_of_tgt (f := h) rfl p.symm.tgt,
      swap_nat_of_tgt (g := f+g) rfl (tgt_add ..), add_mul_arr p, add_comp (p.mul (Par.refl h)), src_add, p.src]

@[simp] theorem zero_mul_arr (X Y : C.Ob) (f : C.Arr) :
    X.zero Y * f = (X*f.src).zero (Y*f.tgt) := by
  have e := add_mul_arr (Par.refl (X.zero Y)) f
  rw [add_zero_arr] at e
  refine ext (by simp) (by simp) fun x => ?_
  have h := congr_apply e x
  rw [add_apply (Par.refl _)] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

@[simp] theorem mul_zero_arr (f : C.Arr) (X Y : C.Ob) :
    f * X.zero Y = (f.src*X).zero (f.tgt*Y) := by
  rw [← swap_conj, zero_mul_arr, zero_comp, comp_zero, Ob.src_swap, Ob.tgt_swap, Ob.src_zero, Ob.tgt_zero]

@[simp] theorem neg_mul_arr (f g : C.Arr) :
    -f * g = -(f * g) := by
  have p : f.Par (-f) := ⟨rfl,rfl⟩
  have e := add_mul_arr p g
  rw [add_neg_arr, zero_mul_arr] at e
  refine ext (by simp) (by simp) fun x => ?_
  have h := congr_apply e.symm x
  rw [add_apply (p.mul (Par.refl g)), zero_apply] at h
  exact add_left_cancel (h.trans (add_neg_cancel _).symm)

@[simp] theorem mul_neg_arr (f g : C.Arr) :
    f * -g = -(f * g) := by
  rw [← swap_conj, neg_mul_arr, neg_comp, comp_neg, src_neg, tgt_neg, swap_conj]

theorem sub_mul_arr (p : f.Par g) (h : C.Arr) :
    (f - g) * h = f * h - g * h := by
  change (f + -g) * h = f * h + -(g * h)
  rw [add_mul_arr (show f.Par (-g) from p), neg_mul_arr]

theorem mul_sub_arr (h : C.Arr) (p : f.Par g) :
    h * (f - g) = h * f - h * g := by
  change h * (f + -g) = h * f + -(h * g)
  rw [mul_add_arr _ (show f.Par (-g) from p), mul_neg_arr]

end Arr

namespace Ob

theorem full_mul_of_bot_left (h : X.full = ⊥) (Y : C.Ob) :
    (X*Y).full = ⊥ := by
  have hx : X.id = X.zero X := (eq_zero_iff_im ⟨rfl, rfl⟩).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hx, zero_mul_arr, im_zero]

theorem full_mul_of_bot_right (X : C.Ob) (h : Y.full = ⊥) :
    (X*Y).full = ⊥ := by
  have hy : Y.id = Y.zero Y := (eq_zero_iff_im ⟨rfl, rfl⟩).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hy, mul_zero_arr, im_zero]

@[simp] theorem full_zero_mul (Y : C.Ob) : (0*Y).full = ⊥ :=
  full_mul_of_bot_left full_zero _

@[simp] theorem full_mul_zero (X : C.Ob) : (X*0).full = ⊥ :=
  full_mul_of_bot_right _ full_zero

section
variable [C.Ab] [C.StrictZero]

instance : MonoidWithZero C.Ob where
  zero_mul Y := StrictZero.eq_zero _ (full_zero_mul Y)
  mul_zero X := StrictZero.eq_zero _ (full_mul_zero X)

@[simp] theorem zero_apart (X : C.Ob) : (0 : C.Ob).Apart X := by
  unfold Apart
  refine On.ext (swap_on ..) ⟨by simp, by simp⟩ ?_
  intro x hx
  simp at hx
  subst x
  simp

@[simp] theorem apart_zero (X : C.Ob) : X.Apart 0 := (zero_apart X).symm

@[simp] theorem central_zero : (0 : C.Ob).Central := zero_apart

end

section
variable [C.Tag]

theorem enter_on (X : C.Ob) (r : ℝ) : (Arr.On (X.enter r) (X) (X.tag r)) :=
  Tag.enter_on ..

@[simp] theorem src_enter (X : C.Ob) (r : ℝ) : (X.enter r).src = X :=
  (enter_on ..).src

@[simp] theorem tgt_enter (X : C.Ob) (r : ℝ) : (X.enter r).tgt = X.tag r :=
  (enter_on ..).tgt

@[simp] theorem iso_enter (X : C.Ob) (r : ℝ) : (X.enter r).Iso := Tag.enter_iso ..
@[simp] theorem epi_enter (X : C.Ob) (r : ℝ) : (X.enter r).Epi := (iso_enter ..).epi
@[simp] theorem mono_enter (X : C.Ob) (r : ℝ) : (X.enter r).Mono := (iso_enter ..).mono

theorem tag_apart (X Y : C.Ob) {r s : ℝ} (h : r ≠ s) :
    (X.tag r).Apart (Y.tag s) := Tag.apart X Y h

end
end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.Biexact --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C : Sheet} [C.Length] [C.Ranked]

theorem Exact.of_rk {f g : C.Arr} (mid : f.tgt = g.src)
    (h : (Arr.comp (g) (f)) = f.src.zero g.tgt) (hl : f.tgt.rk ≤ len f + len g) : Exact f g := by
  refine ⟨mid, eq_of_len ((comp_eq_zero_iff mid).mp h) ?_⟩
  rw [mid, add_comm, ← g.len_add_ker] at hl
  exact le_of_add_le_add_left hl

theorem Ob.flat_of_len [C.Tensor] (X : C.Ob) (c : ℝ)
    (h : ∀ f : C.Arr, len (f * X.id) = len f * c) : X.Flat := by
  intro f g p
  apply Exact.of_rk (by simp [p.mid])
  · rw [← comp_mul_id p.mid, (comp_eq_zero_iff p.mid).mpr p.eq.le]
    simp
  · rw [tgt_mul, tgt_id, ← len_id, id_mul, h, h, h, ← add_mul,
      len_id, p.rk_eq]

theorem biexact_of_len_mul [C.Tensor]
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.Biexact :=
  ⟨fun X => X.flat_of_len _ (h · _)⟩

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {f g : C.Arr} {U V W : C.Cut}

theorem Ob.full_one : (1 : C.Ob).full = 1 := Rectangle.full_one
theorem Ob.full_mul (X Y : C.Ob) : (X*Y).full = X.full * Y.full :=
  Rectangle.full_mul ..

namespace Cut

@[simp] theorem bot_mul_cut (U : C.Cut) : ⊥ * U = ⊥ := Rectangle.bot_mul _
@[simp] theorem mul_bot_cut (U : C.Cut) : U * ⊥ = ⊥ := Rectangle.mul_bot _

theorem sup_mul_cut (U V W : C.Cut) :
    (U ⊔ V) * W = U * W ⊔ V * W := Rectangle.sup_mul ..

theorem mul_sup_cut (U V W : C.Cut) :
    U * (V ⊔ W) = U * V ⊔ U * W := Rectangle.mul_sup ..

instance : MulLeftMono C.Cut :=
  ⟨fun U _ _ h => sup_eq_right.mp ((mul_sup_cut U _ _).symm.trans
    (congrArg (U * ·) (sup_of_le_right h)))⟩

instance : MulRightMono C.Cut :=
  ⟨fun W _ _ h => sup_eq_right.mp ((sup_mul_cut _ _ W).symm.trans
    (congrArg (· * W) (sup_of_le_right h)))⟩

theorem mul_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) : U*V ≤ (X*Y).full :=
  (mul_le_mul' hu hv).trans (full_mul ..).ge

theorem one_le_full : (1 : C.Cut) ≤ (1 : C.Ob).full := full_one.ge

theorem finset_sup_mul {ι : Type*} (s : Finset ι) (U : ι → C.Cut) (V : C.Cut) :
    s.sup U * V = s.sup fun i => U i * V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, sup_mul_cut, ih, Finset.sup_insert]

theorem mul_finset_sup {ι : Type*} (U : C.Cut) (s : Finset ι) (V : ι → C.Cut) :
    U * s.sup V = s.sup fun i => U * V i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, mul_sup_cut, ih, Finset.sup_insert]

end Cut

namespace Arr

theorem map_mul_cut (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (U*V) = f.map U * g.map V :=
  Rectangle.map_mul hu hv

theorem map_mul_id (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    (f * Y.id).map (U*V) = f.map U * V := by
  rw [map_mul_cut hu hv, map_id, inf_of_le_left hv]

theorem map_id_mul (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    (X.id * g).map (U*V) = U * g.map V := by
  rw [map_mul_cut hu hv, map_id, inf_of_le_left hu]

theorem mul_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.comap U * g.comap V ≤ (f*g).comap (U*V) := by
  rw [← map_le_iff_le_comap, map_mul_cut (comap_le_full ..) (comap_le_full ..),
      map_comap, map_comap]
  · exact mul_le_mul' inf_le_right inf_le_right
  rw [src_mul]
  exact mul_le_full (comap_le_full ..) (comap_le_full ..)

theorem im_mul (f g : C.Arr) : (f*g).im = f.im * g.im := by
  rw [im, src_mul, full_mul]
  exact map_mul_cut le_rfl le_rfl

theorem Epi.mul_of_rectangle (hf : f.Epi) (hg : g.Epi) : (f*g).Epi := by
  rw [Epi, im_mul, hf.im, hg.im, tgt_mul, full_mul]

end Arr

namespace Ob

omit [C.Rectangle] in
theorem comap_swap (X Y : C.Ob) (U : C.Cut) :
    (X.swap Y).comap U = (Y.swap X).map U := by
  apply ((mono_swap X Y).map_inj (comap_le_full ..)
    ((map_le_full ..).trans (by simp))).mp
  rw [map_comap, ← map_comp, swap_swap, map_id, (epi_swap ..).im, tgt_swap, inf_comm]

theorem map_swap_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (U*V) = V*U :=
  Rectangle.map_swap hu hv

theorem comap_swap_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (V*U) = U*V := by
  rw [comap_swap, map_swap_mul hv hu]

theorem Apart.commute_cut (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Commute U V := by
  have h := map_swap_mul hu hv
  rwa [p.swap, map_id, inf_of_le_left (mul_le_full hu hv)] at h

end Ob

namespace Arr

omit [C.Rectangle] in
theorem swap_map_comap_mul (f g : C.Arr) (U : C.Cut) :
    (f.src.swap g.src).map ((f*g).comap U) =
      (g*f).comap ((f.tgt.swap g.tgt).map U) := by
  rw [← comap_swap, ← comap_swap, ← comap_comp (by simp), ← comap_comp (by simp),
      swap_nat]

omit [C.Rectangle] in
theorem swap_map_ker_mul (f g : C.Arr) :
    (f.src.swap g.src).map (f*g).ker = (g*f).ker := by
  rw [ker, swap_map_comap_mul, map_bot, comap_bot]

end Arr

 

section
variable [C.FlatRects]

theorem Cut.inf_mul_cut (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V)*W = U*W ⊓ V*W :=
  FlatRects.inf_mul hu hv hw

theorem Cut.mul_inf_cut (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    U*(V ⊓ W) = U*V ⊓ U*W := by
  rw [← map_swap_mul (inf_le_left.trans hv) hu, inf_mul_cut hv hw hu,
      (mono_swap ..).map_inf, map_swap_mul hv hu, map_swap_mul hw hu]

namespace Arr

theorem comap_mul_cut (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U*V) :=
  FlatRects.comap_mul hu hv

theorem mul_comap_cut (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    U * g.comap V = U * g.src.full ⊓ (X.id * g).comap (U*V) := by
  rw [← map_swap_mul (comap_le_full ..) hu, comap_mul_cut hv hu,
      (mono_swap ..).map_inf, map_swap_mul le_rfl hu]
  have h := swap_map_comap_mul g X.id (V*U)
  rw [src_id, tgt_id, map_swap_mul hv hu] at h
  rw [h]

theorem comap_mul_id (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [comap_mul_cut hu le_rfl, inf_of_le_right]
  exact (comap_le_full ..).trans (by rw [src_mul, src_id, full_mul])

theorem comap_id_mul (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [mul_comap_cut le_rfl hv, inf_of_le_right]
  exact (comap_le_full ..).trans (by rw [src_mul, src_id, full_mul])

theorem ker_mul_id (f : C.Arr) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  rw [ker, ker, ← comap_mul_id bot_le, bot_mul_cut]

theorem ker_id_mul (X : C.Ob) (g : C.Arr) :
    (X.id * g).ker = X.full * g.ker := by
  rw [ker, ker, ← comap_id_mul _ bot_le, mul_bot_cut]

end Arr

 
theorem biexact_of_flatRects : C.Biexact where
  flat Y _ _ h :=
    ⟨by rw [tgt_mul, src_mul, tgt_id, src_id, h.mid],
     by rw [im_mul, im_id, h.eq, ker_mul_id]⟩

end

section
variable [C.PureRects]

theorem Cut.exchange (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * Y.full ⊓ X.full * V = U*V :=
  PureRects.exchange hu hv

theorem Cut.mul_inf_mul_cut {U' V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ U'*V' = (U ⊓ U') * (V ⊓ V') := by
  rw [← exchange hu hv, ← exchange hu' hv',
      ← exchange (inf_le_left.trans hu) (inf_le_left.trans hv),
      inf_mul_cut hu hu' le_rfl, mul_inf_cut le_rfl hv hv', inf_inf_inf_comm]

theorem Arr.comap_mul_mul (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) = (f*g).ker ⊔ f.comap U * g.comap V := by
  have h : (f*g).map ((f*g).comap (U*V)) =
      (f*g).map (f.comap U * g.comap V) := by
    rw [map_mul_cut (comap_le_full ..) (comap_le_full ..),
        map_comap, map_comap, map_comap, im_mul,
        mul_inf_mul_cut (im_le_full _) hu (im_le_full _) hv]
  have hh : f.comap U * g.comap V ≤ (f*g).src.full := by
    rw [src_mul]; exact mul_le_full (comap_le_full ..) (comap_le_full ..)
  simpa only [comap_map_of_le (ker_le_comap ..) (comap_le_full ..), comap_map,
      inf_of_le_left hh] using congrArg (f*g).comap h

end

 
theorem inf'_of_local_inf {α β ι : Type*} [SemilatticeInf α] [SemilatticeInf β]
    {T : α} (F : α → β) (h : ∀ x y, x ≤ T → y ≤ T → F (x ⊓ y) = F x ⊓ F y)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α} (hf : ∀ i ∈ s, f i ≤ T) :
    F (s.inf' hs f) = s.inf' hs (fun i => F (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.inf'_singleton, Finset.inf'_singleton]
  | cons i s _ hs ih =>
    have hf' (j) (hj : j ∈ s) := hf j (Finset.mem_cons.mpr (.inr hj))
    rw [Finset.inf'_cons hs, h _ _ (hf i (by simp)), ih hf', Finset.inf'_cons hs]
    obtain ⟨j,hj⟩ := hs
    exact (Finset.inf'_le f hj).trans (hf' j hj)

namespace Cut

variable [C.FlatRects] {ι : Type*} {s : Finset ι}

theorem finset_inf'_mul {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    s.inf' hs U * V = s.inf' hs (fun i => U i * V) :=
  inf'_of_local_inf (· * V) (fun _ _ h k => inf_mul_cut h k hv) hs hu

theorem mul_finset_inf' {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    U * s.inf' hs V = s.inf' hs (fun i => U * V i) :=
  inf'_of_local_inf (U * ·) (fun _ _ h k => mul_inf_cut hu h k) hs hv

end Cut
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Cut Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {U V W : C.Cut} {X Y : C.Ob}

theorem ProductLength.ofArr [C.Reg] (h1 : len (1 : C.Arr) = 1)
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.ProductLength where
  len_one := by
    rw [← Ob.full_one, Ob.len_full, ← Ob.len_id, Ob.id_one, h1]
  len_mul hu hv := by
    rw [← Ob.im_incl hu, ← Ob.im_incl hv, ← im_mul, len_im, h, len_im, len_im]

variable [C.ProductLength]

theorem Cut.len_one : len (1 : C.Cut) = 1 := ProductLength.len_one
theorem Cut.len_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (U * V) = len U * len V := ProductLength.len_mul hu hv

theorem Ob.rk_one : (1 : C.Ob).rk = 1 := by
  rw [← len_full, full_one, Cut.len_one]

theorem Ob.rk_mul (X Y : C.Ob) : (X * Y).rk = X.rk * Y.rk := by
  rw [← len_full, full_mul, Cut.len_mul le_rfl le_rfl, len_full, len_full]

theorem Arr.len_one : len (1 : C.Arr) = 1 := by
  rw [← Ob.id_one, Ob.len_id, Ob.rk_one]

theorem Arr.len_mul (f g : C.Arr) : len (f * g) = len f * len g := by
  rw [← len_im, im_mul, Cut.len_mul f.im_le_full g.im_le_full, len_im, len_im]

namespace Cut

theorem gap_mul_right (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    gap (U * W) (V * W) = gap U V * len W := by
  rw [gap_eq_sup, ← sup_mul_cut, Cut.len_mul (sup_le hu hv) hw,
    Cut.len_mul hv hw, gap_eq_sup, sub_mul]

theorem gap_mul_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    gap (U * V) (U * W) = len U * gap V W := by
  rw [gap_eq_sup, ← mul_sup_cut, Cut.len_mul hu (sup_le hv hw),
    Cut.len_mul hu hw, gap_eq_sup, mul_sub]

theorem dist_mul_right (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    dist (U * W) (V * W) = dist U V * len W := by
  rw [dist_eq, d1_eq, gap_mul_right hu hv hw, gap_mul_right hv hu hw,
    dist_eq, d1_eq, add_mul]

theorem dist_mul_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    dist (U * V) (U * W) = len U * dist V W := by
  rw [dist_eq, d1_eq, gap_mul_left hu hv hw, gap_mul_left hu hw hv,
    dist_eq, d1_eq, mul_add]

end Cut

variable [C.Ranked]

theorem ProductLength.biexact : C.Biexact :=
  biexact_of_len_mul Arr.len_mul

theorem ProductLength.flatRects : C.FlatRects where
  inf_mul hu hv hw := by
    apply eq_of_len_eq
    · exact le_inf (mul_le_mul' inf_le_left le_rfl) (mul_le_mul' inf_le_right le_rfl)
    · have h := gap_mul_right hu hv hw
      rw [gap_eq, gap_eq, sub_mul, ← Cut.len_mul hu hw] at h
      rw [Cut.len_mul (inf_le_left.trans hu) hw]
      exact (sub_right_inj.mp h).symm
  comap_mul {f Y U V} hu hv := by
    apply eq_of_len_eq
    · refine le_inf (mul_le_mul' (f.comap_le_full _) le_rfl) ?_
      simpa [Ob.comap_id, inf_of_le_left hv] using mul_le_comap_mul f Y.id U V
    · have hs : f.src.full * V ≤ (f * Y.id).src.full := by
        rw [src_mul, Ob.src_id]; exact mul_le_full le_rfl hv
      have h := (f * Y.id).gap_map hs (U * V)
      rw [map_mul_id le_rfl hv, gap_mul_right (map_le_full ..) hu hv,
        f.gap_map le_rfl, gap_eq, gap_eq, inf_of_le_right (f.comap_le_full _),
        sub_mul, ← Cut.len_mul le_rfl hv] at h
      rw [Cut.len_mul (f.comap_le_full _) hv]
      exact sub_right_inj.mp h

end Conjectures.Bsd.SeedC03.Sheet

end
