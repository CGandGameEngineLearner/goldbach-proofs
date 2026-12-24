import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced
import Conjectures.Bsd.ClosureC08OptimizerTheory.M08_GeomPress
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST
import Conjectures.Bsd.ClosureC08OptimizerTheory.M10_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M11_Wave

/-!
Auto-ported bundle `M12_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]

@[simp] theorem _s_mul_le_full {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) : U * V ≤ (X * Y).full := Cut.mul_le_full hu hv
@[simp] theorem _s_cross_le_full {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) : Ob.cross X Y U V ≤ (X * Y).full := sup_le (Cut.mul_le_full hu le_rfl) (Cut.mul_le_full le_rfl hv)
@[simp] theorem _s_comap_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) (U : C.Cut) : (f * g).comap U ≤ (f.src * g.src).full := by rw [← Arr.src_mul]; exact Arr.comap_le_full ..
@[simp] theorem _s_im_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) : (f * g).im ≤ (f.tgt * g.tgt).full := by rw [← Arr.tgt_mul]; exact Arr.im_le_full ..
@[simp] theorem _s_map_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) (U : C.Cut) : (f * g).map U ≤ (f.tgt * g.tgt).full := by rw [← Arr.tgt_mul]; exact Arr.map_le_full ..
@[simp] theorem _s_ker_le_mul {C : Sheet} [C.Tensor] (f g : C.Arr) : (f * g).ker ≤ (f.src * g.src).full := by rw [← Arr.src_mul]; exact Arr.ker_le_full ..
@[simp] theorem _s_im_le_of_tgt {C : Sheet} {f : C.Arr} {B : C.Ob} (h : f.tgt = B) : f.im ≤ B.full := h ▸ Arr.im_le_full f
@[simp] theorem _s_ker_le_of_src {C : Sheet} {f : C.Arr} {A : C.Ob} (h : f.src = A) : f.ker ≤ A.full := h ▸ Arr.ker_le_full f
@[simp] theorem _s_map_le_of_tgt {C : Sheet} {f : C.Arr} {B : C.Ob} (U : C.Cut) (h : f.tgt = B) : f.map U ≤ B.full := h ▸ Arr.map_le_full f U
@[simp] theorem _s_comap_le_of_src {C : Sheet} {f : C.Arr} {A : C.Ob} (U : C.Cut) (h : f.src = A) : f.comap U ≤ A.full := h ▸ Arr.comap_le_full f U
@[simp] theorem _s_dom_one {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] : F.Dom 1 := F.dom_one
@[simp] theorem _s_dom_mul {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.dom_mul d e
@[simp] theorem _s_dom_sub {C D : Sheet} [C.Reg] (F : C.Map D) [F.ClosedSub] {X : C.Ob} (d : F.Dom X) (U : C.Cut) : F.Dom (X.sub U) := F.dom_sub d U
@[simp] theorem _s_dom_quot {C D : Sheet} [C.Coker] (F : C.Map D) [F.ClosedQuot] {X : C.Ob} (d : F.Dom X) (U : C.Cut) : F.Dom (X.quot U) := F.dom_quot d U
@[simp] theorem _s_cut_le_full {C D : Sheet} (F : C.Map D) [F.PP] {X : C.Ob} {U : C.Cut} (d : F.Dom X) (hu : U ≤ X.full) : F.cut U ≤ (F.ob X).full := F.cut_le_full d hu
@[simp] theorem _s_link_cut_le_full {C D : Sheet} (F : C.Map D) [F.PP] (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := l.cut_le_full U
@[simp] theorem _s_unit_epi {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] : F.unit.Epi := F.iso_unit.epi
@[simp] theorem _s_unit_mono {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] : F.unit.Mono := F.iso_unit.mono
@[simp] theorem _s_split_epi {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Epi := (F.iso_split d e).epi
@[simp] theorem _s_split_mono {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] {X Y : C.Ob} (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Mono := (F.iso_split d e).mono
@[simp] theorem _s_inf_le_full_l {C : Sheet} {X : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) : U ⊓ V ≤ X.full := inf_le_left.trans hu
@[simp] theorem _s_inf_le_full_r {C : Sheet} {X : C.Ob} {U V : C.Cut} (hv : V ≤ X.full) : U ⊓ V ≤ X.full := inf_le_right.trans hv
@[simp] theorem _s_flat_biexact {C : Sheet} [C.Tensor] [C.Biexact] (X : C.Ob) : X.Flat := Ob.flat X
@[simp] theorem _s_comp_id_eq {C : Sheet} (f : C.Arr) (X : C.Ob) (h : f.src = X) : Arr.comp f X.id = f := Arr.comp_id h
@[simp] theorem _s_id_comp_eq {C : Sheet} (f : C.Arr) (X : C.Ob) (h : f.tgt = X) : Arr.comp X.id f = f := Arr.id_comp h
@[simp] theorem _s_sat_le {W : Conjectures.Bsd.SeedC03.Coh} {A : W.C.Ob} {X : W.G.Cut} (h : W.Reg A X) : W.sat A X ≤ A.full := h.sat_le


 
class TensorDomain (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y} : P X → P Y → P (X * Y)

instance : TensorDomain (C := C) (fun _ => True) := ⟨trivial, fun _ _ => trivial⟩
instance (F : C.Map D) [F.Sym] : TensorDomain F.Dom := ⟨F.dom_one, F.dom_mul⟩

namespace Map

section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]

instance : (inclusion P).Sym where
  dom_one := TensorDomain.one (P := P)
  dom_mul := TensorDomain.mul (P := P)
  unit := 1
  split X Y := (X * Y).id
  unit_on := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_on _ _ := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  unit_iso := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_iso _ _ _ _ := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_one_mul _ _ := by rw [Arr.comp_id (by simp), Monoid.one_mul]
  split_mul_one _ _ := by rw [Arr.comp_id (by simp), Monoid.mul_one]
  split_assoc _ _ _ _ _ _ := by simp [← id_mul, mul_assoc]
  natural _ _ _ _ _ _ := by simp [Arr.comp_id, Arr.id_comp]
  swap _ _ _ _ := by simp [Arr.comp_id, Arr.id_comp]

@[simp] theorem inclusion_unit : (inclusion P).unit = 1 := rfl
@[simp] theorem inclusion_split (X Y) : (inclusion P).split X Y = (X * Y).id := rfl

instance : (inclusion P).StrictMul where
  unit_one := rfl
  split_id _ _ _ _ := rfl

omit [TensorDomain P] in
instance [C.Tag] : (inclusion P).StrictTag where
  enter _ _ _ := rfl

instance [C.Tag] [C.Ab] : (inclusion P).Strict where

instance [C.Rectangle] : (inclusion P).Rect where
  split_cut _ _ _ _ _ _ _ _ := by
    simp only [inclusion_split, inclusion_cut]
    focus (rewrite [map_id, inf_eq_left.mpr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

variable {X Y : C.Ob}

section
variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

private theorem dom_ob_one : G.Dom (F.ob 1) := by
  simpa [F.src_unit] using (G.dom_iso_iff F.iso_unit).mpr (by simpa [F.tgt_unit] using G.dom_one)

private theorem dom_ob_mul (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    G.Dom (F.ob (X * Y)) := by
  simpa [F.src_split] using (G.dom_iso_iff (F.iso_split d.1 e.1)).mpr (by simpa [F.tgt_split] using G.dom_mul d.2 e.2)

private theorem unit_link :
    (Arr.comp (G.unit) (G.arr F.unit)) = (G.link (F.ob 1)).arr 1 F.unit := by
  symm
  apply Link.arr_eq _ _ (by rw [F.src_unit, G.src_link (dom_ob_one G F)]) (by simp [G.tgt_link (dom_ob_one G F)])
  focus (rewrite [G.iso_link (dom_ob_one G F), comp_id, Link.iso_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

private theorem split_link (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) =
    (G.link (F.ob (X * Y))).arr (G.link (F.ob X) * G.link (F.ob Y)) (F.split X Y) := by
  symm
  apply Link.arr_eq _ _ (by rw [F.src_split, G.src_link (dom_ob_mul G F d e)]) (by simp [G.tgt_link (dom_ob_mul G F d e)])
  focus (rewrite [G.iso_link (dom_ob_mul G F d e), comp_id, G.iso_mul_link d.2 e.2]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

omit [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] in
private theorem comp_id_link_aux (d : (G.comp F).Dom X) :
    ((G.comp F).ob X).id = (G.link (F.ob X)).arr (G.link (F.ob X)) (F.ob X).id := by
  focus (rewrite [Link.arr_id_of, tgt_link, comp_ob]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance : (G.comp F).Sym where
  dom_one := ⟨F.dom_one, dom_ob_one G F⟩
  dom_mul d e := ⟨F.dom_mul d.1 e.1, dom_ob_mul G F d e⟩
  unit := (Arr.comp (G.unit) (G.arr F.unit))
  split X Y := (Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y)))
  unit_on := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  split_on _ _ := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  unit_iso := Arr.Iso.comp G.iso_unit (G.iso_arr F.iso_unit (by rw [F.src_unit]; exact dom_ob_one G F)) (by simp [F.tgt_unit, G.src_unit])
  split_iso X Y d e := Arr.Iso.comp (G.iso_split d.2 e.2) (G.iso_arr (F.iso_split d.1 e.1) (by rw [F.src_split]; exact dom_ob_mul G F d e)) (by simp [F.tgt_split, G.src_split])
  split_one_mul X d := by
    have hd1 : (G.comp F).Dom 1 := ⟨F.dom_one, dom_ob_one G F⟩
    focus (rewrite [unit_link, comp_id_link_aux G F d, ← Link.arr_mul, split_link G F hd1 d, ← Link.arr_comp,
      F.split_one_mul d.1, Monoid.one_mul, Monoid.one_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hd1 | exact dom_ob_one G F | exact dom_ob_mul G F hd1 d | (simp [G.src_link (dom_ob_mul G F hd1 d), G.src_link (dom_ob_one G F), G.src_link d.2, F.src_split, F.tgt_split, F.src_unit, F.tgt_unit]; done) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  split_mul_one X d := by
    have hd1 : (G.comp F).Dom 1 := ⟨F.dom_one, dom_ob_one G F⟩
    focus (rewrite [unit_link, comp_id_link_aux G F d, ← Link.arr_mul, split_link G F d hd1, ← Link.arr_comp,
      F.split_mul_one d.1, Monoid.mul_one, Monoid.mul_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hd1 | exact dom_ob_one G F | exact dom_ob_mul G F d hd1 | (simp [G.src_link (dom_ob_mul G F d hd1), G.src_link (dom_ob_one G F), G.src_link d.2, F.src_split, F.tgt_split, F.src_unit, F.tgt_unit]; done) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  split_assoc X Y Z d e k := by
    have hxy : (G.comp F).Dom (X * Y) := ⟨F.dom_mul d.1 e.1, dom_ob_mul G F d e⟩
    have hyz : (G.comp F).Dom (Y * Z) := ⟨F.dom_mul e.1 k.1, dom_ob_mul G F e k⟩
    focus (rewrite [split_link G F hxy k, split_link G F d hyz, split_link G F d e, split_link G F e k, comp_id_link_aux G F d, comp_id_link_aux G F k,
      ← Link.arr_mul, ← Link.arr_mul, ← Link.arr_comp, ← Link.arr_comp,
      F.split_assoc, Semigroup.mul_assoc, Semigroup.mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hxy | exact hyz | exact dom_ob_mul G F hxy k | exact dom_ob_mul G F d hyz | exact dom_ob_mul G F d e | exact dom_ob_mul G F e k | (simp [Arr.on_iff, G.src_link (dom_ob_mul G F hxy k), G.src_link (dom_ob_mul G F d hyz), G.src_link (dom_ob_mul G F d e), G.src_link (dom_ob_mul G F e k), G.src_link d.2, G.src_link e.2, G.src_link k.2, G.src_link hxy.2, G.src_link hyz.2, F.src_split, F.tgt_split]; done) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  natural f g d e k v := by
    have hds := dom_ob_mul G F d k
    have hdt := dom_ob_mul G F e v
    focus (rewrite [comp_arr, comp_arr, comp_arr, ← comp_assoc, G.split_nat_src, tgt_arr, tgt_arr,
      comp_assoc, comp_assoc, ← G.arr_comp, ← G.arr_comp, F.split_nat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simpa [F.src_mul] using hds) | (simpa [F.tgt_mul] using hdt) | (simpa [F.src_split] using hds) | (simpa [F.tgt_split] using G.dom_mul d.2 k.2) | (simpa [F.tgt_split] using G.dom_mul e.2 v.2) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  swap X Y d e := by
    have hd1 := dom_ob_mul G F d e
    have hd2 := dom_ob_mul G F e d
    focus (rewrite [comp_ob, comp_ob, comp_arr, ← comp_assoc, G.split_swap, comp_assoc, comp_assoc,
      ← G.arr_comp, ← G.arr_comp, F.split_swap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simpa [Ob.src_swap] using hd1) | (simpa [Ob.tgt_swap] using hd2) | (simpa [F.src_split] using hd1) | (simpa [F.tgt_split] using G.dom_mul d.2 e.2) | (simpa [F.tgt_split] using G.dom_mul e.2 d.2) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comp_unit : (G.comp F).unit = (Arr.comp (G.unit) (G.arr F.unit)) := rfl
theorem comp_split (X Y) :
    (G.comp F).split X Y = (Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) := rfl

instance [F.StrictMul] [G.StrictMul] : (G.comp F).StrictMul where
  unit_one := by focus (rewrite [comp_unit, unit_eq_one, unit_eq_one, arr_one, comp_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  split_id _ _ d e := by
    rw [comp_split, F.split_id d.1 e.1, G.split_id d.2 e.2,
      G.arr_id (G.dom_mul d.2 e.2), G.ob_mul d.2 e.2, id_comp (tgt_id _)]
    rfl

omit [F.Sym] [G.Sym] in
instance [C.Tag] [D.Tag] [E.Tag] [F.StrictTag] [G.StrictTag] :
    (G.comp F).StrictTag where
  enter _ _ _ := by focus (rewrite [comp_arr, F.arr_enter, G.arr_enter, comp_ob]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance [C.Tag] [D.Tag] [E.Tag] [C.Ab] [D.Ab] [E.Ab]
    [F.PP] [G.PP] [F.Strict] [G.Strict] : (G.comp F).Strict where

end

 

variable [C.Rectangle] [D.Rectangle] (F : C.Map D) [F.Sym] [F.PP] {U V : C.Cut}

theorem split_cut [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  Rect.split_cut _ _ d e _ _ u v

theorem unit_cut : F.unit.map (F.cut 1) = 1 := by
  focus (rewrite [← full_one, cut_full, map_full, Epi.im, tgt_unit, full_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Link
variable {F}

theorem cut_one : (1 : F.Link).cut 1 = 1 := by
  rw [cut_eq _ (by simp [Ob.full_one]), iso_one, unit_cut]

theorem cut_mul [F.Rect] (l m : F.Link) (u : U ≤ l.src.full) (v : V ≤ m.src.full) :
    (l * m).cut (U * V) = l.cut U * m.cut V := by
  focus (rewrite [cut_eq, cut_eq, cut_eq, iso_mul, map_comp, split_cut, map_mul_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

theorem cut_one [F.StrictMul] : F.cut 1 = 1 := by
  focus (rewrite [← full_one, cut_full, ob_one, full_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cut_mul_of [F.StrictMul] [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  focus (rewrite [← F.split_cut d e, split_id, ← F.ob_mul, map_id, inf_eq_left.mpr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem cut_mul [F.StrictMul] [F.Rect] [F.Total] (U V : C.Cut) :
    F.cut (U * V) = F.cut U * F.cut V := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [Cut.sup_mul_cut, cut_sup, h, k, cut_sup, Cut.sup_mul_cut]
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [Cut.mul_sup_cut, cut_sup, h, k, cut_sup, Cut.mul_sup_cut]
    | single Y V v => exact F.cut_mul_of (F.dom_all X) (F.dom_all Y) u v

theorem split_cut_im {f g : C.Arr}
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (F.split f.tgt g.tgt).map (F.cut (f.im * g.im)) = F.cut f.im * F.cut g.im := by
  focus (rewrite [← im_mul, cut_im, ← im_comp, ← split_nat, Epi.im_comp, im_mul, cut_im, cut_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (priority := 100) [C.Reg] [F.ClosedSub] : F.Rect where
  split_cut X Y _ _ U V u v := by
    rw [← im_incl u, ← im_incl v]
    simpa only [tgt_incl] using F.split_cut_im (f := X.incl U) (g := Y.incl V)
      (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance [E.Rectangle] (G : D.Map E) [G.Sym] [G.PP] [F.Rect] [G.Rect] :
    (G.comp F).Rect where
  split_cut X Y d e U V u v := by
    have k : G.Dom (F.ob (X * Y)) := ((G.comp F).dom_mul d e).2
    have t : F.cut (U * V) ≤ (F.split X Y).src.full := by rw [src_split]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
    focus (rewrite [comp_split, map_comp, comp_cut, ← G.cut_map, F.split_cut, G.split_cut, comp_cut,
      comp_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Map

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y Z W : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem iso_plus_linkT (X : C.Ob) (Y : C.Ob) : ((HasPlus.plus (F.link X) (F.link Y))).iso = F.addator X Y :=
  F.iso_plus_link (F.dom_all _) (F.dom_all _)

theorem link_plusT (X : C.Ob) (Y : C.Ob) [F.StrictAdd] : F.link ((HasPlus.plus (X) (Y))) = (HasPlus.plus (F.link X) (F.link Y)) :=
  F.link_plus (F.dom_all _) (F.dom_all _)

theorem addator_pairT (h : f.src = g.src) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) :=
  F.addator_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem copair_addatorT (h : f.tgt = g.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g)) (F.addator f.src g.src)) = F.arr (f.copair g) :=
  F.copair_addator h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem addator_plusT (f : C.Arr) (g : C.Arr) :
    (Arr.comp (F.addator f.tgt g.tgt) (F.arr ((HasPlus.plus (f) (g))))) = (Arr.comp (((HasPlus.plus (F.arr f) (F.arr g)))) (F.addator f.src g.src)) :=
  F.addator_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

section
variable [F.StrictAdd]

theorem arr_pairT (h : f.src = g.src) : F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.arr_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_copairT (h : f.tgt = g.tgt) : F.arr (f.copair g) = (F.arr f).copair (F.arr g) :=
  F.arr_copair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_plusT (f : C.Arr) (g : C.Arr) : F.arr ((HasPlus.plus (f) (g))) = (HasPlus.plus (F.arr f) (F.arr g)) :=
  F.arr_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

end

variable [C.Tensor] [D.Tensor]

section
variable [F.Sym]

theorem iso_splitT (X : C.Ob) (Y : C.Ob) : (F.split X Y).Iso :=
  F.iso_split (F.dom_all _) (F.dom_all _)

theorem split_one_mulT (X : C.Ob) : (Arr.comp (F.unit * (F.ob X).id) (F.split 1 X)) = (F.ob X).id :=
  F.split_one_mul (F.dom_all _)

theorem split_mul_oneT (X : C.Ob) : (Arr.comp ((F.ob X).id * F.unit) (F.split X 1)) = (F.ob X).id :=
  F.split_mul_one (F.dom_all _)

theorem split_assocT (X : C.Ob) (Y : C.Ob) (Z : C.Ob) :
    (Arr.comp (F.split X Y * (F.ob Z).id) (F.split (X * Y) Z)) = (Arr.comp ((F.ob X).id * F.split Y Z) (F.split X (Y * Z))) :=
  F.split_assoc (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_natT (f : C.Arr) (g : C.Arr) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  F.split_nat (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_onT (hf : (Arr.On (f) (X) (Y))) (hg : (Arr.On (g) (Z) (W))) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Z)) = (Arr.comp (F.split Y W) (F.arr (f * g))) :=
  F.split_nat_on hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_srcT (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  F.split_nat_src hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_tgtT (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split X Y) (F.arr (f * g))) :=
  F.split_nat_tgt hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_swapT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y)) = (Arr.comp (F.split Y X) (F.arr (X.swap Y))) :=
  F.split_swap (F.dom_all _) (F.dom_all _)

theorem iso_mul_linkT (X : C.Ob) (Y : C.Ob) : (F.link X * F.link Y).iso = F.split X Y :=
  F.iso_mul_link (F.dom_all _) (F.dom_all _)

section
variable [C.Rectangle] [D.Rectangle] [F.PP]

theorem split_cutT [F.Rect] (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  F.split_cut (F.dom_all _) (F.dom_all _) u v

end

variable [F.StrictMul]

theorem split_idT (X : C.Ob) (Y : C.Ob) : F.split X Y = (F.ob X * F.ob Y).id :=
  F.split_id (F.dom_all _) (F.dom_all _)

theorem ob_mulT (X : C.Ob) (Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y :=
  F.ob_mul (F.dom_all _) (F.dom_all _)

theorem arr_mulT (f : C.Arr) (g : C.Arr) : F.arr (f * g) = F.arr f * F.arr g :=
  F.arr_mul (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_swapT (X : C.Ob) (Y : C.Ob) : F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) :=
  F.arr_swap (F.dom_all _) (F.dom_all _)

theorem apart_obT (h : X.Apart Y) : (F.ob X).Apart (F.ob Y) :=
  F.apart_ob (F.dom_all _) (F.dom_all _) h

theorem link_mulT (X : C.Ob) (Y : C.Ob) : F.link (X * Y) = F.link X * F.link Y :=
  F.link_mul (F.dom_all _) (F.dom_all _)

end

variable [C.Tag] [D.Tag] [F.StrictTag]

theorem arr_enterT (X : C.Ob) (r : ℝ) : F.arr (X.enter r) = (F.ob X).enter r :=
  F.arr_enter (F.dom_all _) r

theorem ob_tagT (X : C.Ob) (r : ℝ) : F.ob (X.tag r) = (F.ob X).tag r :=
  F.ob_tag (F.dom_all _) r

theorem link_tagT (X : C.Ob) (r : ℝ) : F.link (X.tag r) = (F.link X).tag r :=
  F.link_tag (F.dom_all _) r

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob Cut

variable {C : Sheet} [C.Tensor]
  {f g : C.Arr} {X Y : C.Ob} {U V W : C.Cut}

namespace Reg

variable [C.Reg]

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.incl U * Y.incl V).im

variable (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi)
include e

theorem product_im (hf : f.tgt = X) (hg : g.tgt = Y) :
    product X Y f.im g.im = (f*g).im := by
  obtain ⟨u,t,a,c⟩ :=
    (mono_incl X f.im).exists_epi_over (f := f) (by rw [hf, Ob.tgt_incl]) (im_incl (by rw [← hf]; exact f.im_le_full)).symm
  obtain ⟨v,s,b,d⟩ :=
    (mono_incl Y g.im).exists_epi_over (f := g) (by rw [hg, Ob.tgt_incl]) (im_incl (by rw [← hg]; exact g.im_le_full)).symm
  conv => rhs; rw [← c, ← d]
  focus (rewrite [comp_mul_comp, (e _ _ a b).im_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

omit [C.Tensor] e in
private theorem _exists_im (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
  ⟨_,tgt_incl X U,im_incl hu⟩

def template : C.RectTemplate where
  op := product
  unit {X U} hu := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    focus (rewrite [← im_id, product_im e, id_one, mul_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  assoc {X Y Z U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    obtain ⟨g,tg,rfl⟩ := _exists_im hv
    obtain ⟨h,th,rfl⟩ := _exists_im hw
    focus (rewrite [product_im e, product_im e, product_im e, product_im e, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  full X Y := by
    focus (rewrite [← im_id X, ← im_id Y, product_im e, ← id_mul, im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  sup {X Y U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    obtain ⟨g,tg,rfl⟩ := _exists_im hv
    obtain ⟨h,th,rfl⟩ := _exists_im hw
    focus (rewrite [← im_copair, product_im e, product_im e, product_im e, im_copair_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

  map {f g U V} hu hv := by
    obtain ⟨u,tu,rfl⟩ : ∃ u : C.Arr, u.tgt = _ ∧ u.im = U := ⟨_, Ob.tgt_incl _ _, Ob.im_incl hu⟩
    obtain ⟨v,tv,rfl⟩ : ∃ v : C.Arr, v.tgt = _ ∧ v.im = V := ⟨_, Ob.tgt_incl _ _, Ob.im_incl hv⟩
    focus (rewrite [product_im e, ← im_comp, ← im_comp, ← im_comp, product_im e, comp_mul_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  swap {X Y U V} hu hv := by
    obtain ⟨f,tf,rfl⟩ := _exists_im hu
    obtain ⟨g,tg,rfl⟩ := _exists_im hv
    focus (rewrite [product_im e, ← im_comp, swap_nat_of_tgt, product_im e, (epi_swap ..).im_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Reg

 

def regRectangleOfEpi [C.Reg]
    (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi) : C.Rectangle :=
  (Reg.template e).rectangle

 

def regRectangle (C : Sheet) [C.Tensor] [C.RightExact] [C.Reg] : C.Rectangle :=
  regRectangleOfEpi fun _ _ => Epi.mul

namespace Rectangle

 
def mul (r : C.Rectangle) (U V : C.Cut) : C.Cut :=
  let := r
  U * V

theorem ext (r s : C.Rectangle)
    (h : ∀ (X Y : C.Ob) (U V : C.Cut), U ≤ X.full → V ≤ Y.full →
      r.mul U V = s.mul U V) : r = s := by
  suffices hc : @Rectangle.cutMonoid _ _ r = @Rectangle.cutMonoid _ _ s by
    cases r; cases s; cases hc; rfl
  apply Monoid.ext
  funext U V
  induction U using induction_sup with
  | sup A B ih ik =>
    exact (@Rectangle.sup_mul _ _ r A B V).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
      (@Rectangle.sup_mul _ _ s A B V).symm)
  | single X U hu =>
    induction V using induction_sup with
    | sup A B ih ik =>
      exact (@Rectangle.mul_sup _ _ r U A B).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
        (@Rectangle.mul_sup _ _ s U A B).symm)
    | single Y V hv => exact h _ _ _ _ hu hv

instance [C.Reg] : Subsingleton C.Rectangle where
  allEq r s := by
    apply ext
    intro X Y U V hu hv
    obtain ⟨f,_,rfl⟩ : ∃ f : C.Arr, f.tgt = X ∧ f.im = U := ⟨X.incl U, Ob.tgt_incl X U, Ob.im_incl hu⟩
    obtain ⟨g,_,rfl⟩ : ∃ g : C.Arr, g.tgt = Y ∧ g.im = V := ⟨Y.incl V, Ob.tgt_incl Y V, Ob.im_incl hv⟩
    exact (@im_mul _ _ r f g).symm.trans (@im_mul _ _ s f g)

end Rectangle

omit [C.Tensor] in
theorem Arr.comap_im_via_ker (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext; intro x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,_,e⟩ := mem_im.mp hy
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨zip_mem .., ?_⟩, ?_⟩
    · rw [copair_zip rfl rfl t, map_neg, e, add_neg_cancel]
    · rw [fst_zip, id_apply hx]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fst_mem .., ?_⟩
    obtain ⟨_,e⟩ := mem_ker.mp hz
    rw [copair_apply t, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact neg_mem _ (apply_mem_im ..)

variable [C.Reg] [C.Rectangle]

theorem Ob.Flat.ker_mul_id (s : Y.Flat) (f : C.Arr) :
    (f * Y.id).ker = f.ker * Y.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))⟩
  rw [← (s p).eq, im_mul, p.eq, im_id]

theorem Ob.Flat.ker_id_mul (s : Y.Flat) (f : C.Arr) :
    (Y.id * f).ker = Y.full * f.ker := by
  rw [← swap_map_ker_mul, s.ker_mul_id, src_id]
  focus (rewrite [map_swap_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Ob.Flat

theorem comap_mul_id (s : Y.Flat) (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  obtain ⟨g,t,rfl⟩ : ∃ g : C.Arr, g.tgt = f.tgt ∧ g.im = U := ⟨f.tgt.incl U, Ob.tgt_incl f.tgt U, Ob.im_incl hu⟩
  have h : g.im * Y.full = (g * Y.id).im := by rw [im_mul, im_id]
  focus (rewrite [h, comap_im_via_ker t.symm, ← map_mul_id _ le_rfl, ← s.ker_mul_id,
       copair_mul rfl rfl (src_id _) t.symm, ← fst_plusMul, map_comp,
       ker_comp, (epi_plusMul ..).map_comap, comap_im_via_ker]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff, Arr.ker_le_full]; done))))
  simpa [Ob.src_fst] using (f.copair g).ker_le_full

theorem comap_id_mul (s : X.Flat) (hu : U ≤ f.tgt.full) :
    (X.id * f).comap (X.full * U) = X.full * f.comap U := by
  have h := swap_map_comap_mul f X.id (U * X.full)
  rw [s.comap_mul_id hu, src_id, tgt_id, map_swap_mul (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) le_rfl,
      map_swap_mul hu le_rfl] at h
  exact h.symm

theorem inf_mul_full (s : Y.Flat) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  obtain ⟨f,t,rfl⟩ : ∃ f : C.Arr, f.tgt = X ∧ f.im = U := ⟨X.incl U, Ob.tgt_incl X U, Ob.im_incl hu⟩
  focus (rewrite [← map_comap, ← map_mul_id _ le_rfl, ← s.comap_mul_id, map_comap, im_mul, im_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem full_mul_inf (s : X.Flat) (hu : U ≤ Y.full) (hv : V ≤ Y.full) :
    X.full * (U ⊓ V) = X.full * U ⊓ X.full * V := by
  rw [← map_swap_mul (inf_le_left.trans hu) le_rfl, s.inf_mul_full hu hv,
      (mono_swap ..).map_inf, map_swap_mul hu le_rfl, map_swap_mul hv le_rfl]

end Ob.Flat

omit [C.Reg] in
theorem Arr.map_id_mul_full (g : C.Arr) (hu : U ≤ X.full) :
    (X.id * g).map (U * g.src.full) = U * g.im := by
  rw [map_id_mul hu le_rfl, map_full rfl]

omit [C.Reg] in
theorem Arr.map_mul_id_full (f : C.Arr) (hv : V ≤ Y.full) :
    (f * Y.id).map (f.src.full * V) = f.im * V := by
  rw [map_mul_id le_rfl hv, map_full rfl]

theorem Arr.inf_mul_im (s : g.src.Flat) (m : (X.id * g).Mono)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V)*g.im = U*g.im ⊓ V*g.im := by
  rw [← map_id_mul_full g (inf_le_left.trans hu),
      s.inf_mul_full hu hv, m.map_inf, map_id_mul_full g hu, map_id_mul_full g hv]

theorem Arr.comap_mul_im (s : g.src.Flat) (m : (f.tgt.id * g).Mono)
    (hu : U ≤ f.tgt.full) :
    f.comap U * g.im =
      f.src.full * g.im ⊓ (f * g.tgt.id).comap (U * g.im) := by
  have h : f.src.full * g.im = (f.src.id * g).im := by rw [im_mul, im_id]
  focus (rewrite [h, ← map_comap, ← comap_comp, cylinder_comm, comap_comp,
       ← map_id_mul_full g hu, m.comap_map, s.comap_mul_id, map_id_mul_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance [C.Biexact] : C.FlatRects where
  inf_mul {X Y U V W} hu hv hw := by
    rw [← im_incl hw]
    exact inf_mul_im (Ob.flat _) ((Ob.flat _).mono_id_mul (Ob.mono_incl ..)) hu hv
  comap_mul {f Y U V} hu hv := by
    rw [← im_incl hv, comap_mul_im (Ob.flat _) ((Ob.flat _).mono_id_mul (Ob.mono_incl ..)) hu, tgt_incl]

omit [C.Reg] in
theorem pureRects_of_coker [C.Coker] [C.FlatRects] : C.PureRects where
  exchange {X Y U V} hu hv := by
    have h := comap_mul_cut (f := X.proj U) bot_le hv
    rw [comap_bot, bot_mul_cut, comap_bot, ker_mul_id, ker_proj hu, src_proj] at h
    exact (inf_comm ..).trans h.symm

instance [C.Biexact] [C.Coker] : C.PureRects := pureRects_of_coker

omit [C.Reg] in
theorem Arr.ker_mul_le (f g : C.Arr) :
    f.ker * g.src.full ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g ⊥ g.tgt.full
  rwa [comap_full rfl, bot_mul_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem Arr.mul_ker_le (f g : C.Arr) :
    f.src.full * g.ker ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g f.tgt.full ⊥
  rwa [comap_full rfl, mul_bot_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem rightExact_of_ker_mul_id
    (h : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).ker ≤ g.ker * X.full) :
    C.RightExact where
  epi X _ e := e.mul_of_rectangle X.epi_id
  exact X f g p e := by
    refine ⟨by simp [p.mid], ?_⟩
    rw [im_mul, p.eq, im_id]
    exact le_antisymm (ker_mul_le g X.id) (h g e X)

omit [C.Reg] in
theorem Ob.flat_of_ker_mul_id
    (h : ∀ g : C.Arr, (g * X.id).ker ≤ g.ker * X.full) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], ?_⟩
  rw [im_mul, p.eq, im_id]
  exact le_antisymm (ker_mul_le g X.id) (h g)

theorem Arr.Epi.ker_mul_id [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))⟩
  rw [← (p.mul_id_of_epi e X).eq, im_mul, p.eq, im_id]

theorem Arr.Epi.ker_id_mul [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← swap_map_ker_mul, e.ker_mul_id, src_id]
  focus (rewrite [map_swap_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Arr.Epi

variable [C.RightExact]

theorem comap_mul_id_mul (e : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (U*V) = f.ker * Y.full ⊔ f.comap U * V := by
  have h : U*V = (f * Y.id).map (f.comap U * V) := by
    focus (rewrite [map_mul_id, e.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  focus (rewrite [h, comap_map, e.ker_mul_id, inf_of_le_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_id_mul_mul (e : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (U*V) = X.full * g.ker ⊔ U * g.comap V := by
  have h : U*V = (X.id * g).map (U * g.comap V) := by
    focus (rewrite [map_id_mul, e.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  focus (rewrite [h, comap_map, e.ker_id_mul, inf_of_le_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_mul_id (e : f.Epi) (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [e.comap_mul_id_mul hu le_rfl,
      sup_of_le_right (mul_le_mul_left (ker_le_comap ..) _)]

theorem comap_id_mul (e : g.Epi) (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [e.comap_id_mul_mul le_rfl hv,
      sup_of_le_right (mul_le_mul_right (ker_le_comap ..) _)]

end Arr.Epi

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {U V U' V' : C.Cut} {f g : C.Arr}

namespace Ob

theorem cross_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V ≤ (X*Y).full :=
  sup_le (mul_le_full hu le_rfl) (mul_le_full le_rfl hv)

theorem cross_mono (X Y : C.Ob) (hu : U ≤ U') (hv : V ≤ V') :
    X.cross Y U V ≤ X.cross Y U' V' :=
  sup_le_sup (mul_le_mul_left hu _) (mul_le_mul_right hv _)

@[simp] theorem cross_bot_left (X Y : C.Ob) (V : C.Cut) :
    X.cross Y ⊥ V = X.full * V := by simp [cross]

@[simp] theorem cross_bot_right (X Y : C.Ob) (U : C.Cut) :
    X.cross Y U ⊥ = U * Y.full := by simp [cross]

theorem cross_full_left (X : C.Ob) (hv : V ≤ Y.full) :
    X.cross Y X.full V = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_left (mul_le_mul_right hv _)]

theorem cross_full_right (hu : U ≤ X.full) (Y : C.Ob) :
    X.cross Y U Y.full = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_right (mul_le_mul_left hu _)]

theorem cross_unit_left (Y : C.Ob) (V : C.Cut) :
    (1 : C.Ob).cross Y ⊥ V = V := by rw [cross_bot_left, full_one, one_mul]

theorem cross_unit_right (X : C.Ob) (U : C.Cut) :
    X.cross 1 U ⊥ = U := by rw [cross_bot_right, full_one, mul_one]

theorem cross_assoc (X Y Z : C.Ob) (U V W : C.Cut) :
    (X*Y).cross Z (X.cross Y U V) W =
      X.cross (Y*Z) U (Y.cross Z V W) := by
  simp only [cross,full_mul,sup_mul_cut,mul_sup_cut,sup_assoc,mul_assoc]

theorem cross_sup_sup (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.cross Y (U ⊔ U') (V ⊔ V') =
      X.cross Y U V ⊔ X.cross Y U' V' := by
  simp only [cross,sup_mul_cut,mul_sup_cut]
  exact sup_sup_sup_comm ..

theorem cross_sup_left (X Y : C.Ob) (U U' V : C.Cut) :
    X.cross Y (U ⊔ U') V = X.cross Y U V ⊔ X.cross Y U' V := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_sup_right (X Y : C.Ob) (U V V' : C.Cut) :
    X.cross Y U (V ⊔ V') = X.cross Y U V ⊔ X.cross Y U V' := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_finset_sup_sup {ι : Type*}
    (X Y : C.Ob) (s : Finset ι) (U V : ι → C.Cut) :
    X.cross Y (s.sup U) (s.sup V) =
      s.sup (fun i => X.cross Y (U i) (V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, cross_sup_sup, ih]

theorem mul_le_cross (X : C.Ob) (U : C.Cut) (hv : V ≤ Y.full) :
    U*V ≤ X.cross Y U V :=
  (mul_le_mul_right hv _).trans le_sup_left

theorem map_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (X.cross Y U V) = Y.cross X V U := by
  rw [cross, map_sup, map_swap_mul hu le_rfl, map_swap_mul le_rfl hv, sup_comm, cross]

theorem comap_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (Y.cross X V U) = X.cross Y U V := by
  rw [comap_swap, map_swap_cross hv hu]

theorem Apart.cross_comm (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V = Y.cross X V U := by
  rw [← map_swap_cross hu hv, p.swap, map_id, inf_of_le_left (cross_le_full hu hv)]

end Ob

namespace Arr

theorem map_mul_cross (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.map U * g.im ⊔ f.im * g.map V := by
  rw [Ob.cross, map_sup, map_mul_cut hu le_rfl, map_mul_cut le_rfl hv,
      map_full rfl, map_full rfl]

theorem map_mul_cross_le (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) ≤
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross hu hv]
  exact sup_le_sup (mul_le_mul_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) _) (mul_le_mul_left (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) _)

theorem Epi.map_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [Arr.map_mul_cross hu hv, ef.im, eg.im]
  rfl

theorem cross_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.src.cross g.src (f.comap U) (g.comap V) ≤
      (f*g).comap (f.tgt.cross g.tgt U V) := by
  focus (rewrite [← map_le_iff_le_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  refine (map_mul_cross_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).trans ?_
  rw [map_comap,map_comap]
  exact cross_mono _ _ inf_le_right inf_le_right

theorem cross_le_ker_mul (f g : C.Arr) :
    f.src.cross g.src f.ker g.ker ≤ (f*g).ker :=
  sup_le (ker_mul_le ..) (mul_ker_le ..)

namespace Epi

variable [C.Reg] [C.RightExact]

theorem ker_mul (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  focus (rewrite [mul_eq_comp', ker_comp, eg.ker_id_mul,
       ef.comap_mul_id_mul, comap_full rfl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) =
      f.src.cross g.src (f.comap U) (g.comap V) := by
  have h := ef.map_mul_cross eg (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  rw [← h, comap_map_of_le _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]
  rw [ef.ker_mul eg]
  exact cross_mono _ _ (ker_le_comap ..) (ker_le_comap ..)

theorem comap_mul_id_cross (ef : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) =
      f.src.cross Y (f.comap U) V := by
  have h := ef.comap_mul_cross Y.epi_id hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hv] at h

theorem comap_id_mul_cross (eg : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) =
      X.cross g.src U (g.comap V) := by
  have h := X.epi_id.comap_mul_cross eg hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hu] at h

end Epi

theorem Epi.comap_mul_mul (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) =
      (f*g).ker ⊔ f.comap U * g.comap V := by
  have h := map_mul_cut (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  focus (rewrite [← h, comap_map, inf_of_le_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_mul [C.Reg] [C.Biexact] (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  obtain ⟨p,i,m,e,h,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨q,j,n,d,k,rfl⟩ := g.exists_epi_mono_fact
  focus (rewrite [comp_mul_comp, (h.mul k).ker_comp, h.ker_comp, k.ker_comp,
       src_comp, src_comp, e.ker_mul d]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 

section
variable [C.Reg] [C.RightExact]

 
theorem Epi.comap_id_mul_cyl (e : g.Epi) (hu : U ≤ X.full) :
    (X.id * g).comap (U * g.tgt.full) =
      X.cross g.src U g.ker := by
  rw [← cross_bot_right, e.comap_id_mul_cross hu bot_le, comap_bot]

theorem Epi.comap_mul_id_cyl (e : f.Epi) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.full * V) =
      f.src.cross Y f.ker V := by
  rw [← cross_bot_left, e.comap_mul_id_cross bot_le hv, comap_bot]

theorem comap_mul_id_cross_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ f.tgt.full) :
    (f * g.src.id).comap (f.tgt.cross g.src U g.ker) =
      f.src.cross g.src (f.comap U) g.ker := by
  focus (rewrite [← eg.comap_id_mul_cyl, ← comap_comp, ← cylinder_comm,
       comap_comp, h.comap_mul_id, eg.comap_id_mul_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem comap_id_mul_cross_ker (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ g.tgt.full) :
    (f.src.id * g).comap (f.src.cross g.tgt f.ker V) =
      f.src.cross g.src f.ker (g.comap V) := by
  focus (rewrite [← ef.comap_mul_id_cyl, ← comap_comp, cylinder_comm,
       comap_comp, h.comap_id_mul, ef.comap_mul_id_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cross_inf_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    X.cross g.src (U ⊓ U') g.ker =
      X.cross g.src U g.ker ⊓ X.cross g.src U' g.ker := by
  focus (rewrite [← eg.comap_id_mul_cyl, h.inf_mul_full hu hu', comap_inf,
       eg.comap_id_mul_cyl, eg.comap_id_mul_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cross_ker_inf (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    f.src.cross Y f.ker (V ⊓ V') =
      f.src.cross Y f.ker V ⊓ f.src.cross Y f.ker V' := by
  focus (rewrite [← ef.comap_mul_id_cyl, h.full_mul_inf hv hv', comap_inf,
       ef.comap_mul_id_cyl, ef.comap_mul_id_cyl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end
end Arr

section
variable [C.Ab] [C.RightExact]

theorem Ob.Flat.cross_inf_left (h : (Y.quot V).Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  simpa only [src_proj, ker_proj hv] using cross_inf_ker (epi_proj Y V) h hu hu'

theorem Ob.Flat.cross_inf_right (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  simpa only [src_proj, ker_proj hu] using cross_ker_inf (epi_proj X U) h hv hv'

theorem Ob.Flat.comap_mul_id_cross (h : (Y.quot V).Flat)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  simpa only [src_proj, ker_proj hv] using comap_mul_id_cross_ker (epi_proj Y V) h hu

theorem Ob.Flat.comap_id_mul_cross (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  simpa only [src_proj, ker_proj hu] using comap_id_mul_cross_ker (epi_proj X U) h hv

theorem Ob.Flat.cross_finset_inf'_left (h : (Y.quot V).Flat)
    {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => h.cross_inf_left a b hv) hs hu

theorem Ob.Flat.cross_finset_inf'_right (h : (X.quot U).Flat)
    {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => h.cross_inf_right hu) hs hv

end

section

private theorem modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h,
        sup_comm e, ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
      ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]

variable [C.PureRects]

namespace Cut
variable {P Q : C.Cut}

theorem inf_sup_rect_left
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*Q ⊓ (U'*Q ⊔ P*V) = (U ⊓ U') * Q ⊔ U*V := by
  rw [inf_mul_cut (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (mul_le_mul_right hv _) (mul_le_mul_right hv _)
  rw [← sup_mul_cut, mul_inf_mul_cut ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
      inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, sup_mul_cut]

theorem inf_sup_rect_right
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P*V ⊓ (P*V' ⊔ U*Q) = P * (V ⊓ V') ⊔ U*V := by
  rw [mul_inf_cut hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (mul_le_mul_left hu _) (mul_le_mul_left hu _)
  rw [← mul_sup_cut, mul_inf_mul_cut hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
      inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), mul_sup_cut]

theorem inf_sup_rect
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*V ⊓ (U'*Q ⊔ P*V') = (U ⊓ U')*V ⊔ U*(V ⊓ V') := by
  conv => lhs; lhs; rw [← inf_of_le_left (mul_le_mul_right hv U)]
  rw [inf_assoc, inf_sup_rect_left hu hu' hv' hp hq,
      sup_comm _ (U*V'), inf_sup_rect_right inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

theorem mul_inf_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ X.cross Y U' V' = (U ⊓ U')*V ⊔ U*(V ⊓ V') :=
  inf_sup_rect hu hu' hv hv' le_rfl le_rfl

end Cut

namespace Ob

theorem cross_inf_left (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  symm
  unfold cross
  rw [sup_comm (U * Y.full), sup_inf_assoc_of_le _ le_sup_right,
      inf_sup_rect_left hu hu' hv le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc,
      sup_of_le_left (mul_le_mul_left hu V), sup_comm]

theorem cross_inf_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  symm
  unfold cross
  rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm _ (X.full * V'),
      inf_sup_rect_right hu hv hv' le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc, sup_of_le_left (mul_le_mul_right hv U)]

theorem cross_finset_inf'_left {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => cross_inf_left a b hv) hs hu

theorem cross_finset_inf'_right {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => cross_inf_right hu) hs hv

end Ob

namespace Arr

theorem comap_mul_id_cross (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  have e : (f * Y.id).map ((f * Y.id).comap (f.tgt.cross Y U V)) =
      (f * Y.id).map (f.src.cross Y (f.comap U) V) := by
    rw [map_comap, im_mul, im_id, mul_inf_cross (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu le_rfl hv]
    have h := map_mul_cross (comap_le_full f U) (g := Y.id) hv
    rw [src_id, map_id, im_id, map_comap, inf_of_le_left hv] at h
    rw [h, inf_of_le_right hv]
  have e := congrArg (f * Y.id).comap e
  rw [comap_map_of_le (ker_le_comap ..) (by simpa [Arr.src_mul, Ob.src_id] using Arr.comap_le_full (f * Y.id) (f.tgt.cross Y U V)), comap_map_of_le _ (by simpa [Arr.src_mul, Ob.src_id] using _s_cross_le_full (Arr.comap_le_full f U) hv)] at e
  · exact e
  rw [ker_mul_id]
  exact (mul_le_mul_left (ker_le_comap ..) _).trans le_sup_left

theorem comap_id_mul_cross (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  have h := swap_map_comap_mul g X.id (g.tgt.cross X V U)
  rw [src_id, tgt_id, map_swap_cross hv hu, comap_mul_id_cross hv hu,
      map_swap_cross (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hu] at h
  exact h.symm

theorem comap_mul_cross (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) = f.src.cross g.src (f.comap U) (g.comap V) := by
  focus (rewrite [mul_eq_comp, comap_comp, comap_mul_id_cross, comap_id_mul_cross]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_mul_pure (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  rw [ker, ker, ker, ← comap_mul_cross bot_le bot_le, cross_bot_left, mul_bot_cut]

 
theorem map_mul_cross_eq (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      (f*g).im ⊓ f.tgt.cross g.tgt (f.map U) (g.map V) := by
  focus (rewrite [map_mul_cross, im_mul, mul_inf_cross,
       inf_of_le_right (map_le_im ..), inf_of_le_right (map_le_im ..)]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Arr
end
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EnoughFlat --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Reg] [C.RightExact]
  {X Y Z : C.Ob} {U V : C.Cut} {f g p : C.Arr}

section
variable [C.Rectangle]

theorem Arr.Epi.mono_mul_tgt_iff (e : p.Epi)
    (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono ↔
      f.im * p.src.full ⊓ f.tgt.full * p.ker = f.im * p.ker := by
  focus (rewrite [Mono,
       ← (e.id_mul f.src).comap_inj,
       ← ker_comp, cylinder_comm, ker_comp, comap_bot,
       e.ker_id_mul, e.ker_id_mul,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_mul_id_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full .. | (simpa [Arr.tgt_mul, Ob.tgt_id, Arr.src_mul] using Arr.ker_le_full (f * p.tgt.id)) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem Arr.Epi.mono_tgt_mul_iff (e : p.Epi)
    (m : (p.src.id * f).Mono) :
    (p.tgt.id * f).Mono ↔
      p.ker * f.tgt.full ⊓ p.src.full * f.im = p.ker * f.im := by
  focus (rewrite [Mono,
       ← (e.mul_id f.src).comap_inj,
       ← ker_comp, ← cylinder_comm, ker_comp, comap_bot,
       e.ker_mul_id, e.ker_mul_id,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_id_mul_full, inf_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full .. | (simpa [Arr.tgt_mul, Ob.tgt_id, Arr.src_mul] using Arr.ker_le_full (p.tgt.id * f)) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem Arr.Epi.exchange_ker (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  obtain ⟨i,m,t,rfl⟩ : ∃ i : C.Arr, i.Mono ∧ i.tgt = Y ∧ i.im = V :=
    ⟨_, mono_incl Y V, tgt_incl .., im_incl hv⟩
  have h : g.src.full * i.im = (g.src.id * i).im := by rw [im_mul, im_id]
  focus (rewrite [← t, ← e.ker_mul_id, h, inf_comm, ← Arr.map_comap, ← ker_comp,
       cylinder_comm, (s.mono_id_mul m).ker_comp, e.ker_mul_id,
       map_id_mul_full]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 
theorem ShortExact.comap_tensor_cylinder (h : ShortExact f g) (s : g.tgt.Flat)
    (hv : V ≤ Y.full) (m : (f * Y.id).Mono) :
    (f * Y.id).comap (f.tgt.full * V) = f.src.full * V := by
  apply (m.map_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp
  focus (rewrite [map_comap, im_mul, im_id, map_mul_id_full, h.eq, h.mid,
       h.epi.exchange_ker s hv]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

theorem ShortExact.mono_tensor_descend (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono := by
  let := regRectangle C
  rw [e.mono_mul_tgt_iff m, h.eq, h.mid]
  exact h.epi.exchange_ker s (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem ShortExact.mul_id_of_cover (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (r : p.src.Flat) :
    ShortExact (f * p.tgt.id) (g * p.tgt.id) :=
  ⟨h.toExact.mul_id_of_epi h.epi _,
   h.mono_tensor_descend s e (r.mono_mul_id h.mono), h.epi.mul_id _⟩

theorem ShortExact.mul_id_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (f * Y.id) (g * Y.id) := by
  obtain ⟨p,rfl,e,r⟩ := EnoughFlat.cover Y
  exact h.mul_id_of_cover s e r

theorem ShortExact.id_mul_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) :=
  ⟨h.toExact.id_mul_of_epi h.epi Y, (h.mul_id_of_flat_tgt s Y).mono.mul_flip,
   h.epi.id_mul _⟩

theorem Ob.Flat.of_tensor_mono (r : f.tgt.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    f.src.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have h := (r.mono_id_mul mi).comp (m i.src) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [← cylinder_comm] at h
  exact h.of_comp

theorem ShortExact.flat_left [C.EnoughFlat]
    (h : ShortExact f g) (r : f.tgt.Flat) (s : g.tgt.Flat) :
    f.src.Flat :=
  r.of_tensor_mono fun Y => (h.mul_id_of_flat_tgt s Y).mono

omit [C.Tensor] [C.Reg] [C.RightExact] in
 
theorem Exact.mono_of_pair (h : Exact f g)
    {v w k : C.Arr} (t : f.tgt = v.src)
    (m : ((Arr.comp (v) (f))).Mono) (e : (Arr.comp (k) (v)) = (Arr.comp (w) (g)))
    (u : g.tgt = w.src) (n : w.Mono) :
    v.Mono := by
  have a : v.ker ≤ f.im := by
    rw [h.eq, ← n.ker_comp u, ← e]
    exact ker_le_ker_comp ..
  rw [Mono, ← inf_of_le_right a, ← map_comap, ← ker_comp t, m.ker, map_bot]

theorem ShortExact.flat_middle [C.EnoughFlat]
    (h : ShortExact f g) (r : f.src.Flat) (s : g.tgt.Flat) :
    f.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have m := (h.mul_id_of_flat_tgt s i.tgt).mono.comp (r.mono_id_mul mi) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [cylinder_comm] at m
  apply (h.toExact.mul_id_of_epi h.epi i.src).mono_of_pair (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) m
    (k := g * i.tgt.id) _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (s.mono_id_mul mi)
  rw [h.mid, cylinder_comm]

section

variable [C.Coker]

theorem ShortExact.flat_right_of_forall_mono (h : ShortExact f g) (r : g.src.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    g.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  let := regRectangle C
  rw [h.epi.mono_tgt_mul_iff (r.mono_id_mul mi)]
  have a := ((epi_proj i.tgt i.im).mono_mul_tgt_iff (m _)).mp (m _)
  rwa [ker_proj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), src_proj, h.eq, h.mid] at a

theorem ShortExact.flat_right_iff [C.EnoughFlat] (h : ShortExact f g) (r : g.src.Flat) :
    g.tgt.Flat ↔ ∀ Y : C.Ob, (f * Y.id).Mono :=
  ⟨fun s Y => (h.mul_id_of_flat_tgt s Y).mono,
   h.flat_right_of_forall_mono r⟩

end

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

 

namespace Saturated
variable {W}

theorem shortExact_mul (h : W.Saturated A U) (B : W.C.Ob) :
    ShortExact (A.incl U * B.id) (A.proj U * B.id) :=
  (A.shortExact U).mul_id_of_flat_tgt (by rw [Ob.tgt_proj]; exact h.bundle.flat) B

theorem shortExact_mul' (h : W.Saturated B V) (A : W.C.Ob) :
    ShortExact (A.id * B.incl V) (A.id * B.proj V) :=
  (B.shortExact V).id_mul_of_flat_tgt (by rw [Ob.tgt_proj]; exact h.bundle.flat) A

theorem exchange (h : W.Saturated A U) (v : V ≤ B.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have e := (A.epi_proj U).exchange_ker (by rw [Ob.tgt_proj]; exact h.bundle.flat) v
  rwa [Ob.ker_proj h.le, Ob.src_proj] at e

theorem exchange' (h : W.Saturated B V) (u : U ≤ A.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have v := h.le
  have eq := congrArg (B.swap A).map (h.exchange u)
  focus (rewrite [(B.mono_swap A).map_inf, Ob.map_swap_mul, Ob.map_swap_mul, Ob.map_swap_mul] at eq; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rwa [inf_comm]

theorem mul_full (h : W.Saturated A U) (b : W.Bundle B) :
    W.Saturated (A * B) (U * B.full) := by
  have k := (h.bundle.mul b).saturated_ker
    (show (Arr.On (A.proj U * B.id) (A * B) (A.quot U * B)) by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rwa [(A.epi_proj U).ker_mul_id, Ob.ker_proj h.le] at k

theorem full_mul (h : W.Saturated B V) (a : W.Bundle A) :
    W.Saturated (A * B) (A.full * V) := by
  have k := (a.mul h.bundle).saturated_ker
    (show (Arr.On (A.id * B.proj V) (A * B) (A * B.quot V)) by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rwa [(B.epi_proj V).ker_id_mul, Ob.ker_proj h.le] at k

theorem mul (h : W.Saturated A U) (k : W.Saturated B V)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * V) := by
  rw [← h.exchange k.le]
  exact (h.mul_full b).inf (k.full_mul a)

end Saturated

 

private theorem charge_mul_aux (u : U ≤ A.full) (v : V ≤ B.full)
    (a : W.Bundle (A.sub U)) (m : (A.incl U * B.id).Mono) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  have eq := W.charge.map_mono_arr m
    (show (A.sub U).full * V ≤ _ by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [Arr.map_mul_id, Arr.map_full, Ob.im_incl] at eq; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rw [eq, W.charge_full_mul a v, W.r_sub u, W.d_sub u]

theorem charge_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux u v (a.sub _) (b.flat.mono_mul_id (A.mono_incl _))

theorem charge_mul_comm (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = W.charge (V * U) := by
  focus (rewrite [← Ob.map_swap_mul u v, W.charge.map_mono_arr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Saturated
variable {W}

theorem charge_mul (h : W.Saturated A U) (a : W.Bundle A) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux h.le v (a.sub _) (h.shortExact_mul B).mono

theorem charge_mul' (h : W.Saturated B V) (b : W.Bundle B) (u : U ≤ A.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  rw [W.charge_mul_comm u h.le, h.charge_mul b u, add_comm]
  exact congrArg₂ _ (mul_comm ..) (mul_comm ..)

end Saturated

private theorem inf_mul_aux {U' : W.C.Cut}
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full)
    (b : W.Bundle B) (m : (A.id * B.incl V).Mono) :
    (U ⊓ U') * V = U * V ⊓ U' * V := by
  have h := Arr.inf_mul_im (by rw [Ob.src_incl]; exact (b.sub _).flat) m u u'
  rwa [Ob.im_incl v] at h

private theorem mul_inf_aux {V' : W.C.Cut}
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full)
    (a : W.Bundle A) (m : (B.id * A.incl U).Mono) :
    U * (V ⊓ V') = U * V ⊓ U * V' := by
  have h := congrArg (B.swap A).map (W.inf_mul_aux v v' u a m)
  focus (rewrite [Ob.map_swap_mul, (B.mono_swap A).map_inf, Ob.map_swap_mul, Ob.map_swap_mul] at h; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable {U' V' : W.C.Cut}

theorem inf_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' v b (a.flat.mono_id_mul (B.mono_incl _))

theorem mul_inf (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux u v v' a (b.flat.mono_id_mul (A.mono_incl _))

namespace Saturated
variable {W}

theorem inf_mul (h : W.Saturated B V) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' h.le b (h.shortExact_mul' A).mono

theorem mul_inf (h : W.Saturated A U) (a : W.Bundle A)
    (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux h.le v v' a (h.shortExact_mul' B).mono

end Saturated

 

variable [W.Strict]

namespace Host
variable {W}

theorem mul (h : W.Host A X) (k : W.Host B Y) : W.Host (A * B) (X * Y) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  rw [W.η.ob_mulT]
  exact Cut.mul_le_full h.le k.le

end Host

namespace Reg
variable {W}

theorem eta_mul_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat A X * W.sat B Y) = X * Y := by
  rw [W.η.cut_mul, h.eta_sat, k.eta_sat]

theorem mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg (A * B) (X * Y) :=
  (h.bundle.mul k.bundle).reg_of_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_mul_sat k)

theorem sat_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat (A * B) (X * Y) = W.sat A X * W.sat B Y :=
  (h.saturated.mul k.saturated h.bundle k.bundle).sat_eq (h.eta_mul_sat k)

theorem deg_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg (A * B) (X * Y) = len X * W.deg B Y + W.deg A X * len Y := by
  focus (rewrite [deg, h.sat_mul k, W.charge_mul h.bundle k.bundle, h.eta_sat, k.eta_sat,
    W.charge_sat, W.charge_sat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem sat_mul_full (h : W.Reg A X) (b : W.Bundle B) :
    W.sat (A * B) (X * (W.η.ob B).full) = W.sat A X * B.full := by
  rw [h.sat_mul b.reg_full, W.sat_full]

theorem sat_full_mul (h : W.Reg B Y) (a : W.Bundle A) :
    W.sat (A * B) ((W.η.ob A).full * Y) = A.full * W.sat B Y := by
  rw [a.reg_full.sat_mul h, W.sat_full]

theorem deg_mul_full (h : W.Reg A X) (b : W.Bundle B) :
    W.deg (A * B) (X * (W.η.ob B).full) = len X * W.d B + W.deg A X * W.r B := by
  rw [h.deg_mul b.reg_full, W.deg_full, Ob.len_full, W.rk_eta]

theorem deg_full_mul (h : W.Reg B Y) (a : W.Bundle A) :
    W.deg (A * B) ((W.η.ob A).full * Y) = W.r A * W.deg B Y + W.d A * len Y := by
  rw [a.reg_full.deg_mul h, W.deg_full, Ob.len_full, W.rk_eta]

end Reg

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
abbrev hi (W : Coh) (A : W.C.Ob) := (W.D A).hi
abbrev lo (W : Coh) (A : W.C.Ob) := (W.D A).lo

namespace Bundle
variable {W : Coh} {A : W.C.Ob}

theorem law (h : W.Bundle A) : (W.D A).Law where
  sup := Reg.sup
  inf := Reg.inf
  bot := h.reg_bot
  deg_bot := h.deg_bot
  supermod := W.supermod

variable [W.Metric]

theorem good (h : W.Bundle A) : (W.D A).Good where
  toLaw := h.law
  closed := Metric.closed h
  bdd := Metric.bdd h
  host := ⟨_, fun _ hx => (show W.Reg A _ from hx).le⟩

theorem fullOn (h : W.Bundle A) : (W.D A).FullOn (W.η.ob A).full where
  toGood := h.good
  top := h.reg_full
  le hx := (show W.Reg A _ from hx).le

end Bundle
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {s t : ℝ}

namespace Bundle
variable (h : W.Bundle A)
include h

theorem slope_call (t : ℝ) : (W.slope A).call t = (W.D A).H t := h.fullOn.call t

theorem slope_put (t : ℝ) :
    (W.slope A).put t = (W.D A).H t - (W.d A - t * W.r A) := by
  rw [slope, h.fullOn.put, Deg.score, D_deg, W.deg_full]
  rfl

theorem slope_mass : (W.slope A).mass = W.r A := h.fullOn.mass

theorem slope_moment : (W.slope A).moment = W.d A :=
  h.fullOn.moment.trans (W.deg_full A)

theorem upper_iff :
    (W.slope A).Upper t ↔ ∀ ⦃X⦄, W.Reg A X → W.deg A X ≤ t * len X :=
  h.fullOn.upper_iff

theorem lower_iff :
    (W.slope A).Lower t ↔
      ∀ ⦃X⦄, W.Reg A X → t * (W.r A - len X) ≤ W.d A - W.deg A X := by
  rw [slope, h.fullOn.lower_iff, D_Reg, D_deg, W.deg_full]
  rfl

end Bundle

theorem Semi.upper (h : W.Semi A t) : (W.slope A).Upper t :=
  h.bundle.upper_iff.mpr fun _ => h.le

theorem Semi.lower (h : W.Semi A t) : (W.slope A).Lower t :=
  h.upper.lower (by rw [h.bundle.slope_moment, h.bundle.slope_mass, h.eq, mul_comm])

theorem Bundle.semi_iff (h : W.Bundle A) :
    W.Semi A t ↔ (W.slope A).Lower t ∧ (W.slope A).Upper t := by
  refine ⟨fun k => ⟨k.lower, k.upper⟩, fun ⟨hl,hu⟩ => ⟨h, ?_, fun hx => h.upper_iff.mp hu hx⟩⟩
  rw [← h.slope_moment, ← h.slope_mass, mul_comm]
  exact hu.moment.antisymm hl.moment

theorem Neutral.lower (h : W.Neutral A) : (W.slope A).Lower 0 := h.semi.lower

theorem Neutral.upper (h : W.Neutral A) : (W.slope A).Upper 0 := h.semi.upper

theorem Semi.slope_eq (h : W.Semi A t) :
    W.slope A = (SLaw.dirac t).scale (W.r A) := by
  rw [← h.bundle.slope_mass]
  exact SLaw.eq_dirac h.lower h.upper

theorem Neutral.slope_eq (h : W.Neutral A) :
    W.slope A = (1 : SLaw).scale (W.r A) :=
  h.semi.slope_eq

variable [W.TensorCompat]

theorem Semi.mul (h : W.Semi A s) (k : W.Semi B t) :
    W.Semi (A*B) (s+t) := by
  rw [(h.bundle.mul k.bundle).semi_iff, W.slope_mul h.bundle k.bundle]
  exact ⟨h.lower.mul k.lower, h.upper.mul k.upper⟩

theorem Neutral.mul (h : W.Neutral A) (k : W.Neutral B) : W.Neutral (A*B) := by
  rw [Neutral]
  simpa only [add_zero] using h.semi.mul k.semi

theorem neutral_one (W : Coh) [W.Metric] [W.TensorCompat] : W.Neutral 1 := by
  rw [Neutral, W.bundle_one.semi_iff, SLaw.lower_iff, SLaw.upper_iff]
  by_cases h : W.slope 1 = 0
  · simp [h]
  have e : W.slope 1 = 1 := SLaw.eq_one_of_mul _ _ h (by
    rw [← W.slope_mul W.bundle_one W.bundle_one, mul_one])
  simp [e]

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {ι : Type*}

lemma Clear.meets [W.Metric] {x : ι → W.G.Cut} (h : W.Clear A X)
    (hx : ∀ i, W.Clear A (x i)) :
    W.Clear A (meets X x) :=
  pred_meets (W.isClosed_clear A) h (fun i _ hz => hz.inf (hx i))

variable {s : Finset ι} {a : ι → W.C.Ob} {x : ι → W.G.Cut}

lemma reg_one (W : Coh) [W.Strict] : W.Reg 1 1 := by
  simpa only [W.η.ob_one, Ob.full_one] using W.bundle_one.reg_full

lemma reg_ten [W.Strict] (h : ∀ i ∈ s, W.Reg (a i) (x i)) :
    W.Reg (s.ten a) (s.ten x) :=
  Finset.ten_induction₂ W.Reg (fun _ _ _ _ => Reg.mul) W.reg_one h

variable [W.Metric] [W.TensorCompat]

lemma neutral_ten (h : ∀ i ∈ s, W.Neutral (a i)) : W.Neutral (s.ten a) :=
  Finset.ten_induction W.Neutral (fun _ _ => Neutral.mul) W.neutral_one h

variable [W.Strict]

lemma Clear.mul (h : W.Clear A X) (k : W.Clear B Y) : W.Clear (A * B) (X * Y) :=
  ⟨h.reg.mul k.reg, h.neutral.mul k.neutral,
    by rw [h.reg.deg_mul k.reg, h.eq, k.eq, mul_zero, zero_mul, add_zero]⟩

lemma clear_one (W : Coh) [W.Metric] [W.TensorCompat] [W.Strict] : W.Clear 1 1 := by
  simpa only [W.η.ob_one, Ob.full_one] using W.neutral_one.clear_full

lemma clear_ten (h : ∀ i ∈ s, W.Clear (a i) (x i)) :
    W.Clear (s.ten a) (s.ten x) :=
  Finset.ten_induction₂ W.Clear (fun _ _ _ _ => Clear.mul) W.clear_one h

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Band --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B C D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

 
structure FullCut (A : W.C.Ob) (U : W.C.Cut) : Prop where
  bundle : W.Bundle A
  le : U ≤ A.full
  eta : W.η.cut U = (W.η.ob A).full

variable {W}

theorem Bundle.fullCut (a : W.Bundle A) : W.FullCut A A.full :=
  ⟨a, le_rfl, W.η.cut_fullT _⟩

namespace FullCut

theorem of_le (h : W.FullCut A U) (l : U ≤ V) (v : V ≤ A.full) :
    W.FullCut A V :=
  ⟨h.bundle, v, le_antisymm (W.η.cut_le_fullT v) (h.eta.ge.trans (W.η.cut_mono l))⟩

theorem inf (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊓ V) := by
  refine ⟨h.bundle, inf_le_left.trans h.le, ?_⟩
  rw [W.η.cut_infT h.le k.le, h.eta, k.eta, inf_idem]

theorem sup (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊔ V) := h.of_le le_sup_left (sup_le h.le k.le)

theorem comap (h : W.FullCut B V) (a : W.Bundle A) (hf : (Arr.On (f) (A) (B))) :
    W.FullCut A (f.comap V) := by
  have v := h.le
  refine ⟨a, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_⟩
  focus (rewrite [W.η.cut_comapT, h.eta, Arr.comap_full, W.η.src_arr, hf.src]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map (h : W.FullCut A U) (b : W.Bundle B) (hf : (Arr.On (f) (A) (B)))
    (e : (W.η.arr f).Epi) : W.FullCut B (f.map U) := by
  have u := h.le
  refine ⟨b, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), ?_⟩
  focus (rewrite [W.η.cut_mapT, h.eta, Arr.map_full, e.im, W.η.tgt_arr, hf.tgt]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem tor (h : W.FullCut A U) : W.Tor (A.quot U) := by
  rw [Tor, W.r_quot h.le, h.eta, Ob.len_full, W.rk_eta, sub_self]

variable [W.Strict] (h : W.FullCut A U)
include h

theorem eta_sub : W.η.ob (A.sub U) = W.η.ob A := by
  rw [W.η.ob_subT h.le, h.eta, Ob.sub_full]

theorem eta_incl : W.η.arr (A.incl U) = (W.η.ob A).id := by
  rw [W.η.arr_inclT h.le, h.eta, Ob.incl_full]

theorem below : W.Below (A.sub U) A :=
  W.below (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem incl : W.incl (A.sub U) A = A.incl U :=
  W.incl_eq (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem im_incl : (W.incl (A.sub U) A).im = U := by
  rw [h.incl, Ob.im_incl h.le]

end FullCut

theorem Bundle.fullCut_im (b : W.Bundle B) (t : f.tgt = B) (e : (W.η.arr f).Epi) :
    W.FullCut B f.im :=
  ⟨b, by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), by rw [W.η.cut_imT, e.im, W.η.tgt_arr, t]⟩

namespace Below

theorem im_le (A B : W.C.Ob) : (W.incl A B).im ≤ B.full := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem fullCut (h : W.Below A B) : W.FullCut B (W.incl A B).im :=
  h.right.fullCut_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by rw [h.eta_incl]; exact Ob.epi_id _)

theorem charge_im (h : W.Below A B) : W.charge (W.incl A B).im = W.d A :=
  W.d_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h.mono_incl

theorem im_trans (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).map (W.incl A B).im = (W.incl A C).im := by
  rw [← Arr.im_comp, k.incl_incl h]

theorem comap_im (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).comap (W.incl A C).im = (W.incl A B).im := by
  focus (rewrite [← h.im_trans k, k.mono_incl.comap_map]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem im_mono (h : W.Below A B) (k : W.Below B C) :
    (W.incl A C).im ≤ (W.incl B C).im := by
  rw [← h.im_trans k]
  exact Arr.map_le_im ..

 
theorem integral_iff (k : W.Below B C) {p : W.G.Arr} (i : W.Integral A C p) :
    W.Integral A B p ↔ (W.lift A C p).im ≤ (W.incl B C).im := by
  constructor
  · intro h
    rw [← h.incl_lift k]
    exact Arr.im_comp_le_im ..
  · intro le
    obtain ⟨f,on,sq⟩ := (Arr.exists_comp_eq_iff k.mono_incl (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr le
    apply W.integral i.left k.left (i := f) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    focus (rewrite [← i.eta_lift, ← sq, W.η.arr_compT, k.eta_incl, Arr.id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem below_iff (h : W.Below A C) (k : W.Below B C) :
    W.Below A B ↔ (W.incl A C).im ≤ (W.incl B C).im :=
  Iff.trans ⟨Below.toIntegral, Below.mk⟩ (k.integral_iff h.toIntegral)

theorem integral_between (h : W.Below A B) (k : W.Below C D)
    {p : W.G.Arr} (i : W.Integral B D p) :
    W.Integral A C p ↔ (W.lift B D p).map (W.incl A B).im ≤ (W.incl C D).im := by
  rw [k.integral_iff (i.shrink h), ← Arr.im_comp, i.lift_incl h]

variable [W.Strict]

theorem im_inj (h : W.Below A C) (k : W.Below B C) :
    (W.incl A C).im = (W.incl B C).im ↔ A = B :=
  ⟨fun e => ((h.below_iff k).mpr e.le).antisymm ((k.below_iff h).mpr e.ge),
    congrArg (fun P => (W.incl P C).im)⟩

theorem sub_im (h : W.Below A B) : B.sub (W.incl A B).im = A :=
  (h.fullCut.below.im_inj h).mp h.fullCut.im_incl

theorem incl_im (h : W.Below A B) : B.incl (W.incl A B).im = W.incl A B := by
  rw [← h.fullCut.incl, h.sub_im]

end Below

namespace FullCut
variable [W.Strict]

theorem below_iff (h : W.FullCut C U) (k : W.FullCut C V) :
    W.Below (C.sub U) (C.sub V) ↔ U ≤ V := by
  rw [h.below.below_iff k.below, h.im_incl, k.im_incl]

theorem sub_inj (h : W.FullCut C U) (k : W.FullCut C V) :
    C.sub U = C.sub V ↔ U = V := by
  rw [← h.below.im_inj k.below, h.im_incl, k.im_incl]

theorem integral_iff (h : W.FullCut A U) (k : W.FullCut B V)
    {p : W.G.Arr} (i : W.Integral A B p) :
    W.Integral (A.sub U) (B.sub V) p ↔ (W.lift A B p).map U ≤ V := by
  rw [h.below.integral_between k.below i, h.im_incl, k.im_incl]

theorem sub_sub (h : W.FullCut A U) (k : W.FullCut (A.sub U) V) :
    (A.sub U).sub V = A.sub ((A.incl U).map V) := by
  rw [← h.incl]
  conv_rhs =>
    arg 2
    arg 2
    rw [← k.im_incl]
  rw [k.below.im_trans h.below, (k.below.trans h.below).sub_im]

end FullCut

 

variable (W)

@[simp] theorem src_bandProj (A B) : (W.bandProj A B).src = B :=
  B.src_proj _

@[simp] theorem tgt_bandProj (A B) : (W.bandProj A B).tgt = W.band A B :=
  B.tgt_proj _

theorem bandProj_on (A B) : (Arr.On (W.bandProj A B) (B) (W.band A B)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem epi_bandProj (A B) : (W.bandProj A B).Epi := B.epi_proj _

theorem ker_bandProj (A B) : (W.bandProj A B).ker = (W.incl A B).im :=
  Ob.ker_proj (by simp)

theorem bandCut_le (A B C) : W.bandCut A B C ≤ (W.band A B).full :=
  by unfold bandCut; exact Arr.map_le_full ..

@[simp] theorem bandCut_left (A B) : W.bandCut A B A = ⊥ :=
  B.map_proj_self _

namespace Below
variable {W}

theorem shortExact_band (h : W.Below A B) :
    ShortExact (W.incl A B) (W.bandProj A B) :=
  ⟨⟨by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)), (W.ker_bandProj A B).symm⟩, h.mono_incl, W.epi_bandProj A B⟩

theorem tor_band (h : W.Below A B) : W.Tor (W.band A B) := h.fullCut.tor

theorem d_band (h : W.Below A B) : W.d (W.band A B) = W.d B - W.d A := by
  focus (rewrite [band, W.d_quot, h.charge_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem bandCut_right (h : W.Below A B) :
    W.bandCut A B B = (W.band A B).full := by
  focus (rewrite [bandCut, W.incl_self h.right, Ob.im_id, Arr.map_full, (W.epi_bandProj A B).im,
    W.tgt_bandProj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem bandCut_mono (h : W.Below C D) (k : W.Below D B) (A) :
    W.bandCut A B C ≤ W.bandCut A B D := Arr.map_mono _ (h.im_mono k)

theorem comap_bandCut (h : W.Below A C) (k : W.Below C B) :
    (W.bandProj A B).comap (W.bandCut A B C) = (W.incl C B).im :=
  Arr.comap_map_of_le ((W.ker_bandProj A B).le.trans (h.im_mono k)) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem bandCut_le_bandCut (h : W.Below C B) (l : W.Below A D) (k : W.Below D B) :
    W.bandCut A B C ≤ W.bandCut A B D ↔ W.Below C D := by
  focus (rewrite [h.below_iff k, ← l.comap_bandCut k, ← Arr.map_le_iff_le_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem charge_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.charge (W.bandCut A B C) = W.d C - W.d A := by
  focus (rewrite [bandCut, W.charge.map_eq_gap, W.ker_bandProj, Charge.gap,
    inf_eq_right.mpr (h.im_mono k), k.charge_im, (h.trans k).charge_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem fullCut_band (h : W.Below A B) (U) :
    W.FullCut B ((W.bandProj A B).comap U) := by
  apply h.fullCut.of_le _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [← W.ker_bandProj]; exact Arr.ker_le_comap ..

variable [W.Strict]

theorem bandForm_right (h : W.Below A B) (U) : W.Below (W.bandForm A B U) B :=
  (h.fullCut_band U).below

theorem im_bandForm (h : W.Below A B) (U) :
    (W.incl (W.bandForm A B U) B).im = (W.bandProj A B).comap U :=
  (h.fullCut_band U).im_incl

theorem bandForm_left (h : W.Below A B) (U) : W.Below A (W.bandForm A B U) := by
  rw [h.below_iff (h.bandForm_right U), h.im_bandForm, ← W.ker_bandProj]
  exact Arr.ker_le_comap ..

theorem bandCut_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.bandCut A B (W.bandForm A B U) = U := by
  focus (rewrite [bandCut, h.im_bandForm, (W.epi_bandProj A B).map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem bandForm_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.bandForm A B (W.bandCut A B C) = C := by
  rw [bandForm, h.comap_bandCut k, k.sub_im]

theorem d_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.d (W.bandForm A B U) = W.d A + W.charge U := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← (h.bandForm_left U).charge_bandCut (h.bandForm_right U),
    h.bandCut_bandForm u]

theorem bandForm_bot (h : W.Below A B) : W.bandForm A B ⊥ = A := by
  rw [← W.bandCut_left A B, h.left.below.bandForm_bandCut h]

theorem bandForm_full (h : W.Below A B) : W.bandForm A B (W.band A B).full = B := by
  rw [← h.bandCut_right, h.bandForm_bandCut h.right.below]

theorem bandForm_mono (h : W.Below A B) (l : U ≤ V) :
    W.Below (W.bandForm A B U) (W.bandForm A B V) :=
  ((h.fullCut_band U).below_iff (h.fullCut_band V)).mpr (Arr.comap_mono _ l)

end Below
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Gap --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

variable {Z : W.C.Cut}

 

theorem gap_nonneg (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) : 0 ≤ W.charge.gap U V := by
  rw [Charge.gap, sub_nonneg]
  apply W.charge_le inf_le_left u
  rw [W.η.cut_infT u v, inf_eq_left.mpr e]

theorem gap_le_gap_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : V ≤ Z) :
    W.charge.gap U Z ≤ W.charge.gap U V := by
  have h : U ⊓ V ≤ U ⊓ Z := inf_le_inf le_rfl l
  have eq : W.η.cut (U ⊓ V) = W.η.cut U := by rw [W.η.cut_infT u v, inf_eq_left.mpr e]
  exact sub_le_sub_left (W.charge_le h (inf_le_left.trans u)
    (le_antisymm (W.η.cut_mono h) ((W.η.cut_mono inf_le_left).trans_eq eq.symm))) _

theorem gap_le_gap_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : Z ≤ U) :
    W.charge.gap Z V ≤ W.charge.gap U V := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup]
  apply sub_le_sub_right
  apply W.charge_le (sup_le_sup_right l V) (sup_le u v)
  rw [W.η.cut_sup, W.η.cut_sup, sup_eq_right.mpr e,
    sup_eq_right.mpr ((W.η.cut_mono l).trans e)]

theorem gap_map_le (u : U ≤ f.src.full) (v : V ≤ f.src.full)
    (e : W.η.cut U ≤ W.η.cut V) :
    W.charge.gap (f.map U) (f.map V) ≤ W.charge.gap U V := by
  rw [W.charge.gap_map f u]
  exact W.gap_le_gap_right u v e ((Arr.map_le_iff_le_comap v).mp le_rfl)

theorem gap_triangle (u : U ≤ A.full) (v : V ≤ A.full) (z : Z ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut V ≤ W.η.cut Z) :
    W.charge.gap U Z ≤ W.charge.gap U V + W.charge.gap V Z := by
  calc
    _ ≤ W.charge.gap U (V ⊓ Z) :=
      W.gap_le_gap_right u (inf_le_left.trans v)
        (by rw [W.η.cut_infT v z, inf_eq_left.mpr d]; exact e) inf_le_right
    _ = W.charge.gap U V + W.charge.gap (U ⊓ V) Z := by
      unfold Charge.gap
      rw [sub_add_sub_cancel, inf_assoc]
    _ ≤ _ := add_le_add le_rfl (W.gap_le_gap_left v z d inf_le_right)

 

theorem gap_mul_full (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (U * B.full) (V * B.full) = W.charge.gap U V * W.r B := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup, ← Cut.sup_mul_cut,
    W.charge_mul_full (sup_le u v) b, W.charge_mul_full v b, W.η.cut_sup,
    sup_eq_right.mpr e, add_sub_add_left_eq_sub, sub_mul]

theorem gap_mul_swap (u : U ≤ A.full) (v : V ≤ A.full)
    {P Q : W.C.Cut} (p : P ≤ B.full) (q : Q ≤ B.full) :
    W.charge.gap (U * P) (V * Q) = W.charge.gap (P * U) (Q * V) := by
  rw [← Ob.map_swap_mul u p, ← Ob.map_swap_mul v q,
    W.charge.gap_map _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))), (A.mono_swap B).comap_map (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]

theorem gap_full_mul (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (B.full * U) (B.full * V) = W.r B * W.charge.gap U V := by
  rw [W.gap_mul_swap le_rfl le_rfl u v, W.gap_mul_full u v e b, mul_comm]

theorem eta_mul_le {P Q : W.C.Cut} (u : U ≤ A.full) (v : V ≤ A.full)
    (p : P ≤ B.full) (q : Q ≤ B.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut P ≤ W.η.cut Q) :
    W.η.cut (U * P) ≤ W.η.cut (V * Q) := by
  have bound := W.η.cut_le_fullT (Cut.mul_le_full u p)
  apply ((W.η.iso_splitT A B).mono.map_le_map_iff (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mp
  rw [W.η.split_cutT u p, W.η.split_cutT v q]
  exact mul_le_mul' e d

theorem gap_mul_im (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle f.src) :
    W.charge.gap (U * f.im) (V * f.im) ≤ W.charge.gap U V * W.r f.src := by
  have le := W.eta_mul_le u v (le_refl f.src.full) le_rfl e le_rfl
  rw [← W.gap_mul_full u v e b, ← Arr.map_id_mul_full f u, ← Arr.map_id_mul_full f v]
  exact W.gap_map_le (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) le

 

variable {D : W.C.Ob} {p : W.C.Arr}
variable (hp : (Arr.On (p) (D) (B))) (d : W.Bundle D) (ep : p.Epi)
include hp d ep

theorem gap_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (U * Z) (V * Z) ≤ W.charge.gap U V * W.r D := by
  let f := (Arr.comp (p) (D.incl (p.comap Z)))
  have s : f.src = D.sub (p.comap Z) := by simp [f]
  have b : W.Bundle f.src := by rw [s]; exact d.sub _
  have im : f.im = Z := by
    unfold f
    focus (rewrite [ Arr.im_comp_incl hp.src, ep.map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rw [← im]
  apply (W.gap_mul_im u v e b).trans
  rw [s]
  exact mul_le_mul_of_nonneg_left (W.r_mono (D.incl_on _) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) (W.gap_nonneg u v e)

theorem gap_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (Z * U) (Z * V) ≤ W.r D * W.charge.gap U V := by
  rw [W.gap_mul_swap z z u v, mul_comm]
  exact W.gap_mul_right hp d ep u v e z

theorem d1_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (U * Z) (V * Z) ≤ W.charge.d1 U V * W.r D := by
  rw [Charge.d1, Charge.d1, add_mul]
  exact add_le_add (W.gap_mul_right hp d ep u v e.le z) (W.gap_mul_right hp d ep v u e.ge z)

theorem d1_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (Z * U) (Z * V) ≤ W.r D * W.charge.d1 U V := by
  rw [Charge.d1, Charge.d1, mul_add]
  exact add_le_add (W.gap_mul_left hp d ep u v e.le z) (W.gap_mul_left hp d ep v u e.ge z)

theorem charge_mul_right (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (U * Z) ≤ W.charge U * W.r D := by
  simpa only [Cut.bot_mul_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_right hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

theorem charge_mul_left (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (Z * U) ≤ W.r D * W.charge U := by
  simpa only [Cut.mul_bot_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_left hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

 
theorem deg_exact {D : W.C.Ob} (hf : (Arr.On (f) (A) (B))) (hg : (Arr.On (g) (B) (D)))
    (e : Exact f g) (m : f.Mono) (h : W.Reg B X) :
    W.deg B X ≤ W.deg A ((W.η.arr f).comap X) + W.deg D ((W.η.arr g).map X) := by
  have le := W.charge_le_deg (show _ ≤ D.full by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_map_sat hg.src)
  apply le_trans _ (add_le_add le_rfl le)
  rw [deg, deg, h.sat_comap hf, W.charge.comap_mono_arr m, e.eq, inf_comm, add_comm]
  exact (W.charge.map g (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).ge

variable {W}

theorem Saturated.box (h : W.Saturated A U) (k : W.Saturated B V) :
    W.Saturated ((HasPlus.plus (A) (B))) (A.box B U V) := by
  rw [Ob.box_eq]
  exact (h.comap (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).inf (k.comap (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem Bundle.saturated_graph (h : W.Bundle B) (hf : (Arr.On (f) (A) (B))) :
    W.Saturated ((HasPlus.plus (A) (B))) f.graph := by
  rw [Arr.graph_eq_ker]; exact h.saturated_ker (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

namespace Reg

theorem left (h : W.Reg ((HasPlus.plus (A) (B))) X) : W.Bundle A := (W.bundle_plus.mp h.bundle).1

theorem right (h : W.Reg ((HasPlus.plus (A) (B))) X) : W.Bundle B := (W.bundle_plus.mp h.bundle).2

variable [W.Strict]

theorem le_plus (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    X ≤ ((HasPlus.plus (W.η.ob A) (W.η.ob B))).full := by
  rw [← W.η.ob_plusT]; exact h.le

theorem eta_box_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (A.box B (W.sat A X) (W.sat B Y)) = (W.η.ob A).box (W.η.ob B) X Y := by
  focus (rewrite [W.η.cut_boxT, h.eta_sat, k.eta_sat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem box (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg ((HasPlus.plus (A) (B))) ((W.η.ob A).box (W.η.ob B) X Y) :=
  (h.bundle.plus k.bundle).reg_of_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_box_sat k)

theorem sat_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat ((HasPlus.plus (A) (B))) ((W.η.ob A).box (W.η.ob B) X Y) = A.box B (W.sat A X) (W.sat B Y) :=
  (h.saturated.box k.saturated).sat_eq (h.eta_box_sat k)

theorem deg_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg ((HasPlus.plus (A) (B))) ((W.η.ob A).box (W.η.ob B) X Y) = W.deg A X + W.deg B Y := by
  focus (rewrite [deg, h.sat_box k, W.charge.box, W.charge_sat, W.charge_sat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_fst (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    W.Reg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT]; exact h.map h.left (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem comap_inl (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    W.Reg A (((W.η.ob A).inl (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inlT]; exact h.comap h.left (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem deg_le_inr_fst (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    W.deg ((HasPlus.plus (A) (B))) X ≤
      W.deg B (((W.η.ob A).inr (W.η.ob B)).comap X) +
        W.deg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT, ← W.η.arr_inrT]
  exact W.deg_exact (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (Ob.shortExact_inr_fst (X := A) (Y := B)).toExact (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h

theorem map_snd (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    W.Reg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT]; exact h.map h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem comap_inr (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    W.Reg B (((W.η.ob A).inr (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inrT]; exact h.comap h.right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem deg_le_inl_snd (h : W.Reg ((HasPlus.plus (A) (B))) X) :
    W.deg ((HasPlus.plus (A) (B))) X ≤
      W.deg A (((W.η.ob A).inl (W.η.ob B)).comap X) +
        W.deg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT, ← W.η.arr_inlT]
  exact W.deg_exact (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (Ob.shortExact_inl_snd (X := A) (Y := B)).toExact (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) h

theorem map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg ((HasPlus.plus (A) (B))) (((W.η.ob A).inl (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_right]; exact h.box b.reg_bot

theorem sat_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.sat ((HasPlus.plus (A) (B))) (((W.η.ob A).inl (W.η.ob B)).map X) =
      (A.inl B).map (W.sat A X) := by
  rw [← Ob.box_bot_right, h.sat_box b.reg_bot, b.sat_bot, Ob.box_bot_right]

theorem deg_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.deg ((HasPlus.plus (A) (B))) (((W.η.ob A).inl (W.η.ob B)).map X) = W.deg A X := by
  rw [← Ob.box_bot_right, h.deg_box b.reg_bot, b.deg_bot, add_zero]

theorem comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg ((HasPlus.plus (A) (B))) (((W.η.ob A).fst (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_right]; exact h.box b.reg_full

theorem sat_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.sat ((HasPlus.plus (A) (B))) (((W.η.ob A).fst (W.η.ob B)).comap X) =
      (A.fst B).comap (W.sat A X) := by
  rw [← Ob.box_full_right, h.sat_box b.reg_full, W.sat_full, Ob.box_full_right]

theorem deg_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.deg ((HasPlus.plus (A) (B))) (((W.η.ob A).fst (W.η.ob B)).comap X) = W.deg A X + W.d B := by
  rw [← Ob.box_full_right, h.deg_box b.reg_full, W.deg_full]

theorem map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg ((HasPlus.plus (A) (B))) (((W.η.ob A).inr (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_left]; exact b.reg_bot.box h

theorem sat_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.sat ((HasPlus.plus (A) (B))) (((W.η.ob A).inr (W.η.ob B)).map X) =
      (A.inr B).map (W.sat B X) := by
  rw [← Ob.box_bot_left, b.reg_bot.sat_box h, b.sat_bot, Ob.box_bot_left]

theorem deg_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.deg ((HasPlus.plus (A) (B))) (((W.η.ob A).inr (W.η.ob B)).map X) = W.deg B X := by
  rw [← Ob.box_bot_left, b.reg_bot.deg_box h, b.deg_bot, zero_add]

theorem comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg ((HasPlus.plus (A) (B))) (((W.η.ob A).snd (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_left]; exact b.reg_full.box h

theorem sat_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.sat ((HasPlus.plus (A) (B))) (((W.η.ob A).snd (W.η.ob B)).comap X) =
      (A.snd B).comap (W.sat B X) := by
  rw [← Ob.box_full_left, b.reg_full.sat_box h, W.sat_full, Ob.box_full_left]

theorem deg_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.deg ((HasPlus.plus (A) (B))) (((W.η.ob A).snd (W.η.ob B)).comap X) = W.deg B X + W.d A := by
  rw [← Ob.box_full_left, b.reg_full.deg_box h, W.deg_full, add_comm]

end Reg

variable (W) [W.Strict]

theorem reg_box_iff (x : X ≤ (W.η.ob A).full) (y : Y ≤ (W.η.ob B).full) :
    W.Reg ((HasPlus.plus (A) (B))) ((W.η.ob A).box (W.η.ob B) X Y) ↔ W.Reg A X ∧ W.Reg B Y := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => h.1.box h.2⟩
  · simpa only [Ob.map_fst_box, inf_eq_left.mpr x] using h.map_fst
  · simpa only [Ob.map_snd_box, inf_eq_left.mpr y] using h.map_snd

theorem reg_graph (hf : (Arr.On (f) (A) (B))) (a : W.Bundle A) (b : W.Bundle B) :
    W.Reg ((HasPlus.plus (A) (B))) (W.η.arr f).graph :=
  (a.plus b).reg_of_eq hf.graph_le_full (W.η.cut_graphT f)

theorem sat_graph (hf : (Arr.On (f) (A) (B))) (b : W.Bundle B) :
    W.sat ((HasPlus.plus (A) (B))) (W.η.arr f).graph = f.graph :=
  (b.saturated_graph hf).sat_eq (W.η.cut_graphT f)

theorem deg_graph (hf : (Arr.On (f) (A) (B))) (b : W.Bundle B) :
    W.deg ((HasPlus.plus (A) (B))) (W.η.arr f).graph = W.d A := by
  rw [deg, W.sat_graph hf b, W.charge.graph, W.charge_obj, hf.src]

end Conjectures.Bsd.SeedC03.Coh

end
