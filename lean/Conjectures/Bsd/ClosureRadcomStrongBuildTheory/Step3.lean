import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step2

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
private theorem plainOneMul {T : Type*} [Monoid T] (a : T) : 1 * a = a := one_mul _
private theorem plainMulOne {T : Type*} [Monoid T] (a : T) : a * 1 = a := mul_one _
private theorem plainMulAssoc {T : Type*} [Monoid T] (a b c : T) : a*b*c = a*(b*c) := mul_assoc ..
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet} [C.Tensor]
variable {X X' Y Y' Z : C.Ob} {f g h k : C.Arr}

theorem Ob.id_one : (1 : C.Ob).id = 1 := Tensor.id_one
theorem Ob.id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id := Tensor.id_mul ..

namespace Arr

@[simp] theorem src_one : (1 : C.Arr).src = 1 := by rw [← id_one, src_id]
@[simp] theorem tgt_one : (1 : C.Arr).tgt = 1 := by rw [← id_one, tgt_id]

theorem one_on : (Arr.On ((1 : C.Arr))  (1)  (1)) := ⟨src_one, tgt_one⟩

@[simp] theorem iso_one : (1 : C.Arr).Iso := by rw [← id_one]; exact iso_id _
@[simp] theorem epi_one : (1 : C.Arr).Epi := iso_one.epi
@[simp] theorem mono_one : (1 : C.Arr).Mono := iso_one.mono

@[simp] theorem src_mul (f g : C.Arr) : (f*g).src = f.src * g.src := Tensor.src_mul ..
@[simp] theorem tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt := Tensor.tgt_mul ..

theorem On.mul (hf : (Arr.On (f)  (X)  (X'))) (hg : (Arr.On (g)  (Y)  (Y'))) :
    (Arr.On (f * g)  (X*Y)  (X'*Y')) := by
  simp [hf.src,hg.src,hf.tgt,hg.tgt]

theorem Par.mul (hf : f.Par h) (hg : g.Par k) : (f*g).Par (h*k) := by
  simp [hf.src,hg.src,hf.tgt,hg.tgt]

@[simp] theorem comp_one (e : f.src = 1) : (Arr.comp (f)  (1)) = f := by
  rw [← id_one, comp_id e]

@[simp] theorem one_comp (e : f.tgt = 1) : (Arr.comp (1)  (f)) = f := by
  rw [← id_one, id_comp e]

theorem comp_mul_comp (e : g.tgt = f.src) (e' : k.tgt = h.src) :
    ((Arr.comp (f)  (g))) * ((Arr.comp (h)  (k))) = (Arr.comp (f * h)  (g * k)) :=
  Tensor.comp_mul_comp e e'

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    ((Arr.comp (f)  (g))) * X.id = (Arr.comp (f * X.id)  (g * X.id)) := by
  rw [← comp_mul_comp e rfl, comp_id (src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * ((Arr.comp (f)  (g))) = (Arr.comp (X.id * f)  (X.id * g)) := by
  rw [← comp_mul_comp rfl e, comp_id (src_id X)]

theorem mul_eq_comp (f g : C.Arr) :
    f * g = (Arr.comp (f * g.tgt.id)  (f.src.id * g)) := by
  rw [← comp_mul_comp rfl rfl, comp_id rfl, id_comp rfl]

theorem mul_eq_comp' (f g : C.Arr) :
    f * g = (Arr.comp (f.tgt.id * g)  (f * g.src.id)) := by
  rw [← comp_mul_comp rfl rfl, id_comp rfl, comp_id rfl]

end Arr

namespace Ob

theorem swap_on (X Y : C.Ob) : (Arr.On (X.swap Y)  (X*Y)  (Y*X)) :=
  Tensor.braid_on ..

@[simp] theorem src_swap (X Y : C.Ob) : (X.swap Y).src = X*Y := (swap_on ..).src
@[simp] theorem tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y*X := (swap_on ..).tgt

@[simp] theorem swap_swap (X Y : C.Ob) : (Arr.comp (X.swap Y)  (Y.swap X)) = (Y*X).id :=
  Tensor.braid_braid ..

@[simp] theorem mono_swap (X Y : C.Ob) : (X.swap Y).Mono :=
  mono_of_left_inv (g := Y.swap X) (by rw [swap_swap, src_swap])

@[simp] theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  epi_of_right_inv (g := Y.swap X) (by rw [swap_swap, tgt_swap])

@[simp] theorem iso_swap (X Y : C.Ob) : (X.swap Y).Iso := ⟨mono_swap .., epi_swap ..⟩

theorem swap_nat (f g : C.Arr) :
    (Arr.comp (f.tgt.swap g.tgt)  (f * g)) = (Arr.comp (g * f)  (f.src.swap g.src)) :=
  Tensor.braid_nat ..

theorem swap_nat_on (hf : (Arr.On (f)  (X)  (X'))) (hg : (Arr.On (g)  (Y)  (Y'))) :
    (Arr.comp (X'.swap Y')  (f * g)) = (Arr.comp (g * f)  (X.swap Y)) := by
  rw [← hf.tgt, ← hg.tgt, swap_nat, hf.src, hg.src]

theorem swap_nat_of_tgt (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (X.swap Y)  (f * g)) = (Arr.comp (g * f)  (f.src.swap g.src)) := by
  rw [← hf, ← hg, swap_nat]

theorem swap_nat_of_src (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (f.tgt.swap g.tgt)  (f * g)) = (Arr.comp (g * f)  (X.swap Y)) := by
  rw [swap_nat, hf, hg]

theorem swap_conj (f g : C.Arr) :
    (Arr.comp (f.tgt.swap g.tgt)  ((Arr.comp (f * g)  (g.src.swap f.src)))) = g * f := by
  rw [← comp_assoc, swap_nat, comp_assoc, swap_swap, comp_id (src_mul ..)]

theorem swap_mul_left (X Y Z : C.Ob) :
    (X*Y).swap Z = (Arr.comp (X.swap Z * Y.id)  (X.id * Y.swap Z)) :=
  Tensor.braid_mul ..

theorem swap_mul_right (X Y Z : C.Ob) :
    X.swap (Y*Z) = (Arr.comp (Y.id * X.swap Z)  (X.swap Y * Z.id)) := by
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
    (Arr.comp (Y.swap Z * X.id)  ((Arr.comp (Y.id * X.swap Z)  (X.swap Y * Z.id)))) =
      (Arr.comp (Z.id * X.swap Y)  ((Arr.comp (X.swap Z * Y.id)  (X.id * Y.swap Z)))) := by
  rw [← comp_assoc, ← swap_mul_left, swap_nat_of_tgt (by simp) (by simp)]
  rw [src_swap, src_id, swap_mul_left]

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
      swap_nat_of_tgt (g := f+g) rfl (tgt_add ..),
      (add_mul_arr) p, add_comp (p.mul (Par.refl h)), src_add, p.src]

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
  rw [← swap_conj, zero_mul_arr]
  simp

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
  have hx : X.id = X.zero X := (eq_zero_iff_im (by simp)).mpr (by rw [im_id,h])
  rw [← im_id, id_mul, hx, zero_mul_arr, im_zero]

theorem full_mul_of_bot_right (X : C.Ob) (h : Y.full = ⊥) :
    (X*Y).full = ⊥ := by
  have hy : Y.id = Y.zero Y := (eq_zero_iff_im (by simp)).mpr (by rw [im_id,h])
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
  refine On.ext (swap_on ..) (by simp) ?_
  intro x hx
  simp at hx
  subst x
  simp

@[simp] theorem apart_zero (X : C.Ob) : X.Apart 0 := (zero_apart X).symm

@[simp] theorem central_zero : (0 : C.Ob).Central := zero_apart

end

section
variable [C.Tag]

theorem enter_on (X : C.Ob) (r : ℝ) : (Arr.On (X.enter r)  (X)  (X.tag r)) :=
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
end
-- Cat.Tensor.Rectangle
section
namespace Conjectures.Bsd.SeedC03.Sheet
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
end
-- Cat.Tensor.Wt
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Arr Ob



variable {C : Sheet} [C.Tensor] {f g : C.Arr}

theorem Arr.Iso.mul (hf : f.Iso) (hg : g.Iso) : (f*g).Iso := by
  constructor
  · apply mono_of_left_inv (g := f.inv * g.inv)
    (focus (rewrite [← comp_mul_comp, hf.inv_comp, hg.inv_comp, src_mul, id_mul]; rotate_left; exact Eq.symm (src_inv f); exact Eq.symm (src_inv g); with_reducible rfl))
  · apply epi_of_right_inv (g := f.inv * g.inv)
    (focus (rewrite [← comp_mul_comp, hf.comp_inv, hg.comp_inv, tgt_mul, id_mul]; rotate_left; exact tgt_inv f; exact tgt_inv g; with_reducible rfl))

theorem Arr.Iso.inv_mul (hf : f.Iso) (hg : g.Iso) :
    (f*g).inv = f.inv * g.inv := by
  apply (hf.mul hg).inv_eq_of_right (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (tgt_mul (Arr.inv f) (Arr.inv g)) (Eq.trans (congrArg (fun x => x * tgt (Arr.inv g)) (tgt_inv f)) (congrArg (fun x => src f * x) (tgt_inv g)))) (Eq.symm (src_mul f g)))))
  (focus (rewrite [← comp_mul_comp, hf.comp_inv, hg.comp_inv, tgt_mul, id_mul]; rotate_left; exact tgt_inv f; exact tgt_inv g; with_reducible rfl))

@[simp] theorem Ob.inv_swap (X Y : C.Ob) : (X.swap Y).inv = Y.swap X :=
  (iso_swap ..).inv_eq_of_right (by (focus (rename_i auxH0; exact Eq.trans (tgt_swap Y X) (Eq.symm (src_swap X Y))))) (by rw [swap_swap, tgt_swap])

@[simp] theorem Arr.inv_one_arr : (1 : C.Arr).inv = 1 :=
  iso_one.inv_eq_of_right (by (focus (rename_i auxH0; exact Eq.trans tgt_one (Eq.symm src_one)))) (by rw [comp_one src_one, tgt_one, id_one])

end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Maps.Tensor
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Arr Ob

variable {C D : Sheet}

namespace Splits
variable [D.Tensor]

section
variable {ι : Type 1} [Monoid ι] {P : ι → Prop} {ob : ι → D.Ob}
    (s : Splits P ob)

@[simp] theorem src_unit : s.unit.src = ob 1 := s.unit_on.src
@[simp] theorem tgt_unit : s.unit.tgt = 1 := s.unit_on.tgt
@[simp] theorem src_split (X Y) : (s.split X Y).src = ob (X * Y) := (s.split_on X Y).src
@[simp] theorem tgt_split (X Y) : (s.split X Y).tgt = ob X * ob Y := (s.split_on X Y).tgt


end

variable [Monoid C.Ob] {F : C.Map D} (s : Splits F.Dom F.ob)

def one : F.Link :=
  ⟨1, 1, s.dom_one, s.unit, s.unit_on, s.unit_iso⟩

def mul (l m : F.Link) : F.Link :=
  ⟨l.src * m.src, l.tgt * m.tgt, s.dom_mul l.dom m.dom,
    (Arr.comp (l.iso * m.iso)  (s.split l.src m.src)), by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Link.iso l * Link.iso m) (split s (Link.src l) (Link.src m))) (src_split s (Link.src l) (Link.src m)), Eq.trans (tgt_comp (Link.iso l * Link.iso m) (split s (Link.src l) (Link.src m))) (Eq.trans (tgt_mul (Link.iso l) (Link.iso m)) (Eq.trans (congrArg (fun x => x * tgt (Link.iso m)) (Link.tgt_iso l)) (congrArg (fun x => Link.tgt l * x) (Link.tgt_iso m))))⟩)), by (focus (rename_i auxH1 auxH0; exact Iso.comp (Iso.mul (Link.isIso l) (Link.isIso m)) (split_iso s (Link.src l) (Link.src m) (Link.dom l) (Link.dom m)) (Eq.trans (tgt_split s (Link.src l) (Link.src m)) (Eq.symm (Eq.trans (src_mul (Link.iso l) (Link.iso m)) (Eq.trans (congrArg (fun x => x * src (Link.iso m)) (Link.src_iso l)) (congrArg (fun x => ob F (Link.src l) * x) (Link.src_iso m))))))))⟩

@[simp] theorem src_one : s.one.src = 1 := rfl
@[simp] theorem tgt_one : s.one.tgt = 1 := rfl
@[simp] theorem src_mul (l m : F.Link) : (s.mul l m).src = l.src * m.src := rfl
@[simp] theorem tgt_mul (l m : F.Link) : (s.mul l m).tgt = l.tgt * m.tgt := rfl
theorem iso_one : s.one.iso = s.unit := rfl
theorem iso_mul (l m : F.Link) :
    (s.mul l m).iso = (Arr.comp (l.iso * m.iso)  (s.split l.src m.src)) := rfl

theorem one_mul (l : F.Link) : s.mul s.one l = l := by
  apply Link.ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (src_mul s (one s) l) (Eq.trans (congrArg (fun x => x * Link.src l) (src_one s)) (plainOneMul (Link.src l))))))
  (focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp', tgt_unit, Link.src_iso,
    comp_assoc, split_one_mul, id_one, plainOneMul, comp_id]; rotate_left; exact Link.src_iso l; exact Link.dom l; with_reducible rfl))

theorem mul_one (l : F.Link) : s.mul l s.one = l := by
  apply Link.ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (src_mul s l (one s)) (Eq.trans (congrArg (fun x => Link.src l * x) (src_one s)) (plainMulOne (Link.src l))))))
  (focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp, tgt_unit, Link.src_iso,
    comp_assoc, split_mul_one, id_one, plainMulOne, comp_id]; rotate_left; exact Link.src_iso l; exact Link.dom l; with_reducible rfl))

theorem mul_assoc (l m n : F.Link) : s.mul (s.mul l m) n = s.mul l (s.mul m n) := by
  apply Link.ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (src_mul s (mul s l m) n) (Eq.trans (congrArg (fun x => x * Link.src n) (src_mul s l m)) (plainMulAssoc (Link.src l) (Link.src m) (Link.src n)))) (Eq.symm (Eq.trans (src_mul s l (mul s m n)) (congrArg (fun x => Link.src l * x) (src_mul s m n)))))))
  rw [iso_mul, iso_mul, s.iso_mul l, iso_mul, src_mul, src_mul]
  calc
    _ = (Arr.comp ((l.iso * m.iso * n.iso)) 
        ((Arr.comp (s.split l.src m.src * (F.ob n.src).id)  (s.split (l.src * m.src) n.src)))) := by
          (focus (rewrite [← comp_assoc, ← comp_mul_comp, comp_id]; rotate_left; exact Link.src_iso n; (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_split s (Link.src l) (Link.src m)) (Eq.symm (Eq.trans (Arr.src_mul (Link.iso l) (Link.iso m)) (Eq.trans (congrArg (fun x => x * src (Link.iso m)) (Link.src_iso l)) (congrArg (fun x => ob F (Link.src l) * x) (Link.src_iso m))))))); exact Eq.trans (tgt_id (ob F (Link.src n))) (Eq.symm (Link.src_iso n)); with_reducible rfl))
    _ = _ := by
          (focus (rewrite [split_assoc, plainMulAssoc, ← comp_assoc, ← comp_mul_comp, comp_id]; rotate_left; exact Link.src_iso l; exact Eq.trans (tgt_id (ob F (Link.src l))) (Eq.symm (Link.src_iso l)); (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_split s (Link.src m) (Link.src n)) (Eq.symm (Eq.trans (Arr.src_mul (Link.iso m) (Link.iso n)) (Eq.trans (congrArg (fun x => x * src (Link.iso n)) (Link.src_iso m)) (congrArg (fun x => ob F (Link.src m) * x) (Link.src_iso n))))))); exact Link.dom l; exact Link.dom m; exact Link.dom n; with_reducible rfl))

theorem arr_mul_iff (l m n p : F.Link) {f g h : C.Arr}
    (tf : (Arr.On (f)  (l.src)  (n.src))) (tg : (Arr.On (g)  (m.src)  (p.src)))
    (th : (Arr.On (h)  (l.src * m.src)  (n.src * p.src))) :
    (s.mul l m).arr (s.mul n p) h = l.arr n f * m.arr p g ↔
      (Arr.comp (F.arr f * F.arr g)  (s.split l.src m.src)) = (Arr.comp (s.split n.src p.src)  (F.arr h)) := by
  (focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.arr n f * _), ← comp_mul_comp,
    Link.arr_iso, Link.arr_iso, comp_mul_comp, comp_assoc, comp_assoc,
    Mono.cancel_iff, eq_comm]; rotate_left; (focus (rename_i auxH1 _; exact Iso.mono (Iso.mul (Link.isIso n) (Link.isIso p)))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_comp (split s (Link.src n) (Link.src p)) (arr F h)) (tgt_split s (Link.src n) (Link.src p))) (Eq.symm (Eq.trans (Arr.src_mul (Link.iso n) (Link.iso p)) (Eq.trans (congrArg (fun x => x * src (Link.iso p)) (Link.src_iso n)) (congrArg (fun x => ob F (Link.src n) * x) (Link.src_iso p))))))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_comp (arr F f * arr F g) (split s (Link.src l) (Link.src m))) (Eq.trans (Arr.tgt_mul (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => x * tgt (arr F g)) (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff tf))))) (congrArg (fun x => F.5 (Link.src n) * x) (Eq.trans (tgt_arr F g) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff tg)))))))) (Eq.symm (Eq.trans (Arr.src_mul (Link.iso n) (Link.iso p)) (Eq.trans (congrArg (fun x => x * src (Link.iso p)) (Link.src_iso n)) (congrArg (fun x => ob F (Link.src n) * x) (Link.src_iso p))))))); exact Eq.trans (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff tf)))) (Eq.symm (Link.src_iso n)); exact Eq.trans (Eq.trans (tgt_arr F g) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff tg)))) (Eq.symm (Link.src_iso p)); exact And.left (Iff.mp on_iff tg); exact And.left (Iff.mp on_iff tf); exact Eq.trans (Link.tgt_iso l) (Eq.symm (Link.src_arr l n f)); exact Eq.trans (Link.tgt_iso m) (Eq.symm (Link.src_arr m p g)); (focus (rename_i auxH1 auxH0; exact Eq.trans (And.left (Iff.mp on_iff th)) (Eq.symm (src_mul s l m)))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (Eq.trans (Link.src_arr (mul s l m) (mul s n p) h) (tgt_mul s l m))))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (Eq.trans (Arr.src_mul (Link.arr l n f) (Link.arr m p g)) (Eq.trans (congrArg (fun x => x * src (Link.arr m p g)) (Link.src_arr l n f)) (congrArg (fun x => Link.tgt l * x) (Link.src_arr m p g))))))); with_reducible rfl))

theorem arr_swap_iff (l m : F.Link) {h : C.Arr} (t : (Arr.On (h)  (l.src * m.src)  (m.src * l.src))) :
    (s.mul l m).arr (s.mul m l) h = l.tgt.swap m.tgt ↔
      (Arr.comp ((F.ob l.src).swap (F.ob m.src))  (s.split l.src m.src)) = (Arr.comp (s.split m.src l.src)  (F.arr h)) := by
  (focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.tgt.swap _), swap_nat_on l.iso_on m.iso_on,
    comp_assoc, comp_assoc, Mono.cancel_iff, eq_comm]; rotate_left; (focus (rename_i auxH1 _; exact Iso.mono (Iso.mul (Link.isIso m) (Link.isIso l)))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_comp (split s (Link.src m) (Link.src l)) (arr F h)) (tgt_split s (Link.src m) (Link.src l))) (Eq.symm (Eq.trans (Arr.src_mul (Link.iso m) (Link.iso l)) (Eq.trans (congrArg (fun x => x * src (Link.iso l)) (Link.src_iso m)) (congrArg (fun x => ob F (Link.src m) * x) (Link.src_iso l))))))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (tgt_comp (swap (ob F (Link.src l)) (ob F (Link.src m))) (split s (Link.src l) (Link.src m))) (tgt_swap (ob F (Link.src l)) (ob F (Link.src m)))) (Eq.symm (Eq.trans (Arr.src_mul (Link.iso m) (Link.iso l)) (Eq.trans (congrArg (fun x => x * src (Link.iso l)) (Link.src_iso m)) (congrArg (fun x => ob F (Link.src m) * x) (Link.src_iso l))))))); (focus (rename_i auxH1 auxH0; exact Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (src_mul s l m)))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (Eq.trans (Link.src_arr (mul s l m) (mul s m l) h) (tgt_mul s l m))))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (mul s l m)) (tgt_mul s l m)) (Eq.symm (src_swap (Link.tgt l) (Link.tgt m))))); with_reducible rfl))

end Splits

variable [C.Tensor] [D.Tensor] (F : C.Map D)
variable {X Y Z W : C.Ob} {f g : C.Arr}

section
variable [F.Sym]

theorem dom_one : F.Dom 1 := F.splits.dom_one
theorem dom_mul (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.splits.dom_mul d e

theorem unit_on : (Arr.On (F.unit)  (F.ob 1)  (1)) := F.splits.unit_on
@[simp] theorem src_unit : F.unit.src = F.ob 1 := F.unit_on.src
@[simp] theorem tgt_unit : F.unit.tgt = 1 := F.unit_on.tgt
theorem iso_unit : F.unit.Iso := F.splits.unit_iso

theorem split_on (X Y) : (Arr.On (F.split X Y)  (F.ob (X * Y))  (F.ob X * F.ob Y)) :=
  F.splits.split_on X Y
@[simp] theorem src_split (X Y) : (F.split X Y).src = F.ob (X * Y) :=
  (F.split_on X Y).src
@[simp] theorem tgt_split (X Y) : (F.split X Y).tgt = F.ob X * F.ob Y :=
  (F.split_on X Y).tgt
theorem iso_split (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Iso :=
  F.splits.split_iso X Y d e

theorem split_one_mul (d : F.Dom X) :
    (Arr.comp (F.unit * (F.ob X).id)  (F.split 1 X)) = (F.ob X).id := F.splits.split_one_mul X d
theorem split_mul_one (d : F.Dom X) :
    (Arr.comp ((F.ob X).id * F.unit)  (F.split X 1)) = (F.ob X).id := F.splits.split_mul_one X d

theorem split_assoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    (Arr.comp (F.split X Y * (F.ob Z).id)  (F.split (X * Y) Z)) =
      (Arr.comp ((F.ob X).id * F.split Y Z)  (F.split X (Y * Z))) :=
  F.splits.split_assoc X Y Z d e k

theorem split_nat (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g)  (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt)  (F.arr (f * g))) :=
  Sym.natural f g d e k v

theorem split_nat_on (hf : (Arr.On (f)  (X)  (Y))) (hg : (Arr.On (g)  (Z)  (W)))
    (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (v : F.Dom W) :
    (Arr.comp (F.arr f * F.arr g)  (F.split X Z)) = (Arr.comp (F.split Y W)  (F.arr (f * g))) := by
  rcases hf with ⟨rfl, rfl⟩
  rcases hg with ⟨rfl, rfl⟩
  exact F.split_nat d e k v

theorem split_nat_src (hf : f.src = X) (hg : g.src = Y)
    (d : F.Dom X) (e : F.Dom f.tgt) (k : F.Dom Y) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g)  (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt)  (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_nat_tgt (hf : f.tgt = X) (hg : g.tgt = Y)
    (d : F.Dom f.src) (e : F.Dom X) (k : F.Dom g.src) (v : F.Dom Y) :
    (Arr.comp (F.arr f * F.arr g)  (F.split f.src g.src)) = (Arr.comp (F.split X Y)  (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_swap (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp ((F.ob X).swap (F.ob Y))  (F.split X Y)) = (Arr.comp (F.split Y X)  (F.arr (X.swap Y))) :=
  Sym.swap X Y d e

namespace Link

instance : Monoid F.Link where
  one := F.splits.one
  mul := F.splits.mul
  one_mul := F.splits.one_mul
  mul_one := F.splits.mul_one
  mul_assoc := F.splits.mul_assoc

@[simp] theorem src_one : (1 : F.Link).src = 1 := rfl
@[simp] theorem tgt_one : (1 : F.Link).tgt = 1 := rfl
theorem iso_one : (1 : F.Link).iso = F.unit := rfl

theorem arr_one : (1 : F.Link).arr 1 1 = 1 := by (focus (rewrite [← id_one, arr_id_of, tgt_one, id_one]; rotate_left; (focus (rename_i auxH2 auxH1 auxH0; exact Eq.symm (src_one F))); with_reducible rfl))

variable {F}

@[simp] theorem src_mul (l m : F.Link) : (l * m).src = l.src * m.src := rfl
@[simp] theorem tgt_mul (l m : F.Link) : (l * m).tgt = l.tgt * m.tgt := rfl
theorem iso_mul (l m : F.Link) :
    (l * m).iso = (Arr.comp (l.iso * m.iso)  (F.split l.src m.src)) := rfl

theorem arr_mul (l m n p : F.Link) (hf : (Arr.On (f)  (l.src)  (n.src))) (hg : (Arr.On (g)  (m.src)  (p.src))) :
    (l * m).arr (n * p) (f * g) = l.arr n f * m.arr p g :=
  (F.splits.arr_mul_iff l m n p hf hg (hf.mul hg)).mpr
    (F.split_nat_on hf hg l.dom n.dom m.dom p.dom)

theorem arr_swap (l m : F.Link) :
    (l * m).arr (m * l) (l.src.swap m.src) = l.tgt.swap m.tgt :=
  (F.splits.arr_swap_iff l m (swap_on ..)).mpr (F.split_swap l.dom m.dom)

theorem arr_swap_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l * m).arr (m * l) (X.swap Y) = l.tgt.swap m.tgt := by subst X Y; exact arr_swap l m

theorem cmp_mul (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  (focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, id_mul, arr_mul, arr_id_cmp, arr_id_cmp]; rotate_left; exact Eq.refl (src m); exact Eq.refl (src l); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (src l)) h) (Eq.symm h), Eq.trans (tgt_id (src l)) h⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (src m)) k) (Eq.symm k), Eq.trans (tgt_id (src m)) k⟩; with_reducible rfl))

theorem commute_of_apart (l m : F.Link)
    (s : l.src.Apart m.src) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply eq_of_cmp s.eq
  (focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, ← s.swap, arr_swap, t.swap, tgt_mul]; with_reducible rfl))

end Link

theorem iso_mul_link (d : F.Dom X) (e : F.Dom Y) :
    (F.link X * F.link Y).iso = F.split X Y := by
  (focus (rewrite [Link.iso_mul, iso_link, iso_link, src_link, src_link, ← id_mul, id_comp]; rotate_left; (focus (rename_i auxH2 auxH1 auxH0; exact tgt_split F X Y)); exact e; exact d; exact e; exact d; with_reducible rfl))

section
variable [F.StrictMul]

theorem unit_eq_one : F.unit = 1 := StrictMul.unit_one

theorem split_id (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = (F.ob X * F.ob Y).id := StrictMul.split_id X Y d e

theorem ob_one : F.ob 1 = 1 := by simpa using congrArg Arr.src F.unit_eq_one
theorem ob_mul (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X * Y) = F.ob X * F.ob Y := by simpa using congrArg Arr.src (F.split_id d e)

theorem arr_one : F.arr 1 = 1 := by (focus (rewrite [← id_one, arr_id, ob_one, id_one]; rotate_left; (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_one F)); with_reducible rfl))
theorem arr_mul (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have h := F.split_nat d e k v
  (focus (rewrite [split_id, split_id, comp_id, id_comp] at h; rotate_left; (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (tgt_arr F (f * g)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_mul f g)) (ob_mul F e v)))); (focus (rename_i auxH2 _ _; exact Eq.trans (src_mul (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => x * src (arr F g)) (src_arr F f)) (congrArg (fun x => ob F (src f) * x) (src_arr F g))))); exact e; exact v; exact d; exact k))
  exact h.symm

theorem arr_swap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) := by
  have h := F.split_swap d e
  (focus (rewrite [split_id, split_id, comp_id, id_comp] at h; rotate_left; (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (tgt_arr F (swap X Y)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_swap X Y)) (ob_mul F e d)))); (focus (rename_i auxH2 _ _; exact src_swap (ob F X) (ob F Y))); exact e; exact d; exact d; exact e))
  exact h.symm

theorem apart_ob (d : F.Dom X) (e : F.Dom Y) (h : X.Apart Y) :
    (F.ob X).Apart (F.ob Y) := by (focus (rewrite [Apart, ← arr_swap, h.swap, arr_id, ob_mul]; rotate_left; exact d; exact e; (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_mul F d e)); exact d; exact e; with_reducible rfl))

theorem link_one : F.link 1 = 1 := by
  apply Link.ext (by (focus (rename_i auxH3 auxH2 auxH1 _; exact Eq.trans (src_link F (dom_one F)) (Eq.symm (Link.src_one F))))); (focus (rewrite [iso_link, ob_one, id_one, Link.iso_one, unit_eq_one]; rotate_left; (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_one F)); with_reducible rfl))

theorem link_mul (d : F.Dom X) (e : F.Dom Y) :
    F.link (X * Y) = F.link X * F.link Y := by
  apply Link.ext (by (focus (rename_i auxH3 auxH2 auxH1 _; exact Eq.trans (src_link F (dom_mul F d e)) (Eq.symm (Eq.trans (Link.src_mul (link F X) (link F Y)) (Eq.trans (congrArg (fun x => x * Link.src (link F Y)) (src_link F d)) (congrArg (fun x => X * x) (src_link F e)))))))); (focus (rewrite [iso_link, ob_mul, iso_mul_link, split_id]; rotate_left; exact d; exact e; exact d; exact e; exact d; exact e; (focus (rename_i auxH3 auxH2 auxH1 _; exact dom_mul F d e)); with_reducible rfl))

end
end

omit [D.Tensor] in
theorem dom_tag [C.Tag] (d : F.Dom X) (r : ℝ) : F.Dom (X.tag r) := by
  simpa using F.dom_iso (iso_enter X r) (by (focus (rename_i auxH1 auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_enter X r)) d)))

variable [C.Tag] [D.Tag]

namespace Link
variable {F}

def tag (l : F.Link) (r : ℝ) : F.Link := l.step (l.src.enter r) (l.tgt.enter r)

@[simp] theorem src_tag (l : F.Link) (r : ℝ) : (l.tag r).src = l.src.tag r := by
  unfold tag; (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (src_step l (src_enter (src l) r) (src_enter (tgt l) r) (iso_enter (src l) r) (iso_enter (tgt l) r)) (tgt_enter (src l) r)))
@[simp] theorem tgt_tag (l : F.Link) (r : ℝ) : (l.tag r).tgt = l.tgt.tag r := by
  unfold tag; (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (tgt_step l (src_enter (src l) r) (src_enter (tgt l) r) (iso_enter (src l) r) (iso_enter (tgt l) r)) (tgt_enter (tgt l) r)))

theorem arr_enter (l : F.Link) (r : ℝ) :
    l.arr (l.tag r) (l.src.enter r) = l.tgt.enter r := by (focus (rewrite [tag, arr_step]; rotate_left; (focus (rename_i auxH3 _ auxH1 _; exact src_enter (src l) r)); (focus (rename_i auxH2 _ auxH0; exact src_enter (tgt l) r)); (focus (rename_i auxH3 _ auxH1 _; exact iso_enter (src l) r)); (focus (rename_i auxH2 _ auxH0; exact iso_enter (tgt l) r)); with_reducible rfl))
theorem arr_enter_of (l : F.Link) (h : X = l.src) (r : ℝ) :
    l.arr (l.tag r) (X.enter r) = l.tgt.enter r := by subst X; exact arr_enter ..

theorem eq_tag {l m : F.Link} {r : ℝ} (h : m.src = l.src.tag r)
    (e : l.arr m (l.src.enter r) = l.tgt.enter r) : m = l.tag r :=
  ext_epi (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans h (Eq.symm (src_tag l r))))) (by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Eq.trans (tgt_enter (src l) r) (Eq.symm (src_tag l r))))) (e.trans (arr_enter l r).symm) (by rw [arr_enter]; (focus (rename_i auxH2 _ auxH0; exact Iso.epi (iso_enter (tgt l) r))))

theorem tag_commute [F.Sym] (l m : F.Link) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) := by
  apply commute_of_apart
  · simpa using tag_apart l.src m.src h
  · simpa using tag_apart l.tgt m.tgt h

end Link

variable [F.StrictTag]

theorem arr_enter (d : F.Dom X) (r : ℝ) :
    F.arr (X.enter r) = (F.ob X).enter r := StrictTag.enter X r d
theorem ob_tag (d : F.Dom X) (r : ℝ) :
    F.ob (X.tag r) = (F.ob X).tag r := by simpa using congrArg Arr.tgt (F.arr_enter d r)
theorem link_tag (d : F.Dom X) (r : ℝ) :
    F.link (X.tag r) = (F.link X).tag r := by
  apply Link.eq_tag (by (focus (rename_i auxH4 _ auxH2 _ _; exact Eq.trans (src_link F (dom_tag F d r)) (Eq.symm (congrArg (fun x => tag x r) (src_link F d))))))
  (focus (rewrite [src_link, link_arr, arr_enter, tgt_link]; rotate_left; exact d; exact d; (focus (rename_i auxH4 _ auxH2 _ _; exact Iff.mpr on_iff ⟨src_enter X r, tgt_enter X r⟩)); exact d; (focus (rename_i auxH4 _ auxH2 _ _; exact dom_tag F d r)); exact d; with_reducible rfl))

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.TensorComp
section
namespace Conjectures.Bsd.SeedC03.Sheet

open Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]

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
  unit_on := by (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans src_one (Eq.symm (inclusion_ob P 1)), tgt_one⟩))
  split_on _ _ := by (focus (rename_i auxH6 _ _ auxH3 _ auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_id (auxH1 * auxH0)) (Eq.symm (inclusion_ob P (auxH1 * auxH0))), Eq.trans (tgt_id (auxH1 * auxH0)) (Eq.symm (Eq.trans (congrArg (fun x => x * ob (inclusion P) auxH0) (inclusion_ob P auxH1)) (congrArg (fun x => auxH1 * x) (inclusion_ob P auxH0))))⟩))
  unit_iso := by (focus (rename_i auxH4 _ _ _ _; exact iso_one))
  split_iso _ _ _ _ := by (focus (rename_i auxH8 _ _ _ _ auxH3 auxH2 _ _; exact iso_id (auxH3 * auxH2)))
  split_one_mul _ _ := by simp; exact comp_id rfl
  split_mul_one _ _ := by simp; exact comp_id rfl
  split_assoc _ _ _ _ _ _ := by simp [← id_mul, mul_assoc]
  natural _ _ _ _ _ _ := by simp
  swap _ _ _ _ := by simp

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
    (focus (rewrite [map_id, inf_eq_left.mpr]; rotate_left; (focus (rename_i auxH13 _ _ _ _ auxH8 auxH7 auxH6 _ _ auxH3 auxH2 auxH1 auxH0; exact Cut.mul_le_full auxH1 auxH0)); with_reducible rfl))

end

variable {X Y : C.Ob}

section
variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

private theorem dom_ob_one : G.Dom (F.ob 1) := by
  simpa using (G.dom_iso_iff F.iso_unit).mpr (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_unit F)) (dom_one G))))

private theorem dom_ob_mul (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    G.Dom (F.ob (X * Y)) := by
  simpa using (G.dom_iso_iff (F.iso_split d.1 e.1)).mpr (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F X Y)) (dom_mul G (And.right (Iff.mp (comp_dom G F X) d)) (And.right (Iff.mp (comp_dom G F Y) e))))))

private theorem unit_link :
    (Arr.comp (G.unit)  (G.arr F.unit)) = (G.link (F.ob 1)).arr 1 F.unit := by
  symm
  apply Link.arr_eq _ _ (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (src_unit F) (Eq.symm (src_link G (dom_ob_one G F)))))) (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (src_comp (unit G) (arr G (unit F))) (Eq.trans (src_arr G (unit F)) (congrArg (fun x => G.5 x) (src_unit F)))) (Eq.symm (tgt_link G (dom_ob_one G F))))))
  (focus (rewrite [iso_link, comp_id, Link.iso_one]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (src_comp (unit G) (arr G (unit F))) (Eq.trans (src_arr G (unit F)) (congrArg (fun x => G.5 x) (src_unit F))))); (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact dom_ob_one G F)); with_reducible rfl))

private theorem split_link (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (Arr.comp (G.split (F.ob X) (F.ob Y))  (G.arr (F.split X Y))) =
    (G.link (F.ob (X * Y))).arr (G.link (F.ob X) * G.link (F.ob Y)) (F.split X Y) := by
  symm
  apply Link.arr_eq _ _ (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (src_split F X Y) (Eq.symm (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F X) ⟨And.left (Iff.mp (comp_dom G F X) d), And.right (Iff.mp (comp_dom G F X) d)⟩) (Iff.mpr (comp_dom G F Y) ⟨And.left (Iff.mp (comp_dom G F Y) e), And.right (Iff.mp (comp_dom G F Y) e)⟩))))))) (by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (src_comp (split G (ob F X) (ob F Y)) (arr G (split F X Y))) (Eq.trans (src_arr G (split F X Y)) (congrArg (fun x => G.5 x) (src_split F X Y)))) (Eq.symm (tgt_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F X) ⟨And.left (Iff.mp (comp_dom G F X) d), And.right (Iff.mp (comp_dom G F X) d)⟩) (Iff.mpr (comp_dom G F Y) ⟨And.left (Iff.mp (comp_dom G F Y) e), And.right (Iff.mp (comp_dom G F Y) e)⟩)))))))
  (focus (rewrite [iso_link, comp_id, iso_mul_link]; rotate_left; exact And.right (Iff.mp (comp_dom G F X) d); exact And.right (Iff.mp (comp_dom G F Y) e); (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (src_comp (split G (ob F X) (ob F Y)) (arr G (split F X Y))) (Eq.trans (src_arr G (split F X Y)) (congrArg (fun x => G.5 x) (src_split F X Y))))); (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact dom_ob_mul G F (Iff.mpr (comp_dom G F X) ⟨And.left (Iff.mp (comp_dom G F X) d), And.right (Iff.mp (comp_dom G F X) d)⟩) (Iff.mpr (comp_dom G F Y) ⟨And.left (Iff.mp (comp_dom G F Y) e), And.right (Iff.mp (comp_dom G F Y) e)⟩))); with_reducible rfl))

omit [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] in
private theorem comp_id_link_aux (d : (G.comp F).Dom X) :
    ((G.comp F).ob X).id = (G.link (F.ob X)).arr (G.link (F.ob X)) (F.ob X).id := by
  (focus (rewrite [Link.arr_id_of, tgt_link, comp_ob]; rotate_left; exact And.right (Iff.mp (comp_dom G F X) d); exact Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F X) d))); with_reducible rfl))

instance : (G.comp F).Sym where
  dom_one := by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr (comp_dom G F 1) ⟨dom_one F, dom_ob_one G F⟩))
  dom_mul _ _ := by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr (comp_dom G F (auxH3 * auxH2)) ⟨dom_mul F (And.left (Iff.mp (comp_dom G F auxH3) auxH1)) (And.left (Iff.mp (comp_dom G F auxH2) auxH0)), dom_ob_mul G F (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH1), And.right (Iff.mp (comp_dom G F auxH3) auxH1)⟩) (Iff.mpr (comp_dom G F auxH2) ⟨And.left (Iff.mp (comp_dom G F auxH2) auxH0), And.right (Iff.mp (comp_dom G F auxH2) auxH0)⟩)⟩))
  unit := (Arr.comp (G.unit)  (G.arr F.unit))
  split X Y := (Arr.comp (G.split (F.ob X) (F.ob Y))  (G.arr (F.split X Y)))
  unit_on := by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (unit G) (arr G (unit F))) (Eq.trans (src_arr G (unit F)) (congrArg (fun x => G.5 x) (src_unit F)))) (Eq.symm (comp_ob G F 1)), Eq.trans (tgt_comp (unit G) (arr G (unit F))) (tgt_unit G)⟩))
  split_on _ _ := by (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split G (ob F auxH1) (ob F auxH0)) (arr G (split F auxH1 auxH0))) (Eq.trans (src_arr G (split F auxH1 auxH0)) (congrArg (fun x => G.5 x) (src_split F auxH1 auxH0)))) (Eq.symm (comp_ob G F (auxH1 * auxH0))), Eq.trans (Eq.trans (tgt_comp (split G (ob F auxH1) (ob F auxH0)) (arr G (split F auxH1 auxH0))) (tgt_split G (ob F auxH1) (ob F auxH0))) (Eq.symm (Eq.trans (congrArg (fun x => x * ob (comp G F) auxH0) (comp_ob G F auxH1)) (congrArg (fun x => ob G (ob F auxH1) * x) (comp_ob G F auxH0))))⟩))
  unit_iso := by (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iso.comp (iso_unit G) (iso_arr G (iso_unit F) (Eq.mpr (congrArg (fun x => G.1 x) (src_unit F)) (dom_ob_one G F))) (Eq.trans (Eq.trans (tgt_arr G (unit F)) (congrArg (fun x => G.5 x) (tgt_unit F))) (Eq.symm (src_unit G)))))
  split_iso _ _ _ _ := by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iso.comp (iso_split G (And.right (Iff.mp (comp_dom G F auxH3) auxH1)) (And.right (Iff.mp (comp_dom G F auxH2) auxH0))) (iso_arr G (iso_split F (And.left (Iff.mp (comp_dom G F auxH3) auxH1)) (And.left (Iff.mp (comp_dom G F auxH2) auxH0))) (Eq.mpr (congrArg (fun x => G.1 x) (src_split F auxH3 auxH2)) (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH1), And.right (Iff.mp (comp_dom G F auxH3) auxH1)⟩) (Iff.mpr (comp_dom G F auxH2) ⟨And.left (Iff.mp (comp_dom G F auxH2) auxH0), And.right (Iff.mp (comp_dom G F auxH2) auxH0)⟩)))) (Eq.trans (Eq.trans (tgt_arr G (split F auxH3 auxH2)) (congrArg (fun x => G.5 x) (tgt_split F auxH3 auxH2))) (Eq.symm (src_split G (ob F auxH3) (ob F auxH2))))))
  split_one_mul _ _ := by
    (focus (rewrite [unit_link, comp_id_link_aux, ← Link.arr_mul, split_link, ← Link.arr_comp,
      split_one_mul, one_mul, one_mul]; rotate_left; (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp (comp_dom G F auxH1) auxH0))); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split F 1 auxH1) (congrArg (fun x => F.5 x) (one_mul auxH1))) (Eq.symm (Eq.trans (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F 1) ⟨dom_one F, dom_ob_one G F⟩) (Iff.mpr (comp_dom G F auxH1) ⟨And.left (Iff.mp (comp_dom G F auxH1) auxH0), And.right (Iff.mp (comp_dom G F auxH1) auxH0)⟩))) (congrArg (fun x => F.5 x) (one_mul auxH1)))), Eq.trans (tgt_split F 1 auxH1) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F 1)) (link G (ob F auxH1))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH1))) (src_link G (dom_ob_one G F))) (congrArg (fun x => ob F 1 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0)))))))⟩)); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (unit F) (Ob.id (ob F auxH1))) (Eq.trans (congrArg (fun x => x * src (Ob.id (ob F auxH1))) (src_unit F)) (congrArg (fun x => ob F 1 * x) (src_id (ob F auxH1))))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F 1)) (link G (ob F auxH1))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH1))) (src_link G (dom_ob_one G F))) (congrArg (fun x => ob F 1 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0))))))), Eq.trans (Eq.trans (tgt_mul (unit F) (Ob.id (ob F auxH1))) (Eq.trans (Eq.trans (congrArg (fun x => x * tgt (Ob.id (ob F auxH1))) (tgt_unit F)) (congrArg (fun x => 1 * x) (tgt_id (ob F auxH1)))) (one_mul (ob F auxH1)))) (Eq.symm (Eq.trans (Link.src_mul 1 (link G (ob F auxH1))) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH1))) (Link.src_one G)) (congrArg (fun x => 1 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0))))) (one_mul (ob F auxH1)))))⟩)); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr (comp_dom G F 1) ⟨dom_one F, dom_ob_one G F⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr (comp_dom G F auxH1) ⟨And.left (Iff.mp (comp_dom G F auxH1) auxH0), And.right (Iff.mp (comp_dom G F auxH1) auxH0)⟩)); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_unit F) (Eq.symm (src_link G (dom_ob_one G F))), Eq.trans (tgt_unit F) (Eq.symm (Link.src_one G))⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_id (ob F auxH1)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0)))), Eq.trans (tgt_id (ob F auxH1)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0))))⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr (comp_dom G F auxH1) ⟨And.left (Iff.mp (comp_dom G F auxH1) auxH0), And.right (Iff.mp (comp_dom G F auxH1) auxH0)⟩)); with_reducible rfl))
  split_mul_one _ _ := by
    (focus (rewrite [unit_link, comp_id_link_aux, ← Link.arr_mul, split_link, ← Link.arr_comp,
      split_mul_one, mul_one, mul_one]; rotate_left; (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp (comp_dom G F auxH1) auxH0))); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split F auxH1 1) (congrArg (fun x => F.5 x) (mul_one auxH1))) (Eq.symm (Eq.trans (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH1) ⟨And.left (Iff.mp (comp_dom G F auxH1) auxH0), And.right (Iff.mp (comp_dom G F auxH1) auxH0)⟩) (Iff.mpr (comp_dom G F 1) ⟨dom_one F, dom_ob_one G F⟩))) (congrArg (fun x => F.5 x) (mul_one auxH1)))), Eq.trans (tgt_split F auxH1 1) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH1)) (link G (ob F 1))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F 1))) (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0)))) (congrArg (fun x => ob F auxH1 * x) (src_link G (dom_ob_one G F))))))⟩)); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Ob.id (ob F auxH1)) (unit F)) (Eq.trans (congrArg (fun x => x * src (unit F)) (src_id (ob F auxH1))) (congrArg (fun x => ob F auxH1 * x) (src_unit F)))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH1)) (link G (ob F 1))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F 1))) (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0)))) (congrArg (fun x => ob F auxH1 * x) (src_link G (dom_ob_one G F)))))), Eq.trans (Eq.trans (tgt_mul (Ob.id (ob F auxH1)) (unit F)) (Eq.trans (Eq.trans (congrArg (fun x => x * tgt (unit F)) (tgt_id (ob F auxH1))) (congrArg (fun x => ob F auxH1 * x) (tgt_unit F))) (mul_one (ob F auxH1)))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH1)) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0)))) (congrArg (fun x => ob F auxH1 * x) (Link.src_one G))) (mul_one (ob F auxH1)))))⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr (comp_dom G F auxH1) ⟨And.left (Iff.mp (comp_dom G F auxH1) auxH0), And.right (Iff.mp (comp_dom G F auxH1) auxH0)⟩)); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr (comp_dom G F 1) ⟨dom_one F, dom_ob_one G F⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_id (ob F auxH1)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0)))), Eq.trans (tgt_id (ob F auxH1)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH1) auxH0))))⟩)); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_unit F) (Eq.symm (src_link G (dom_ob_one G F))), Eq.trans (tgt_unit F) (Eq.symm (Link.src_one G))⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr (comp_dom G F auxH1) ⟨And.left (Iff.mp (comp_dom G F auxH1) auxH0), And.right (Iff.mp (comp_dom G F auxH1) auxH0)⟩)); with_reducible rfl))
  split_assoc _ _ _ _ _ _ := by
    (focus (rewrite [split_link, split_link, split_link, split_link, comp_id_link_aux, comp_id_link_aux,
      ← Link.arr_mul, ← Link.arr_mul, ← Link.arr_comp, ← Link.arr_comp,
      split_assoc, mul_assoc, mul_assoc]; rotate_left; (focus (rename_i auxH5 _ _ auxH2 _ _; exact And.left (Iff.mp (comp_dom G F auxH5) auxH2))); (focus (rename_i auxH4 _ _ auxH1 _; exact And.left (Iff.mp (comp_dom G F auxH4) auxH1))); (focus (rename_i auxH3 _ _ auxH0; exact And.left (Iff.mp (comp_dom G F auxH3) auxH0))); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_split F auxH5 (auxH4 * auxH3)) (Eq.symm (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩) (Iff.mpr (comp_dom G F (auxH4 * auxH3)) ⟨dom_mul F (And.left (Iff.mp (comp_dom G F auxH4) auxH1)) (And.left (Iff.mp (comp_dom G F auxH3) auxH0)), dom_ob_mul G F (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)⟩)))), Eq.trans (tgt_split F auxH5 (auxH4 * auxH3)) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH5)) (link G (ob F (auxH4 * auxH3)))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F (auxH4 * auxH3)))) (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2)))) (congrArg (fun x => ob F auxH5 * x) (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Ob.id (ob F auxH5)) (split F auxH4 auxH3)) (Eq.trans (congrArg (fun x => x * src (split F auxH4 auxH3)) (src_id (ob F auxH5))) (congrArg (fun x => ob F auxH5 * x) (src_split F auxH4 auxH3)))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH5)) (link G (ob F (auxH4 * auxH3)))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F (auxH4 * auxH3)))) (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2)))) (congrArg (fun x => ob F auxH5 * x) (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩))))))), Eq.trans (Eq.trans (tgt_mul (Ob.id (ob F auxH5)) (split F auxH4 auxH3)) (Eq.trans (congrArg (fun x => x * tgt (split F auxH4 auxH3)) (tgt_id (ob F auxH5))) (congrArg (fun x => ob F auxH5 * x) (tgt_split F auxH4 auxH3)))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH5)) (link G (ob F auxH4) * link G (ob F auxH3))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH4) * link G (ob F auxH3))) (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2)))) (congrArg (fun x => ob F auxH5 * x) (Eq.trans (Link.src_mul (link G (ob F auxH4)) (link G (ob F auxH3))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH3))) (src_link G (And.right (Iff.mp (comp_dom G F auxH4) auxH1)))) (congrArg (fun x => ob F auxH4 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0))))))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split F (auxH5 * auxH4) auxH3) (congrArg (fun x => F.5 x) (mul_assoc auxH5 auxH4 auxH3))) (Eq.symm (Eq.trans (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F (auxH5 * auxH4)) ⟨dom_mul F (And.left (Iff.mp (comp_dom G F auxH5) auxH2)) (And.left (Iff.mp (comp_dom G F auxH4) auxH1)), dom_ob_mul G F (Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩) (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩))) (congrArg (fun x => F.5 x) (mul_assoc auxH5 auxH4 auxH3)))), Eq.trans (tgt_split F (auxH5 * auxH4) auxH3) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F (auxH5 * auxH4))) (link G (ob F auxH3))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH3))) (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩) (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)))) (congrArg (fun x => ob F (auxH5 * auxH4) * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0)))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (split F auxH5 auxH4) (Ob.id (ob F auxH3))) (Eq.trans (congrArg (fun x => x * src (Ob.id (ob F auxH3))) (src_split F auxH5 auxH4)) (congrArg (fun x => ob F (auxH5 * auxH4) * x) (src_id (ob F auxH3))))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F (auxH5 * auxH4))) (link G (ob F auxH3))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH3))) (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩) (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)))) (congrArg (fun x => ob F (auxH5 * auxH4) * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0))))))), Eq.trans (Eq.trans (tgt_mul (split F auxH5 auxH4) (Ob.id (ob F auxH3))) (Eq.trans (Eq.trans (congrArg (fun x => x * tgt (Ob.id (ob F auxH3))) (tgt_split F auxH5 auxH4)) (congrArg (fun x => ob F auxH5 * ob F auxH4 * x) (tgt_id (ob F auxH3)))) (mul_assoc (ob F auxH5) (ob F auxH4) (ob F auxH3)))) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH5) * link G (ob F auxH4)) (link G (ob F auxH3))) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH3))) (Eq.trans (Link.src_mul (link G (ob F auxH5)) (link G (ob F auxH4))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH4))) (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2)))) (congrArg (fun x => ob F auxH5 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH4) auxH1))))))) (congrArg (fun x => ob F auxH5 * ob F auxH4 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0))))) (mul_assoc (ob F auxH5) (ob F auxH4) (ob F auxH3)))))⟩)); (focus (rename_i auxH5 _ _ auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (ob F auxH5)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2)))), Eq.trans (tgt_id (ob F auxH5)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 _ auxH4 auxH3 _ auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_split F auxH4 auxH3) (Eq.symm (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)))), Eq.trans (tgt_split F auxH4 auxH3) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH4)) (link G (ob F auxH3))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH3))) (src_link G (And.right (Iff.mp (comp_dom G F auxH4) auxH1)))) (congrArg (fun x => ob F auxH4 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0)))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_split F auxH5 auxH4) (Eq.symm (src_link G (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩) (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)))), Eq.trans (tgt_split F auxH5 auxH4) (Eq.symm (Eq.trans (Link.src_mul (link G (ob F auxH5)) (link G (ob F auxH4))) (Eq.trans (congrArg (fun x => x * Link.src (link G (ob F auxH4))) (src_link G (And.right (Iff.mp (comp_dom G F auxH5) auxH2)))) (congrArg (fun x => ob F auxH5 * x) (src_link G (And.right (Iff.mp (comp_dom G F auxH4) auxH1)))))))⟩)); (focus (rename_i auxH3 _ _ auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_id (ob F auxH3)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0)))), Eq.trans (tgt_id (ob F auxH3)) (Eq.symm (src_link G (And.right (Iff.mp (comp_dom G F auxH3) auxH0))))⟩)); (focus (rename_i auxH5 _ _ auxH2 _ _; exact Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩)); (focus (rename_i auxH3 _ _ auxH0; exact Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)); (focus (rename_i auxH5 _ _ auxH2 _ _; exact Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 _ auxH4 auxH3 _ auxH1 auxH0; exact Iff.mpr (comp_dom G F (auxH4 * auxH3)) ⟨dom_mul F (And.left (Iff.mp (comp_dom G F auxH4) auxH1)) (And.left (Iff.mp (comp_dom G F auxH3) auxH0)), dom_ob_mul G F (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)⟩)); (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)); (focus (rename_i auxH3 _ _ auxH0; exact Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ auxH2 auxH1 _; exact Iff.mpr (comp_dom G F (auxH5 * auxH4)) ⟨dom_mul F (And.left (Iff.mp (comp_dom G F auxH5) auxH2)) (And.left (Iff.mp (comp_dom G F auxH4) auxH1)), dom_ob_mul G F (Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩) (Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)⟩)); (focus (rename_i auxH3 _ _ auxH0; exact Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH0), And.right (Iff.mp (comp_dom G F auxH3) auxH0)⟩)); (focus (rename_i auxH5 _ _ auxH2 _ _; exact Iff.mpr (comp_dom G F auxH5) ⟨And.left (Iff.mp (comp_dom G F auxH5) auxH2), And.right (Iff.mp (comp_dom G F auxH5) auxH2)⟩)); (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mpr (comp_dom G F auxH4) ⟨And.left (Iff.mp (comp_dom G F auxH4) auxH1), And.right (Iff.mp (comp_dom G F auxH4) auxH1)⟩)); with_reducible rfl))
  natural _ _ _ _ _ _ := by
    (focus (rewrite [comp_arr, comp_arr, comp_arr, ← comp_assoc, G.split_nat_src, tgt_arr, tgt_arr,
      comp_assoc, comp_assoc, ← G.arr_comp, ← G.arr_comp, F.split_nat]; rotate_left; (focus (rename_i auxH5 _ auxH3 _ _ _; exact And.left (Iff.mp (comp_dom G F (src auxH5)) auxH3))); (focus (rename_i auxH5 _ _ auxH2 _ _; exact And.left (Iff.mp (comp_dom G F (tgt auxH5)) auxH2))); (focus (rename_i auxH4 _ _ auxH1 _; exact And.left (Iff.mp (comp_dom G F (src auxH4)) auxH1))); (focus (rename_i auxH4 _ _ _ auxH0; exact And.left (Iff.mp (comp_dom G F (tgt auxH4)) auxH0))); (focus (rename_i auxH10 auxH9 _ auxH7 _ auxH5 auxH4 _ _ _ _; exact Eq.trans (Eq.trans (tgt_arr F (auxH5 * auxH4)) (congrArg (fun x => F.5 x) (tgt_mul auxH5 auxH4))) (Eq.symm (src_split F (tgt auxH5) (tgt auxH4))))); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (src_arr F (auxH5 * auxH4)) (congrArg (fun x => F.5 x) (src_mul auxH5 auxH4)))) (dom_ob_mul G F (Iff.mpr (comp_dom G F (src auxH5)) ⟨And.left (Iff.mp (comp_dom G F (src auxH5)) auxH3), And.right (Iff.mp (comp_dom G F (src auxH5)) auxH3)⟩) (Iff.mpr (comp_dom G F (src auxH4)) ⟨And.left (Iff.mp (comp_dom G F (src auxH4)) auxH1), And.right (Iff.mp (comp_dom G F (src auxH4)) auxH1)⟩)))); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_arr F (auxH5 * auxH4)) (congrArg (fun x => F.5 x) (tgt_mul auxH5 auxH4)))) (dom_ob_mul G F (Iff.mpr (comp_dom G F (tgt auxH5)) ⟨And.left (Iff.mp (comp_dom G F (tgt auxH5)) auxH2), And.right (Iff.mp (comp_dom G F (tgt auxH5)) auxH2)⟩) (Iff.mpr (comp_dom G F (tgt auxH4)) ⟨And.left (Iff.mp (comp_dom G F (tgt auxH4)) auxH0), And.right (Iff.mp (comp_dom G F (tgt auxH4)) auxH0)⟩)))); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F (tgt auxH5) (tgt auxH4))) (dom_mul G (And.right (Iff.mp (comp_dom G F (tgt auxH5)) auxH2)) (And.right (Iff.mp (comp_dom G F (tgt auxH4)) auxH0))))); (focus (rename_i auxH10 auxH9 _ auxH7 _ auxH5 auxH4 _ _ _ _; exact Eq.trans (tgt_split F (src auxH5) (src auxH4)) (Eq.symm (Eq.trans (src_mul (arr F auxH5) (arr F auxH4)) (Eq.trans (congrArg (fun x => x * src (arr F auxH4)) (src_arr F auxH5)) (congrArg (fun x => ob F (src auxH5) * x) (src_arr F auxH4))))))); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F (src auxH5) (src auxH4))) (dom_ob_mul G F (Iff.mpr (comp_dom G F (src auxH5)) ⟨And.left (Iff.mp (comp_dom G F (src auxH5)) auxH3), And.right (Iff.mp (comp_dom G F (src auxH5)) auxH3)⟩) (Iff.mpr (comp_dom G F (src auxH4)) ⟨And.left (Iff.mp (comp_dom G F (src auxH4)) auxH1), And.right (Iff.mp (comp_dom G F (src auxH4)) auxH1)⟩)))); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F (src auxH5) (src auxH4))) (dom_mul G (And.right (Iff.mp (comp_dom G F (src auxH5)) auxH3)) (And.right (Iff.mp (comp_dom G F (src auxH4)) auxH1))))); (focus (rename_i auxH9 auxH8 _ auxH6 auxH5 auxH4 _ auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_mul (arr F auxH5) (arr F auxH4)) (Eq.trans (congrArg (fun x => x * tgt (arr F auxH4)) (tgt_arr F auxH5)) (congrArg (fun x => ob F (tgt auxH5) * x) (tgt_arr F auxH4))))) (dom_mul G (And.right (Iff.mp (comp_dom G F (tgt auxH5)) auxH2)) (And.right (Iff.mp (comp_dom G F (tgt auxH4)) auxH0))))); (focus (rename_i auxH5 _ _ _ _ _; exact src_arr F auxH5)); (focus (rename_i auxH4 _ _ _ _; exact src_arr F auxH4)); (focus (rename_i auxH5 _ auxH3 _ _ _; exact And.right (Iff.mp (comp_dom G F (src auxH5)) auxH3))); (focus (rename_i auxH5 _ _ auxH2 _ _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH5)) (And.right (Iff.mp (comp_dom G F (tgt auxH5)) auxH2)))); (focus (rename_i auxH4 _ _ auxH1 _; exact And.right (Iff.mp (comp_dom G F (src auxH4)) auxH1))); (focus (rename_i auxH4 _ _ _ auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_arr F auxH4)) (And.right (Iff.mp (comp_dom G F (tgt auxH4)) auxH0)))); with_reducible rfl))
  swap _ _ _ _ := by
    (focus (rewrite [comp_ob, comp_ob, comp_arr, ← comp_assoc, G.split_swap, comp_assoc, comp_assoc,
      ← G.arr_comp, ← G.arr_comp, F.split_swap]; rotate_left; (focus (rename_i auxH3 _ auxH1 _; exact And.left (Iff.mp (comp_dom G F auxH3) auxH1))); (focus (rename_i auxH2 _ auxH0; exact And.left (Iff.mp (comp_dom G F auxH2) auxH0))); (focus (rename_i auxH8 auxH7 _ auxH5 _ auxH3 auxH2 _ _; exact Eq.trans (Eq.trans (tgt_arr F (swap auxH3 auxH2)) (congrArg (fun x => F.5 x) (tgt_swap auxH3 auxH2))) (Eq.symm (src_split F auxH2 auxH3)))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (src_arr F (swap auxH3 auxH2)) (congrArg (fun x => F.5 x) (src_swap auxH3 auxH2)))) (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH1), And.right (Iff.mp (comp_dom G F auxH3) auxH1)⟩) (Iff.mpr (comp_dom G F auxH2) ⟨And.left (Iff.mp (comp_dom G F auxH2) auxH0), And.right (Iff.mp (comp_dom G F auxH2) auxH0)⟩)))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_arr F (swap auxH3 auxH2)) (congrArg (fun x => F.5 x) (tgt_swap auxH3 auxH2)))) (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH2) ⟨And.left (Iff.mp (comp_dom G F auxH2) auxH0), And.right (Iff.mp (comp_dom G F auxH2) auxH0)⟩) (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH1), And.right (Iff.mp (comp_dom G F auxH3) auxH1)⟩)))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F auxH2 auxH3)) (dom_mul G (And.right (Iff.mp (comp_dom G F auxH2) auxH0)) (And.right (Iff.mp (comp_dom G F auxH3) auxH1))))); (focus (rename_i auxH8 auxH7 _ auxH5 _ auxH3 auxH2 _ _; exact Eq.trans (tgt_split F auxH3 auxH2) (Eq.symm (src_swap (ob F auxH3) (ob F auxH2))))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F auxH3 auxH2)) (dom_ob_mul G F (Iff.mpr (comp_dom G F auxH3) ⟨And.left (Iff.mp (comp_dom G F auxH3) auxH1), And.right (Iff.mp (comp_dom G F auxH3) auxH1)⟩) (Iff.mpr (comp_dom G F auxH2) ⟨And.left (Iff.mp (comp_dom G F auxH2) auxH0), And.right (Iff.mp (comp_dom G F auxH2) auxH0)⟩)))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F auxH3 auxH2)) (dom_mul G (And.right (Iff.mp (comp_dom G F auxH3) auxH1)) (And.right (Iff.mp (comp_dom G F auxH2) auxH0))))); (focus (rename_i auxH7 auxH6 _ auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_swap (ob F auxH3) (ob F auxH2))) (dom_mul G (And.right (Iff.mp (comp_dom G F auxH2) auxH0)) (And.right (Iff.mp (comp_dom G F auxH3) auxH1))))); (focus (rename_i auxH3 _ auxH1 _; exact And.right (Iff.mp (comp_dom G F auxH3) auxH1))); (focus (rename_i auxH2 _ auxH0; exact And.right (Iff.mp (comp_dom G F auxH2) auxH0))); with_reducible rfl))

theorem comp_unit : (G.comp F).unit = (Arr.comp (G.unit)  (G.arr F.unit)) := rfl
theorem comp_split (X Y) :
    (G.comp F).split X Y = (Arr.comp (G.split (F.ob X) (F.ob Y))  (G.arr (F.split X Y))) := rfl

instance [F.StrictMul] [G.StrictMul] : (G.comp F).StrictMul where
  unit_one := by (focus (rewrite [comp_unit, unit_eq_one, unit_eq_one, arr_one, comp_one]; rotate_left; (focus (rename_i auxH4 _ _ _ _; exact src_one)); with_reducible rfl))
  split_id _ _ d e := by
    rw [comp_split, F.split_id d.1 e.1, G.split_id d.2 e.2,
      G.arr_id (G.dom_mul d.2 e.2), G.ob_mul d.2 e.2, id_comp (tgt_id _)]
    rfl

omit [F.Sym] [G.Sym] in
instance [C.Tag] [D.Tag] [E.Tag] [F.StrictTag] [G.StrictTag] :
    (G.comp F).StrictTag where
  enter _ _ _ := by (focus (rewrite [comp_arr, F.arr_enter, G.arr_enter, comp_ob]; rotate_left; (focus (rename_i auxH2 _ auxH0; exact And.right (Iff.mp (comp_dom G F auxH2) auxH0))); (focus (rename_i auxH2 _ auxH0; exact And.left (Iff.mp (comp_dom G F auxH2) auxH0))); with_reducible rfl))

instance [C.Tag] [D.Tag] [E.Tag] [C.Ab] [D.Ab] [E.Ab]
    [F.PP] [G.PP] [F.Strict] [G.Strict] : (G.comp F).Strict where

end

variable [C.Rectangle] [D.Rectangle] (F : C.Map D) [F.Sym] [F.PP] {U V : C.Cut}

theorem split_cut [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  Rect.split_cut _ _ d e _ _ u v

theorem unit_cut : F.unit.map (F.cut 1) = 1 := by
  (focus (rewrite [← full_one, cut_full, map_full, Epi.im, tgt_unit, full_one]; rotate_left; (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact Iso.epi (iso_unit F))); (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact src_unit F)); (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact dom_one F)); with_reducible rfl))

namespace Link
variable {F}

theorem cut_one : (1 : F.Link).cut 1 = 1 := by
  (focus (rewrite [cut_eq, iso_one, unit_cut]; rotate_left; (focus (rename_i auxH5 auxH4 auxH3 _ auxH1 _; exact le_trans Cut.one_le_full (Eq.mpr (congrArg (fun x => full 1 ≤ full x) (src_one F)) (le_refl (full 1))))); with_reducible rfl))

theorem cut_mul [F.Rect] (l m : F.Link) (u : U ≤ l.src.full) (v : V ≤ m.src.full) :
    (l * m).cut (U * V) = l.cut U * m.cut V := by
  (focus (rewrite [cut_eq, cut_eq, cut_eq, iso_mul, map_comp, split_cut, map_mul_cut]; rotate_left; (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => Map.cut F U ≤ full x) (src_iso l)) (Map.cut_le_full F (dom l) u))); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => Map.cut F V ≤ full x) (src_iso m)) (Map.cut_le_full F (dom m) v))); exact dom l; exact dom m; exact u; exact v; exact v; exact u; (focus (rename_i auxH6 auxH5 auxH4 _ auxH2 _ _; exact Eq.mpr (congrArg (fun x => U * V ≤ full x) (src_mul l m)) (Cut.mul_le_full u v))); with_reducible rfl))

end Link

theorem cut_one [F.StrictMul] : F.cut 1 = 1 := by
  (focus (rewrite [← full_one, cut_full, ob_one, full_one]; rotate_left; (focus (rename_i auxH6 auxH5 _ _ auxH2 _ _; exact dom_one F)); with_reducible rfl))

theorem cut_mul_of [F.StrictMul] [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  (focus (rewrite [← F.split_cut d e, split_id, ← F.ob_mul, map_id, inf_eq_left.mpr]; rotate_left; (focus (rename_i auxH7 auxH6 auxH5 _ auxH3 auxH2 _ _; exact cut_le_full F (dom_mul F d e) (Cut.mul_le_full u v))); exact d; exact e; exact d; exact e; exact u; exact v; with_reducible rfl))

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
  (focus (rewrite [← im_mul, cut_im, ← im_comp, ← split_nat, Epi.im_comp, im_mul, cut_im, cut_im]; rotate_left; exact k; exact v; exact d; exact e; (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact Iso.epi (iso_split F d k))); (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact Eq.trans (tgt_split F (src f) (src g)) (Eq.symm (Eq.trans (src_mul (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => x * src (arr F g)) (src_arr F f)) (congrArg (fun x => ob F (src f) * x) (src_arr F g))))))); exact d; exact e; exact k; exact v; (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_mul f g)) (dom_mul F d k))); (focus (rename_i auxH5 auxH4 _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_mul f g)) (dom_mul F e v))); with_reducible rfl))

instance (priority := 100) [C.Reg] [F.ClosedSub] : F.Rect where
  split_cut X Y _ _ U V u v := by
    rw [← im_incl u, ← im_incl v]
    simpa only [tgt_incl] using F.split_cut_im (f := X.incl U) (g := Y.incl V)
      (by (focus (rename_i auxH3 auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F auxH1 U)))) (by (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) auxH1))) (by (focus (rename_i auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl Y V)) (dom_sub F auxH0 V)))) (by (focus (rename_i auxH3 _ _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl Y V)) auxH0)))

instance [E.Rectangle] (G : D.Map E) [G.Sym] [G.PP] [F.Rect] [G.Rect] :
    (G.comp F).Rect where
  split_cut X Y d e U V u v := by
    have k : G.Dom (F.ob (X * Y)) := ((G.comp F).dom_mul d e).2
    have t : F.cut (U * V) ≤ (F.split X Y).src.full := by rw [src_split]; (focus (rename_i auxH15 auxH14 _ _ _ auxH10 _ auxH8 auxH7 _ _ _ _ _ _ _; exact cut_le_full F (dom_mul F (And.left (Iff.mp (comp_dom G F X) d)) (And.left (Iff.mp (comp_dom G F Y) e))) (Cut.mul_le_full u v)))
    (focus (rewrite [comp_split, map_comp, comp_cut, ← G.cut_map, F.split_cut, G.split_cut, comp_cut,
      comp_cut]; rotate_left; exact And.right (Iff.mp (comp_dom G F X) d); exact And.right (Iff.mp (comp_dom G F Y) e); (focus (rename_i auxH7 _ _ _ _ _ _ _; exact cut_le_full F (And.left (Iff.mp (comp_dom G F X) d)) u)); (focus (rename_i auxH7 _ _ _ _ _ _ _; exact cut_le_full F (And.left (Iff.mp (comp_dom G F Y) e)) v)); exact And.left (Iff.mp (comp_dom G F X) d); exact And.left (Iff.mp (comp_dom G F Y) e); exact u; exact v; (focus (rename_i auxH15 auxH14 _ _ _ _ _ auxH8 _ _ _ _ _ _ _ _; exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F X Y)) k)); (focus (rename_i auxH15 auxH14 auxH13 _ _ _ _ auxH8 _ _ _ _ auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F X Y)) (dom_mul G (And.right (Iff.mp (comp_dom G F X) d)) (And.right (Iff.mp (comp_dom G F Y) e))))); exact t; with_reducible rfl))

end Map

end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Maps.TotalTensor
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y Z W : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem iso_plus_linkT (X : C.Ob) (Y : C.Ob) : ((HasPlus.plus (F.link X)  (F.link Y))).iso = F.addator X Y :=
  F.iso_plus_link (F.dom_all _) (F.dom_all _)

theorem link_plusT (X : C.Ob) (Y : C.Ob) [F.StrictAdd] : F.link ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (F.link X)  (F.link Y)) :=
  F.link_plus (F.dom_all _) (F.dom_all _)

theorem addator_pairT (h : f.src = g.src) :
    (Arr.comp (F.addator f.tgt g.tgt)  (F.arr (f.pair g))) = (F.arr f).pair (F.arr g) :=
  F.addator_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem copair_addatorT (h : f.tgt = g.tgt) :
    (Arr.comp ((F.arr f).copair (F.arr g))  (F.addator f.src g.src)) = F.arr (f.copair g) :=
  F.copair_addator h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem addator_plusT (f : C.Arr) (g : C.Arr) :
    (Arr.comp (F.addator f.tgt g.tgt)  (F.arr ((HasPlus.plus (f)  (g))))) = (Arr.comp (((HasPlus.plus (F.arr f)  (F.arr g))))  (F.addator f.src g.src)) :=
  F.addator_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

section
variable [F.StrictAdd]

theorem arr_pairT (h : f.src = g.src) : F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.arr_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_copairT (h : f.tgt = g.tgt) : F.arr (f.copair g) = (F.arr f).copair (F.arr g) :=
  F.arr_copair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_plusT (f : C.Arr) (g : C.Arr) : F.arr ((HasPlus.plus (f)  (g))) = (HasPlus.plus (F.arr f)  (F.arr g)) :=
  F.arr_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

end

variable [C.Tensor] [D.Tensor]

section
variable [F.Sym]

theorem iso_splitT (X : C.Ob) (Y : C.Ob) : (F.split X Y).Iso :=
  F.iso_split (F.dom_all _) (F.dom_all _)

theorem split_one_mulT (X : C.Ob) : (Arr.comp (F.unit * (F.ob X).id)  (F.split 1 X)) = (F.ob X).id :=
  F.split_one_mul (F.dom_all _)

theorem split_mul_oneT (X : C.Ob) : (Arr.comp ((F.ob X).id * F.unit)  (F.split X 1)) = (F.ob X).id :=
  F.split_mul_one (F.dom_all _)

theorem split_assocT (X : C.Ob) (Y : C.Ob) (Z : C.Ob) :
    (Arr.comp (F.split X Y * (F.ob Z).id)  (F.split (X * Y) Z)) = (Arr.comp ((F.ob X).id * F.split Y Z)  (F.split X (Y * Z))) :=
  F.split_assoc (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_natT (f : C.Arr) (g : C.Arr) :
    (Arr.comp (F.arr f * F.arr g)  (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt)  (F.arr (f * g))) :=
  F.split_nat (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_onT (hf : (Arr.On (f)  (X)  (Y))) (hg : (Arr.On (g)  (Z)  (W))) :
    (Arr.comp (F.arr f * F.arr g)  (F.split X Z)) = (Arr.comp (F.split Y W)  (F.arr (f * g))) :=
  F.split_nat_on hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_srcT (hf : f.src = X) (hg : g.src = Y) :
    (Arr.comp (F.arr f * F.arr g)  (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt)  (F.arr (f * g))) :=
  F.split_nat_src hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_tgtT (hf : f.tgt = X) (hg : g.tgt = Y) :
    (Arr.comp (F.arr f * F.arr g)  (F.split f.src g.src)) = (Arr.comp (F.split X Y)  (F.arr (f * g))) :=
  F.split_nat_tgt hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_swapT (X : C.Ob) (Y : C.Ob) :
    (Arr.comp ((F.ob X).swap (F.ob Y))  (F.split X Y)) = (Arr.comp (F.split Y X)  (F.arr (X.swap Y))) :=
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
end
-- Cat.Length.Biexact
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C : Sheet} [C.Length] [C.Ranked]

theorem Exact.of_rk {f g : C.Arr} (mid : f.tgt = g.src)
    (h : (Arr.comp (g)  (f)) = f.src.zero g.tgt) (hl : f.tgt.rk ≤ len f + len g) : Exact f g := by
  refine ⟨mid, eq_of_len ((comp_eq_zero_iff mid).mp h) ?_⟩
  rw [mid, add_comm, ← g.len_add_ker] at hl
  exact le_of_add_le_add_left hl

theorem Ob.flat_of_len [C.Tensor] (X : C.Ob) (c : ℝ)
    (h : ∀ f : C.Arr, len (f * X.id) = len f * c) : X.Flat := by
  intro f g p
  apply Exact.of_rk (by simp [p.mid])
  · rw [← comp_mul_id p.mid, p.comp]
    simp
  · rw [tgt_mul, tgt_id, ← len_id, id_mul, h, h, h, ← add_mul,
      len_id, p.rk_eq]

theorem biexact_of_len_mul [C.Tensor]
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.Biexact :=
  ⟨fun X => X.flat_of_len _ (h · _)⟩

end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Length.Product
section
namespace Conjectures.Bsd.SeedC03.Sheet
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
-- Cat.Structural.Defs
section
namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet}

def plusSwap (X Y : C.Ob) : C.Arr :=
  (X.snd Y).pair (X.fst Y)

def plusAssoc (X Y Z : C.Ob) : C.Arr :=
  ((Arr.comp (X.fst Y)  (((HasPlus.plus (X)  (Y))).fst Z))).pair
    (((Arr.comp (X.snd Y)  (((HasPlus.plus (X)  (Y))).fst Z))).pair (((HasPlus.plus (X)  (Y))).snd Z))

variable [C.Tensor]

def plusMul (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

def mulPlus (X Y Z : C.Ob) : C.Arr :=
  (X.id * Y.fst Z).pair (X.id * Y.snd Z)

end Conjectures.Bsd.SeedC03.Sheet.Ob
end
