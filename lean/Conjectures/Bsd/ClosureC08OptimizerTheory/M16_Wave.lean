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
import Conjectures.Bsd.ClosureC08OptimizerTheory.M12_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M13_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M14_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M15_Wave

/-!
Auto-ported bundle `M16_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
def Ob.codim [C.Length] (X : C.Ob) (U : C.Cut) : ℝ := X.rk - Conjectures.Bsd.SeedC03.HeckeWeil.AR.len U
def Charge.codim (q : C.Charge) (X : C.Ob) (U : C.Cut) : ℝ := q.obj X - q U
def Ob.qprod [C.Tensor] [C.Rectangle] (X : C.Ob) (U : C.Cut) (Y : C.Ob) (V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Coh.Place
def panel {W : Coh} (v : W.Place) (l u : ℝ) (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob :=
  v.latticeOf l u A (v.winSpec l u A X)
end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Lattice --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place) {A B C D : W.C.Ob}
  {l u l' u' : ℝ}

theorem bound_shift (a : W.Bundle A) (t) :
    v.Bound t t A (v.shift t A) :=
  ⟨le_rfl, a, (a.shift v t).below, (a.shift v t).below⟩

theorem bound_refl (a : W.Bundle A) : v.Bound 0 0 A A := by
  simpa only [shift_zero] using v.bound_shift a 0

namespace Bound

variable {v} (b : v.Bound l u A B)
include b

theorem left : W.Bundle A := b.bundle

theorem right : W.Bundle B := b.hi.left

theorem eta : W.η.ob B = W.η.ob A := by
  rw [b.hi.eta, eta_shift]

theorem r : W.r B = W.r A :=
  congrArg Ob.rk b.eta

theorem lat : v.Lat A B := ⟨l, u, b⟩

theorem widen (p : l' ≤ l) (q : u ≤ u') : v.Bound l' u' A B :=
  ⟨p.trans (b.le.trans q), b.bundle, (v.shift_mono p b.bundle).trans b.lo,
    b.hi.trans (v.shift_mono q b.bundle)⟩

theorem symm : v.Bound (-u) (-l) B A where
  le := neg_le_neg b.le
  bundle := b.right
  lo := by simpa using b.hi.shift v (-u)
  hi := by simpa using b.lo.shift v (-l)

theorem trans (d : v.Bound l' u' B C) :
    v.Bound (l+l') (u+u') A C where
  le := add_le_add b.le d.le
  bundle := b.bundle
  lo := by rw [add_comm, shift_add]; exact (b.lo.shift v l').trans d.lo
  hi := by rw [add_comm, shift_add]; exact d.hi.trans (b.hi.shift v u')

theorem shift_right (t) :
    v.Bound (l+t) (u+t) A (v.shift t B) :=
  b.trans (v.bound_shift b.right t)

theorem shift (w : W.Place) (t) :
    v.Bound l u (w.shift t A) (w.shift t B) where
  le := b.le
  bundle := b.bundle.shift w t
  lo := by rw [shift_comm]; exact b.lo.shift w t
  hi := by rw [shift_comm]; exact b.hi.shift w t

theorem mul (d : v.Bound l' u' C D) :
    v.Bound (l+l') (u+u') (A * C) (B * D) where
  le := add_le_add b.le d.le
  bundle := b.bundle.mul d.bundle
  lo := by rw [← shift_mul_shift]; exact b.lo.mul d.lo
  hi := by rw [← shift_mul_shift]; exact b.hi.mul d.hi

theorem plus (d : v.Bound l u C D) :
    v.Bound l u ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) where
  le := b.le
  bundle := b.bundle.plus d.bundle
  lo := by rw [shift_plus]; exact b.lo.plus d.lo
  hi := by rw [shift_plus]; exact b.hi.plus d.hi

theorem tag (r) : v.Bound l u (A.tag r) (B.tag r) where
  le := b.le
  bundle := b.bundle.tag _
  lo := by rw [shift_tag]; exact b.lo.tag _
  hi := by rw [shift_tag]; exact b.hi.tag _

end Bound

theorem lat_refl (a : W.Bundle A) : v.Lat A A := (v.bound_refl a).lat

theorem lat_shift (a : W.Bundle A) (t) : v.Lat A (v.shift t A) :=
  (v.bound_shift a t).lat

namespace Lat

variable {v} (b : v.Lat A B)
include b

theorem bound : ∃ l u, v.Bound l u A B := b

theorem left : W.Bundle A := by obtain ⟨_,_,h⟩ := b; exact h.left
theorem right : W.Bundle B := by obtain ⟨_,_,h⟩ := b; exact h.right

theorem eta : W.η.ob B = W.η.ob A := by obtain ⟨_,_,h⟩ := b; exact h.eta

theorem r : W.r B = W.r A := congrArg Ob.rk b.eta

theorem symm : v.Lat B A := by
  obtain ⟨_,_,h⟩ := b
  exact h.symm.lat

theorem trans (c : v.Lat B C) : v.Lat A C := by
  obtain ⟨_,_,h⟩ := b
  obtain ⟨_,_,k⟩ := c
  exact (h.trans k).lat

theorem shift_right (t) : v.Lat A (v.shift t B) :=
  b.trans (v.lat_shift b.right t)

theorem shift (w : W.Place) (t) : v.Lat (w.shift t A) (w.shift t B) := by
  obtain ⟨_,_,h⟩ := b
  exact (h.shift w t).lat

theorem common (d : v.Lat C D) :
    ∃ l u, v.Bound l u A B ∧ v.Bound l u C D := by
  obtain ⟨l,u,h⟩ := b
  obtain ⟨l',u',k⟩ := d
  exact ⟨min l l', max u u', h.widen (min_le_left ..) (le_max_left ..),
    k.widen (min_le_right ..) (le_max_right ..)⟩

theorem mul (d : v.Lat C D) : v.Lat (A * C) (B * D) := by
  obtain ⟨_,_,h,k⟩ := b.common d
  exact (h.mul k).lat

theorem plus (d : v.Lat C D) : v.Lat ((HasPlus.plus (A) (C))) ((HasPlus.plus (B) (D))) := by
  obtain ⟨_,_,h,k⟩ := b.common d
  exact (h.plus k).lat

theorem tag (r) : v.Lat (A.tag r) (B.tag r) := by
  obtain ⟨_,_,h⟩ := b
  exact (h.tag r).lat

 
theorem between (d : v.Lat A D) (lo : W.Below B C) (hi : W.Below C D) :
    v.Lat A C := by
  obtain ⟨l,u,h,k⟩ := b.common d
  exact ⟨l,u,h.le,h.bundle,h.lo.trans lo,hi.trans k.hi⟩

end Lat

 

variable {h : ℝ} {U V : W.C.Cut}

theorem modifCut_le (h A B) : v.modifCut h A B ≤ (v.red h A).full := by
  unfold modifCut; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem modifCut_mono (h) (b : W.Below B C) (c : W.Below C A) :
    v.modifCut h A B ≤ v.modifCut h A C :=
  map_mono _ (b.im_mono c)

theorem modifCut_mul (h) (b : W.Below B A) (d : W.Below D C) :
    v.modifCut h (A * C) (B * D) = v.modifCut h A B * v.modifCut h C D := by
  unfold modifCut
  focus (rewrite [b.incl_mul d, im_mul, ← reduce_mul_reduce, map_mul_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modif_shift (h) (w : W.Place) (t) (A U) :
    v.modif h (w.shift t A) (w.shiftCut t U) = w.shift t (v.modif h A U) := by
  unfold modif
  focus (rewrite [reduce_shift, shift_sub, shiftCut_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modifCut_shift (h) (w : W.Place) (t) (A B) :
    v.modifCut h (w.shift t A) (w.shift t B) = w.shiftCut t (v.modifCut h A B) := by
  unfold modifCut
  rw [reduce_shift, incl_shift, shiftCut_map, shiftCut_im]

section
variable (p : 0 ≤ h) (a : W.Bundle A)
include p a

theorem modif_eq_bandForm (U) :
    v.modif h A U = W.bandForm (v.shift (-h) A) A U := by
  rw [modif, v.reduce_eq_bandProj p a, bandForm]

theorem modifCut_eq_bandCut (B) :
    v.modifCut h A B = W.bandCut (v.shift (-h) A) A B := by
  rw [modifCut, v.reduce_eq_bandProj p a, bandCut]

theorem fullCut_modif (U) :
    W.FullCut A ((v.reduce h A).comap U) := by
  rw [v.reduce_eq_bandProj p a]
  exact (v.below_incoming p a).fullCut_band _

theorem im_modif (U) :
    (W.incl (v.modif h A U) A).im = (v.reduce h A).comap U :=
  (v.fullCut_modif p a U).im_incl

theorem modif_below (U) :
    W.Below (v.modif h A U) A :=
  (v.fullCut_modif p a U).below

theorem below_modif (U) :
    W.Below (v.shift (-h) A) (v.modif h A U) := by
  rw [v.modif_eq_bandForm p a]
  exact (v.below_incoming p a).bandForm_left _

theorem bound_modif (U) :
    v.Bound (-h) 0 A (v.modif h A U) :=
  ⟨neg_nonpos.mpr p, a, v.below_modif p a U, by
    rw [shift_zero]; exact v.modif_below p a U⟩

theorem bundle_modif (U) : W.Bundle (v.modif h A U) :=
  (v.modif_below p a U).left

theorem modifCut_modif (u : U ≤ (v.red h A).full) :
    v.modifCut h A (v.modif h A U) = U := by
  focus (rewrite [modifCut, v.im_modif p a, (v.epi_reduce h A).map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modif_mono (le : U ≤ V) :
    W.Below (v.modif h A U) (v.modif h A V) :=
  ((v.fullCut_modif p a U).below_iff (v.fullCut_modif p a V)).mpr (comap_mono _ le)

theorem d_modif (u : U ≤ (v.red h A).full) :
    W.d (v.modif h A U) = W.d (v.shift (-h) A) + W.charge U := by
  rw [v.modif_eq_bandForm p a]
  rw [v.red_eq_band p a] at u
  exact (v.below_incoming p a).d_bandForm u

theorem modif_bot :
    v.modif h A ⊥ = v.shift (-h) A := by
  rw [v.modif_eq_bandForm p a]
  exact (v.below_incoming p a).bandForm_bot

theorem modif_full :
    v.modif h A (v.red h A).full = A := by
  rw [v.modif_eq_bandForm p a, v.red_eq_band p a]
  exact (v.below_incoming p a).bandForm_full

end

theorem below_modif_iff (p : 0 ≤ h) (b : W.Below B A) (U) :
    W.Below B (v.modif h A U) ↔ v.modifCut h A B ≤ U := by
  focus (rewrite [b.below_iff (v.modif_below p b.right U), v.im_modif p b.right, modifCut,
    map_le_iff_le_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modif_le_modif (p : 0 ≤ h) (a : W.Bundle A)
    (u : U ≤ (v.red h A).full) (V) :
    W.Below (v.modif h A U) (v.modif h A V) ↔ U ≤ V := by
  rw [v.below_modif_iff p (v.modif_below p a _), v.modifCut_modif p a u]

theorem modif_modifCut (p : 0 ≤ h)
    (lo : W.Below (v.shift (-h) A) B) (hi : W.Below B A) :
    v.modif h A (v.modifCut h A B) = B := by
  rw [v.modif_eq_bandForm p hi.right, v.modifCut_eq_bandCut p hi.right]
  exact lo.bandForm_bandCut hi

theorem charge_modifCut (p : 0 ≤ h)
    (lo : W.Below (v.shift (-h) A) B) (hi : W.Below B A) :
    W.charge (v.modifCut h A B) = W.d B - W.d (v.shift (-h) A) := by
  rw [v.modifCut_eq_bandCut p hi.right]
  exact lo.charge_bandCut hi

 

theorem integral_into_modif {g} (p : 0 ≤ h) (i : W.Integral A B g) (V) :
    W.Integral A (v.modif h B V) g ↔
      (v.redArr h (W.lift A B g)).im ≤ V := by
  focus (rewrite [(v.modif_below p i.right V).integral_iff i,
    v.im_modif p i.right, ← map_le_iff_le_comap,
    v.im_redArr h (W.tgt_lift ..)]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem integral_modif_iff {g} (p : 0 ≤ h) (i : W.Integral A B g)
    (u : U ≤ (v.red h A).full) (V) :
    W.Integral (v.modif h A U) (v.modif h B V) g ↔
      (v.redArr h (W.lift A B g)).map U ≤ V := by
  unfold modif
  focus (rewrite [(v.fullCut_modif p i.left U).integral_iff (v.fullCut_modif p i.right V) i,
    ← map_le_iff_le_comap, ← v.map_redArr_reduce h (W.lift_on ..),
    (v.epi_reduce h A).map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modif_mul_le (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) (w : V ≤ (v.red h B).full) :
    W.Below (v.modif h A U * v.modif h B V) (v.modif h (A * B) (U * V)) := by
  have i := v.modif_below p a U
  have j := v.modif_below p b V
  rw [v.below_modif_iff p (i.mul j), v.modifCut_mul h i j,
      v.modifCut_modif p a u, v.modifCut_modif p b w]

theorem modifCut_mul_full (h) (c : W.Below C A) (b : W.Bundle B) :
    v.modifCut h (A * B) (C * B) = v.modifCut h A C * B.full := by
  unfold modifCut
  focus (rewrite [c.incl_mul b.below, W.incl_self b, im_mul, im_id, reduce_mul, map_mul_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modifCut_full_mul (h) (a : W.Bundle A) (d : W.Below D B) :
    v.modifCut h (A * B) (A * D) = A.full * v.modifCut h B D := by
  unfold modifCut
  focus (rewrite [a.below.incl_mul d, W.incl_self a, im_mul, im_id, mul_reduce, map_id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modif_mul_full (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) :
    v.modif h (A * B) (U * B.full) = v.modif h A U * B := by
  have lo : W.Below (v.shift (-h) (A * B)) (v.modif h A U * B) := by
    rw [shift_mul]
    exact (v.below_modif p a U).mul b.below
  have i := v.modif_below p a U
  have eq := v.modif_modifCut p lo (i.mul b.below)
  rwa [v.modifCut_mul_full h i b, v.modifCut_modif p a u] at eq

theorem modif_full_mul (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.modif h (A * B) (A.full * U) = A * v.modif h B U := by
  have lo : W.Below (v.shift (-h) (A * B)) (A * v.modif h B U) := by
    rw [mul_shift]
    exact a.below.mul (v.below_modif p b U)
  have i := v.modif_below p b U
  have eq := v.modif_modifCut p lo (a.below.mul i)
  rwa [v.modifCut_full_mul h a i, v.modifCut_modif p b u] at eq

theorem modifCut_plus (h) (c : W.Below C A) (d : W.Below D B) :
    v.modifCut h ((HasPlus.plus (A) (B))) ((HasPlus.plus (C) (D))) =
      (v.red h A).box (v.red h B) (v.modifCut h A C) (v.modifCut h B D) := by
  unfold modifCut
  focus (rewrite [c.incl_plus d, hp_arr_eq, im_plus, v.reduce_plus h (c.right.live v) (d.right.live v), hp_arr_eq, map_plus_box, tgt_reduce, tgt_reduce]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modif_box (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ (v.red h A).full) (w : V ≤ (v.red h B).full) :
    v.modif h ((HasPlus.plus (A) (B))) ((v.red h A).box (v.red h B) U V) =
      (HasPlus.plus (v.modif h A U) (v.modif h B V)) := by
  have lo : W.Below (v.shift (-h) ((HasPlus.plus (A) (B)))) ((HasPlus.plus (v.modif h A U) (v.modif h B V))) := by
    rw [shift_plus]
    exact (v.below_modif p a U).plus (v.below_modif p b V)
  have i := v.modif_below p a U
  have j := v.modif_below p b V
  have eq := v.modif_modifCut p lo (i.plus j)
  rwa [v.modifCut_plus h i j, v.modifCut_modif p a u, v.modifCut_modif p b w] at eq

theorem modif_down {k} (p : 0 ≤ h) (le : h ≤ k) (A U) :
    v.modif k A ((v.down k h A).comap U) = v.modif h A U := by
  unfold modif
  focus (rewrite [← comap_comp, v.down_reduce p le]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem down_modifCut {k} (p : 0 ≤ h) (le : h ≤ k) (A B) :
    (v.down k h A).map (v.modifCut k A B) = v.modifCut h A B := by
  unfold modifCut
  focus (rewrite [← map_comp, v.down_reduce p le]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 

section
variable (l u)

theorem latticeCut_le (A B) :
    v.latticeCut l u A B ≤ (v.win l u A).full := by unfold latticeCut; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem _s_latticeCut_le (A B) :
    v.latticeCut l u A B ≤ (v.win l u A).full := v.latticeCut_le l u A B

theorem latticeOf_eq_modif (A U) :
    v.latticeOf l u A U = v.modif (u-l) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_reduce, modif]

theorem latticeCut_eq_modifCut (A B) :
    v.latticeCut l u A B = v.modifCut (u-l) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_reduce, modifCut]

theorem latticeOf_shift (w : W.Place) (t) (A U) :
    v.latticeOf l u (w.shift t A) (w.shiftCut t U) = w.shift t (v.latticeOf l u A U) := by
  rw [latticeOf_eq_modif, shift_comm, modif_shift, latticeOf_eq_modif]

theorem shift_latticeOf (t) (A U) :
    v.shift t (v.latticeOf l u A U) = v.latticeOf (l+t) (u+t) A (v.shiftCut t U) := by
  rw [latticeOf_eq_modif, ← modif_shift, latticeOf_eq_modif,
      ← shift_add, add_comm t u, add_sub_add_right_eq_sub]

theorem latticeCut_shift (w : W.Place) (t) (A B) :
    v.latticeCut l u (w.shift t A) (w.shift t B) = w.shiftCut t (v.latticeCut l u A B) := by
  rw [latticeCut_eq_modifCut, shift_comm, modifCut_shift, latticeCut_eq_modifCut]

theorem shiftCut_latticeCut (t) (A B) :
    v.shiftCut t (v.latticeCut l u A B) = v.latticeCut (l+t) (u+t) A (v.shift t B) := by
  rw [latticeCut_eq_modifCut, ← modifCut_shift, latticeCut_eq_modifCut,
      ← shift_add, add_comm t u, add_sub_add_right_eq_sub]

end

theorem latticeOf_neg_zero (h A U) : v.latticeOf (-h) 0 A U = v.modif h A U := by
  simp [latticeOf_eq_modif]

theorem latticeCut_neg_zero (h A B) : v.latticeCut (-h) 0 A B = v.modifCut h A B := by
  simp [latticeCut_eq_modifCut]

section
variable (p : l ≤ u) (a : W.Bundle A)
include p a

theorem latticeOf_eq_bandForm (U) :
    v.latticeOf l u A U = W.bandForm (v.shift l A) (v.shift u A) U := by
  rw [latticeOf, winProj_eq_bandProj v p a, bandForm]

theorem latticeCut_eq_bandCut (B) :
    v.latticeCut l u A B = W.bandCut (v.shift l A) (v.shift u A) B := by
  rw [latticeCut, winProj_eq_bandProj v p a, bandCut]

theorem bound_latticeOf (U) :
    v.Bound l u A (v.latticeOf l u A U) := by
  have b := v.shift_mono p a
  rw [v.latticeOf_eq_bandForm p a]
  exact ⟨p,a,b.bandForm_left _, b.bandForm_right _⟩

theorem bundle_latticeOf (U) : W.Bundle (v.latticeOf l u A U) :=
  (v.bound_latticeOf p a U).right

theorem latticeCut_latticeOf (s : U ≤ (v.win l u A).full) :
    v.latticeCut l u A (v.latticeOf l u A U) = U := by
  rw [latticeCut_eq_modifCut, latticeOf_eq_modif]
  rw [win_eq_red] at s
  exact v.modifCut_modif (sub_nonneg.mpr p) (a.shift v _) s

theorem im_latticeOf (U) :
    (W.incl (v.latticeOf l u A U) (v.shift u A)).im = (v.winProj l u A).comap U := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).im_bandForm, v.winProj_eq_bandProj p a]

theorem d_latticeOf (s : U ≤ (v.win l u A).full) :
    W.d (v.latticeOf l u A U) = W.d (v.shift l A) + W.charge U := by
  rw [v.latticeOf_eq_bandForm p a]
  rw [v.win_eq_band p a] at s
  exact (v.shift_mono p a).d_bandForm s

theorem latticeOf_mono (d : U ≤ V) :
    W.Below (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  rw [v.latticeOf_eq_bandForm p a, v.latticeOf_eq_bandForm p a]
  exact (v.shift_mono p a).bandForm_mono d

theorem latticeOf_bot : v.latticeOf l u A ⊥ = v.shift l A := by
  rw [v.latticeOf_eq_bandForm p a, (v.shift_mono p a).bandForm_bot]

theorem latticeOf_full : v.latticeOf l u A (v.win l u A).full = v.shift u A := by
  rw [v.latticeOf_eq_bandForm p a, v.win_eq_band p a, (v.shift_mono p a).bandForm_full]

end

namespace Bound

variable {v} (b : v.Bound l u A B)
include b

theorem latticeOf_latticeCut : v.latticeOf l u A (v.latticeCut l u A B) = B := by
  rw [v.latticeOf_eq_bandForm b.le b.bundle, v.latticeCut_eq_bandCut b.le b.bundle]
  exact b.lo.bandForm_bandCut b.hi

theorem comap_latticeCut :
    (v.winProj l u A).comap (v.latticeCut l u A B) = (W.incl B (v.shift u A)).im := by
  rw [← v.im_latticeOf b.le b.bundle, b.latticeOf_latticeCut]

theorem charge_latticeCut :
    W.charge (v.latticeCut l u A B) = W.d B - W.d (v.shift l A) := by
  rw [v.latticeCut_eq_bandCut b.le b.bundle, b.lo.charge_bandCut b.hi]

theorem latticeCut_le_latticeCut (c : v.Bound l u A C) :
    v.latticeCut l u A B ≤ v.latticeCut l u A C ↔ W.Below B C := by
  rw [v.latticeCut_eq_bandCut b.le b.bundle, v.latticeCut_eq_bandCut b.le b.bundle]
  exact b.hi.bandCut_le_bandCut c.lo c.hi

theorem latticeCut_inj (c : v.Bound l u A C) :
    v.latticeCut l u A B = v.latticeCut l u A C ↔ B = C :=
  ⟨fun e => by rw [← b.latticeOf_latticeCut, e, c.latticeOf_latticeCut], congrArg _⟩

end Bound

theorem below_latticeOf_iff (p : l ≤ u) (b : W.Below B (v.shift u A)) (U) :
    W.Below B (v.latticeOf l u A U) ↔ v.latticeCut l u A B ≤ U := by
  rw [latticeOf_eq_modif, latticeCut_eq_modifCut, v.below_modif_iff (sub_nonneg.mpr p) b]

theorem integral_latticeOf_iff {g} (p : l ≤ u) (i : W.Integral A B g)
    (s : U ≤ (v.win l u A).full) (V) :
    W.Integral (v.latticeOf l u A U) (v.latticeOf l u B V) g ↔
      (v.winArr l u (W.lift A B g)).map U ≤ V := by
  rw [win_eq_red] at s
  rw [latticeOf_eq_modif, latticeOf_eq_modif,
      v.integral_modif_iff (sub_nonneg.mpr p) (i.shift v u) s,
      lift_shift, winArr_eq_redArr]

theorem latticeOf_winDown {m} (p : l ≤ m) (q : m ≤ u) (A U) :
    v.latticeOf l u A ((v.winDown l m u A).comap U) = v.latticeOf m u A U := by
  rw [latticeOf_eq_modif, winDown_eq_down, latticeOf_eq_modif]
  exact v.modif_down (sub_nonneg.mpr q) (sub_le_sub_left p u) _ _

theorem winDown_latticeCut {m} (p : l ≤ m) (q : m ≤ u) (A B) :
    (v.winDown l m u A).map (v.latticeCut l u A B) = v.latticeCut m u A B := by
  rw [winDown_eq_down, latticeCut_eq_modifCut, latticeCut_eq_modifCut]
  exact v.down_modifCut (sub_nonneg.mpr q) (sub_le_sub_left p u) _ _

theorem winUp_latticeCut {m} (q : m ≤ u) (b : W.Below B (v.shift m A)) (l) :
    (v.winUp l m u A).map (v.latticeCut l m A B) = v.latticeCut l u A B := by
  have a := (v.bundle_shift m).mp b.right
  focus (rewrite [latticeCut, ← map_comp, winUp_winProj, v.step_eq_incl q a,
       map_comp, b.im_trans (v.shift_mono q a), latticeCut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem latticeOf_winUp {m} (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
    (s : U ≤ (v.win l m A).full) :
    v.latticeOf l u A ((v.winUp l m u A).map U) = v.latticeOf l m A U := by
  have b := v.bound_latticeOf p a U
  have t := v.winUp_latticeCut q b.hi l
  rw [v.latticeCut_latticeOf p a s] at t
  rw [t, (b.widen le_rfl q).latticeOf_latticeCut]

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U : W.C.Cut} {X : W.G.Cut} {g : W.G.Arr}

theorem Host.shift (h : W.Host A X) :
    W.Host (v.shift t A) X :=
  (v.isLine t).host_mul.mpr h

theorem Place.host_shift :
    W.Host (v.shift t A) X ↔ W.Host A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Reg.shift (h : W.Reg A X) :
    W.Reg (v.shift t A) X :=
  (v.isLine t).reg h

theorem Place.reg_shift :
    W.Reg (v.shift t A) X ↔ W.Reg A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Visible.shift (h : W.Visible A X) :
    W.Visible (v.shift t A) X :=
  (v.isLine t).visible h

theorem Place.visible_shift :
    W.Visible (v.shift t A) X ↔ W.Visible A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Rational.shift (h : W.Rational A B g) :
    W.Rational (v.shift t A) (v.shift t B) g :=
  (v.isLine t).rational h

theorem Place.rational_shift :
    W.Rational (v.shift t A) (v.shift t B) g ↔ W.Rational A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Comm.shift (h : W.Comm A B) :
    W.Comm (v.shift t A) (v.shift t B) :=
  (v.isLine t).comm h

theorem Place.comm_shift :
    W.Comm (v.shift t A) (v.shift t B) ↔ W.Comm A B :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Saturated.shift (h : W.Saturated A U) :
    W.Saturated (v.shift t A) (v.shiftCut t U) where
  le := v.shiftCut_le_full t h.le
  bundle := by rw [← v.shift_quot t h.le, v.bundle_shift]; exact h.bundle

namespace Place

theorem saturated_shift :
    W.Saturated (v.shift t A) (v.shiftCut t U) ↔ W.Saturated A U :=
  ⟨fun h => by simpa using h.shift v (-t), fun h => h.shift v t⟩

theorem sat_shift (x : W.Reg A X) :
    W.sat (v.shift t A) X = v.shiftCut t (W.sat A X) :=
  (v.isLine t).sat_mul x

theorem pre_shift (x : W.Reg A X) :
    W.pre (v.shift t A) X = v.shift t (W.pre A X) :=
  (v.isLine t).pre_mul x

theorem post_shift (x : W.Reg A X) :
    W.post (v.shift t A) X = v.shift t (W.post A X) :=
  (v.isLine t).post_mul x

theorem inc_shift (x : W.Reg A X) :
    W.inc (v.shift t A) X = v.shiftArr t (W.inc A X) :=
  (v.isLine t).inc_mul x

theorem proj_shift (x : W.Reg A X) :
    W.proj (v.shift t A) X = v.shiftArr t (W.proj A X) :=
  (v.isLine t).proj_mul x

theorem deg_shift (x : W.Reg A X) :
    W.deg (v.shift t A) X = W.deg A X + v.weight * t * len X := by
  rw [shift, (v.isLine t).deg_mul x, v.d_line]

theorem pole_shift (h : W.Rational A B g) :
    W.pole (v.shift t A) (v.shift t B) g = W.pole A B g :=
  (v.isLine t).pole_mul h

theorem domain_shift (h : W.Rational A B g) :
    W.domain (v.shift t A) (v.shift t B) g = v.shift t (W.domain A B g) :=
  (v.isLine t).domain_mul h

theorem formGap_shift (h : W.Comm A B) :
    W.formGap (v.shift t A) (v.shift t B) = W.formGap A B :=
  (v.isLine t).formGap_mul h

theorem band_shift (A B) :
    W.band (v.shift t A) (v.shift t B) = v.shift t (W.band A B) := by
  focus (rewrite [band, band, incl_shift, shift_quot, shiftCut_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem bandProj_shift (A B) :
    W.bandProj (v.shift t A) (v.shift t B) = v.shiftArr t (W.bandProj A B) := by
  focus (rewrite [bandProj, bandProj, incl_shift, shiftArr_proj, shiftCut_im]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem bandCut_shift (A B C) :
    W.bandCut (v.shift t A) (v.shift t B) (v.shift t C) =
      v.shiftCut t (W.bandCut A B C) := by
  rw [bandCut, bandCut, bandProj_shift, incl_shift, shiftCut_map, shiftCut_im]

theorem bandForm_shift (A B U) :
    W.bandForm (v.shift t A) (v.shift t B) (v.shiftCut t U) =
      v.shift t (W.bandForm A B U) := by
  have : (W.bandProj A B).src = B := Ob.src_proj ..
  focus (rewrite [bandForm, bandForm, bandProj_shift, shift_sub, shiftCut_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.WinSpec --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Place.Dom

variable {W : Coh} [W.Strict] {v : W.Place}
  {A B : W.C.Ob} {X Y : W.G.Cut}

theorem up_spec {h k} (x : v.Dom A X) (p : 0 ≤ h) (s : h ≤ k) :
    (v.up h k A).comap (v.spec k A X) = v.shiftCut (h-k) (v.spec h A X) := by
  have q := p.trans s
  have p' := sub_nonneg.mpr s
  have le : v.shiftCut (h-k) (v.spec h A X) ≤ (v.up h k A).comap (v.spec k A X) := by
    have t := (x.shift v (-(k-h))).map_spec q x (v.incoming_on (k-h) A)
      (by rw [v.eta_incoming p', map_id]; exact inf_le_left)
    rw [redArr_incoming, x.spec_shift q, ← v.up_down p s, neg_sub,
      map_comp, ← shiftCut_map, x.down_spec p s] at t
    rw [map_le_iff_le_comap (by rw [src_up, ← shiftCut_full]; exact v.shiftCut_mono _ (x.spec_le p))] at t
    exact t
  symm
  by_contra ne
  have tor := v.tor_red p A
  have t := (tor.shift v (h-k)).strict.mono_lt (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (le.lt_of_ne ne)
  rw [tor.charge_shiftCut v _ (x.spec_le p), x.charge_spec p,
      W.charge.comap_mono_arr (v.mono_up p s x.bundle),
      (v.exact_up_down p s A).eq, inf_comm] at t
  have e := W.charge.map (v.down k (k-h) A) (U := v.spec k A X) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [x.down_spec p' (sub_le_self _ p), x.charge_spec p', x.charge_spec q] at e
  linarith only [t, e]

variable {l m u : ℝ} (x : v.Dom A X)
include x

theorem winSpec_eq_spec (p : l ≤ u) :
    v.winSpec l u A X = v.spec (u-l) (v.shift u A) X :=
  (x.spec_shift (sub_nonneg.mpr p) v u).symm

theorem winSpec_le (p : l ≤ u) :
    v.winSpec l u A X ≤ (v.win l u A).full :=
  v.shiftCut_le_full u (x.spec_le (sub_nonneg.mpr p))

theorem charge_winSpec (p : l ≤ u) :
    W.charge (v.winSpec l u A X) = v.weight * (u-l) * len X := by
  rw [x.winSpec_eq_spec p, (x.shift v u).charge_spec (sub_nonneg.mpr p)]

theorem winDown_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winDown l m u A).map (v.winSpec l u A X) = v.winSpec m u A X := by
  rw [winDown_eq_down, x.winSpec_eq_spec (p.trans q), x.winSpec_eq_spec q]
  exact (x.shift v u).down_spec (sub_nonneg.mpr q) (sub_le_sub_left p u)

theorem winUp_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winUp l m u A).comap (v.winSpec l u A X) = v.winSpec l m A X := by
  unfold winUp winSpec
  rw [← shiftCut_comap, x.up_spec (sub_nonneg.mpr p) (sub_le_sub_right q l),
      ← shiftCut_add, show u + (m - l - (u - l)) = m by ring]

theorem winSpec_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    v.winSpec l u A X ≤ v.winSpec l u A Y :=
  v.shiftCut_mono u (x.mono (sub_nonneg.mpr p) y le)

theorem map_winSpec (p : l ≤ u) (y : v.Dom B Y) {f : W.C.Arr}
    (hf : (Arr.On (f) (A) (B))) (le : (W.η.arr f).map X ≤ Y) :
    (v.winArr l u f).map (v.winSpec l u A X) ≤ v.winSpec l u B Y := by
  unfold winArr winSpec
  rw [← shiftCut_map]
  exact v.shiftCut_mono u (x.map_spec (sub_nonneg.mpr p) y hf le)

theorem winSpec_shift (p : l ≤ u) (w : W.Place) (t) :
    v.winSpec l u (w.shift t A) X = w.shiftCut t (v.winSpec l u A X) := by
  unfold winSpec
  rw [x.spec_shift (sub_nonneg.mpr p), shiftCut_comm]

theorem winSpec_mul_winSpec (p : l ≤ u) (y : v.Dom B Y)
    {l' u'} (e : u'-l' = u-l) :
    v.winSpec l u A X * v.winSpec l' u' B Y =
      v.winSpec (l+u') (u+u') (A * B) (X * Y) := by
  unfold winSpec
  rw [shiftCut_mul_shiftCut, e, add_sub_add_right_eq_sub, x.spec_mul (sub_nonneg.mpr p) y]

theorem winSpec_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (A * B) (X * (W.η.ob B).full) = v.winSpec l u A X * B.full := by
  unfold winSpec
  rw [x.spec_mul_full (sub_nonneg.mpr p) b, shiftCut_mul]

theorem winSpec_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (B * A) ((W.η.ob B).full * X) = B.full * v.winSpec l u A X := by
  unfold winSpec
  rw [x.spec_full_mul (sub_nonneg.mpr p) b, mul_shiftCut]

theorem gap_winSpec_le (p : l ≤ u) (y : v.Dom A Y) :
    W.charge.gap (v.winSpec l u A X) (v.winSpec l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [x.winSpec_eq_spec p, y.winSpec_eq_spec p]
  exact (x.shift v u).gap_spec_le (sub_nonneg.mpr p) (y.shift v u)

end Place.Dom

namespace Place

variable {W : Coh} (v : W.Place) {l u : ℝ}

theorem shiftCut_winSpec (l u t) (A X) :
    v.shiftCut t (v.winSpec l u A X) = v.winSpec (l+t) (u+t) A X := by
  unfold winSpec
  rw [← shiftCut_add, add_sub_add_right_eq_sub, add_comm t u]

theorem winSpec_neg_zero (h) (A X) :
    v.winSpec (-h) 0 A X = v.spec h A X := by
  simp [winSpec]

variable [W.Strict] {A : W.C.Ob}

theorem winSpec_bot (p : l ≤ u) (a : W.Bundle A) : v.winSpec l u A ⊥ = ⊥ := by
  rw [winSpec, spec_bot v (sub_nonneg.mpr p) a, shiftCut_bot]

theorem winSpec_full (p : l ≤ u) (a : W.Bundle A) :
    v.winSpec l u A (W.η.ob A).full = (v.win l u A).full := by
  rw [winSpec, spec_full v (sub_nonneg.mpr p) a, shiftCut_full, win]

end Place

namespace Reg

variable {W : Coh} [W.Strict] {A : W.C.Ob} {X : W.G.Cut}
variable (x : W.Reg A X) (v : W.Place) {l u : ℝ}
include x

theorem winSpec_eq_proj (p : l ≤ u) :
    v.winSpec l u A X = (v.winProj l u A).map (W.sat (v.shift u A) X) := by
  rw [(x.dom v).winSpec_eq_spec p, v.winProj_eq_reduce]
  exact (x.shift v u).spec_eq_reduce v (sub_nonneg.mpr p)

theorem shortExact_win (l u) :
    ShortExact (v.winArr l u (W.inc A X)) (v.winArr l u (W.proj A X)) :=
  (v.shortExact_shiftArr u).mpr (x.shortExact_red v _)

theorem mono_win_inc (l u) : (v.winArr l u (W.inc A X)).Mono :=
  (x.shortExact_win v l u).mono

theorem im_win_inc (p : l ≤ u) :
    (v.winArr l u (W.inc A X)).im = v.winSpec l u A X := by
  rw [Place.winArr, ← v.shiftCut_im, x.im_red_inc v (sub_nonneg.mpr p), Place.winSpec]

theorem ker_win_proj (p : l ≤ u) :
    (v.winArr l u (W.proj A X)).ker = v.winSpec l u A X :=
  (x.shortExact_win v l u).eq.symm.trans (x.im_win_inc v p)

end Reg
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Panel --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C : W.C.Ob} {X Y : W.G.Cut}

theorem Comm.dom_iff {v : W.Place} (h : W.Comm A B) : v.Dom A X ↔ v.Dom B X :=
  ⟨fun x => ⟨h.host_iff.mp x.toHost, (or_congr Iff.rfl h.reg_iff).mp x.ok⟩,
   fun x => ⟨h.host_iff.mpr x.toHost, (or_congr Iff.rfl h.reg_iff).mpr x.ok⟩⟩

namespace Place

variable (v : W.Place) {l m u : ℝ} {U V : W.C.Cut}

theorem comm_shift_right (a : W.Bundle A) (t) :
    W.Comm A (v.shift t A) := by
  rcases le_total t 0 with p | p
  · simpa using (v.shift_mono p a).comm.symm
  · exact (v.below_outgoing p a).comm

theorem meet_shift (t) (h : W.Comm A B) :
    W.meet (v.shift t A) (v.shift t B) = v.shift t (W.meet A B) :=
  h.mul_meet (v.bundle_line t)

theorem join_shift (t) (h : W.Comm A B) :
    W.join (v.shift t A) (v.shift t B) = v.shift t (W.join A B) :=
  h.mul_join (v.bundle_line t)

namespace Bound
variable {v} (b : v.Bound l u A B)
include b

theorem comm : W.Comm A B :=
  (v.comm_shift_right b.bundle _).trans b.lo.comm

variable (c : v.Bound l u A C)
include c

theorem meet : v.Bound l u A (W.meet B C) :=
  ⟨b.le, b.bundle, b.lo.meet c.lo, b.hi.meet_below c.hi⟩

theorem join : v.Bound l u A (W.join B C) :=
  ⟨b.le, b.bundle, b.lo.trans (b.hi.comm_left c.hi).join_left, b.hi.join c.hi⟩

theorem latticeCut_join :
    v.latticeCut l u A (W.join B C) = v.latticeCut l u A B ⊔ v.latticeCut l u A C := by
  unfold latticeCut
  focus (rewrite [b.hi.im_join c.hi, map_sup]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem latticeCut_meet :
    v.latticeCut l u A (W.meet B C) = v.latticeCut l u A B ⊓ v.latticeCut l u A C := by
  have e :
      (v.winProj l u A).comap (v.latticeCut l u A (W.meet B C)) =
      (v.winProj l u A).comap (v.latticeCut l u A B ⊓ v.latticeCut l u A C) := by
    focus (rewrite [comap_inf, (b.meet c).comap_latticeCut,
      b.comap_latticeCut, c.comap_latticeCut, b.hi.im_meet c.hi]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  focus (rewrite [← (v.epi_winProj l u A).map_comap (U := v.latticeCut l u A (W.meet B C)),
      e, (v.epi_winProj l u A).map_comap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem gap_latticeCut :
    W.charge.gap (v.latticeCut l u A B) (v.latticeCut l u A C) = W.formGap B C := by
  rw [Charge.gap, ← b.latticeCut_meet c,
    b.charge_latticeCut, (b.meet c).charge_latticeCut,
    (b.hi.comm_left c.hi).gap_meet]
  ring

end Bound

namespace Lat
variable {v}

theorem comm (b : v.Lat A B) : W.Comm A B := by
  obtain ⟨_,_,h⟩ := b
  exact h.comm

theorem meet (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.meet B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.meet k).lat

theorem join (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.join B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.join k).lat

end Lat

section
variable (p : l ≤ u) (a : W.Bundle A)
  (s : U ≤ (v.win l u A).full) (t : V ≤ (v.win l u A).full)
include p a s t

theorem latticeOf_inf :
    v.latticeOf l u A (U ⊓ V) = W.meet (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).meet (v.bound_latticeOf p a V))).mp
  focus (rewrite [(v.bound_latticeOf p a U).latticeCut_meet (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf, latticeCut_latticeOf]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem latticeOf_sup :
    v.latticeOf l u A (U ⊔ V) = W.join (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).join (v.bound_latticeOf p a V))).mp
  focus (rewrite [(v.bound_latticeOf p a U).latticeCut_join (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf, latticeCut_latticeOf]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem gap_latticeOf :
    W.formGap (v.latticeOf l u A U) (v.latticeOf l u A V) = W.charge.gap U V := by
  focus (rewrite [← (v.bound_latticeOf p a U).gap_latticeCut (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

section
variable (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
include p q a

theorem latticeOf_im_winUp :
    v.latticeOf l u A (v.winUp l m u A).im = v.shift m A := by
  have e := v.latticeOf_winUp p q a le_rfl
  focus (rewrite [map_full, latticeOf_full] at e; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable (s : U ≤ (v.win l u A).full)
include s

theorem meet_latticeOf_shift :
    W.meet (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf l m A ((v.winUp l m u A).comap U) := by
  have r := p.trans q
  focus (rewrite [← v.latticeOf_im_winUp p q a, ← latticeOf_inf,
    inf_comm, ← map_comap, latticeOf_winUp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem join_latticeOf_shift :
    W.join (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf m u A ((v.winDown l m u A).map U) := by
  have r := p.trans q
  focus (rewrite [← v.latticeOf_im_winUp p q a, ← latticeOf_sup,
      (v.exact_winUp_winDown p q A).eq,
      ← v.latticeOf_winDown p q A ((v.winDown l m u A).map U),
      comap_map, src_winDown, inf_of_le_left s, sup_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

 

theorem panel_bot (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A ⊥ = v.shift l A := by
  rw [panel, v.winSpec_bot p a, v.latticeOf_bot p a]

theorem panel_full (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A (W.η.ob A).full = v.shift u A := by
  rw [panel, v.winSpec_full p a, v.latticeOf_full p a]

theorem panel_neg_zero (h A X) :
    v.panel (-h) 0 A X = v.modif h A (v.spec h A X) := by
  rw [panel, latticeOf_neg_zero, winSpec_neg_zero]

theorem shift_panel (l u t A X) :
    v.shift t (v.panel l u A X) = v.panel (l+t) (u+t) A X := by
  rw [panel, shift_latticeOf, shiftCut_winSpec, panel]

namespace Dom

variable {v} (x : v.Dom A X)
include x

theorem bound_panel (p : l ≤ u) :
    v.Bound l u A (v.panel l u A X) :=
  v.bound_latticeOf p x.bundle _

theorem lo_panel (p : l ≤ u) : W.Below (v.shift l A) (v.panel l u A X) :=
  (x.bound_panel p).lo

theorem hi_panel (p : l ≤ u) : W.Below (v.panel l u A X) (v.shift u A) :=
  (x.bound_panel p).hi

theorem panel_point (t) : v.panel t t A X = v.shift t A :=
  (x.hi_panel le_rfl).antisymm (x.lo_panel le_rfl)

theorem panel_eq_modif (p : l ≤ u) :
    v.panel l u A X =
      v.modif (u-l) (v.shift u A) (v.spec (u-l) (v.shift u A) X) := by
  rw [panel, latticeOf_eq_modif, x.winSpec_eq_spec p]

theorem panel_shift (p : l ≤ u) (w : W.Place) (t) :
    v.panel l u (w.shift t A) X = w.shift t (v.panel l u A X) := by
  rw [panel, x.winSpec_shift p, latticeOf_shift, panel]

theorem latticeCut_panel (p : l ≤ u) :
    v.latticeCut l u A (v.panel l u A X) = v.winSpec l u A X :=
  v.latticeCut_latticeOf p x.bundle (x.winSpec_le p)

theorem d_panel (p : l ≤ u) :
    W.d (v.panel l u A X) = W.d (v.shift l A) + v.weight * (u-l) * len X := by
  rw [panel, v.d_latticeOf p x.bundle (x.winSpec_le p), x.charge_winSpec p]

theorem gap_panel_le (p : l ≤ u) (y : v.Dom A Y) :
    W.formGap (v.panel l u A X) (v.panel l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [← (x.bound_panel p).gap_latticeCut (y.bound_panel p),
      x.latticeCut_panel p, y.latticeCut_panel p]
  exact x.gap_winSpec_le p y

theorem panel_meet (p : l ≤ m) (q : m ≤ u) :
    W.meet (v.panel l u A X) (v.shift m A) = v.panel l m A X := by
  rw [panel, v.meet_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winUp_winSpec p q, panel]

theorem panel_join (p : l ≤ m) (q : m ≤ u) :
    W.join (v.panel l u A X) (v.shift m A) = v.panel m u A X := by
  rw [panel, v.join_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winDown_winSpec p q, panel]

theorem panel_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u A Y) :=
  v.latticeOf_mono p x.bundle (x.winSpec_mono p y le)

theorem comm_panel_shift (p : l ≤ u) (t) :
    W.Comm (v.panel l u A X) (v.shift t A) :=
  (x.bound_panel p).comm.symm.trans (v.comm_shift_right x.bundle t)

theorem panel_upper (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l m A X) (v.panel l u A X) := by
  rw [← x.panel_meet p q]
  exact (x.comm_panel_shift (p.trans q) _).meet_left

theorem panel_lower (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l u A X) (v.panel m u A X) := by
  rw [← x.panel_join p q]
  exact (x.comm_panel_shift (p.trans q) _).join_left

theorem integral_panel {g} (p : l ≤ u) (y : v.Dom B Y)
    (i : W.Integral A B g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel l u B Y) g := by
  apply (v.integral_latticeOf_iff p i (x.winSpec_le p) _).mpr
  exact x.map_winSpec p y (W.lift_on ..) (by rwa [i.eta_lift])

variable {s t : ℝ}

theorem panel_interval_mono (p : l ≤ u) (q : s ≤ t) (ls : l ≤ s) (ut : u ≤ t) :
    W.Below (v.panel l u A X) (v.panel s t A X) :=
  (x.panel_upper p ut).trans (x.panel_lower ls q)

theorem integral_panel_eq_width {g} (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (i : W.Integral (v.shift u A) (v.shift t B) g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel s t B Y) g := by
  have q := sub_nonneg.mpr p
  rw [x.panel_eq_modif p, y.panel_eq_modif (sub_nonneg.mp (e.symm ▸ q)), e,
    v.integral_modif_iff q i ((x.shift v u).spec_le q)]
  exact (x.shift v u).map_spec q (y.shift v t) (W.lift_on ..) (by rwa [i.eta_lift])

theorem below_panel_eq_width (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (h : W.Below (v.shift u A) (v.shift t B)) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel s t B Y) := by
  constructor
  rw [(x.hi_panel p).eta]
  apply x.integral_panel_eq_width p e y h.toIntegral
  rw [map_id]
  exact inf_le_left.trans le

theorem below_panel (p : l ≤ u) (y : v.Dom B Y) (h : W.Below A B) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u B Y) :=
  x.below_panel_eq_width p rfl y (h.shift v u) le

 
theorem mul_panel (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y) :
    W.Below (v.panel l u A X * v.panel s t B Y)
      (v.panel (l+t) (u+t) (A * B) (X * Y)) := by
  have q : s ≤ t := sub_nonneg.mp (e.symm ▸ sub_nonneg.mpr p)
  have x' := x.winSpec_le p
  have y' := y.winSpec_le q
  rw [win_eq_red] at x'
  rw [win_eq_red, e] at y'
  unfold panel
  rw [latticeOf_eq_modif, latticeOf_eq_modif, latticeOf_eq_modif,
      ← x.winSpec_mul_winSpec p y e, e, add_sub_add_right_eq_sub, ← shift_mul_shift]
  exact v.modif_mul_le (sub_nonneg.mpr p) (x.bundle.shift v u) (y.bundle.shift v t) x' y'

theorem panel_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.panel l u (A * B) (X * (W.η.ob B).full) = v.panel l u A X * B := by
  have s := x.winSpec_le p
  rw [win_eq_red] at s
  unfold panel
  rw [latticeOf_eq_modif, x.winSpec_mul_full p b, shift_mul, latticeOf_eq_modif]
  exact v.modif_mul_full (sub_nonneg.mpr p) (x.bundle.shift v u) b s

theorem panel_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.panel l u (B * A) ((W.η.ob B).full * X) = B * v.panel l u A X := by
  have s := x.winSpec_le p
  rw [win_eq_red] at s
  unfold panel
  rw [latticeOf_eq_modif, x.winSpec_full_mul p b, mul_shift, latticeOf_eq_modif]
  exact v.modif_full_mul (sub_nonneg.mpr p) b (x.bundle.shift v u) s

end Dom
end Place
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Map
open Sheet Arr Ob

variable {W V Z : Coh} [W.Strict] [V.Strict] [Z.Strict]
variable {v : W.Place} {w : V.Place} {z : Z.Place}
variable {F : W.Map V} {G : V.Map Z} {A B : W.C.Ob} {X : W.G.Cut}

theorem line (F : W.Map V) (a : W.Line A) : V.Line (F.c.ob A) :=
  ⟨F.bundle a.bundle, by rw [F.eta_ob, a.eta, F.g.ob_one]⟩

 
noncomputable def pushPlace (F : W.Map V) (v : W.Place) : V.Place :=
  .basic v.weight (fun t => F.c.ob (v.line t)) v.pos
    (by rw [v.zero, F.c.ob_one])
    (by intros; rw [v.add, F.c.ob_mulT])
    (fun t => F.line (v.isLine t))
    (fun p => F.below (v.mono p))
    (fun t => (F.d (v.line t)).trans (v.d_line t))

theorem places_pushPlace (F : W.Map V) (v) : F.Places v (F.pushPlace v) :=
  ⟨fun _ => rfl⟩

theorem places_id (v : W.Place) : (id W).Places v v := ⟨fun _ => rfl⟩

namespace Places

theorem comp (q : G.Places w z) (p : F.Places v w) :
    (G.comp F).Places v z where
  line t := by rw [comp_c_ob, p.line, q.line]

variable (p : F.Places v w)
include p

theorem weight : w.weight = v.weight := by
  have e := F.d (v.line 1)
  rwa [p.line, w.d_line, v.d_line, mul_one, mul_one] at e

theorem shift (t A) : F.c.ob (v.shift t A) = w.shift t (F.c.ob A) := by
  rw [Place.shift, F.c.ob_mulT, p.line, Place.shift]

theorem shiftArr (t f) : F.c.arr (v.shiftArr t f) = w.shiftArr t (F.c.arr f) := by
  rw [Place.shiftArr, F.c.arr_mulT, F.c.arr_idT, p.line, Place.shiftArr]

theorem shiftCut (t U) : F.c.cut (v.shiftCut t U) = w.shiftCut t (F.c.cut U) := by
  rw [Place.shiftCut, F.c.cut_mul, F.c.cut_fullT, p.line, Place.shiftCut]

theorem step (s t A) : F.c.arr (v.step s t A) = w.step s t (F.c.ob A) := by
  rcases le_or_gt s t with e|e
  · unfold Place.step
    rw [F.c.arr_mulT, F.arr_incl (v.mono e), p.line, p.line, F.c.arr_idT]
  · rw [v.step_eq_zero_of_lt e, w.step_eq_zero_of_lt e,
        F.c.arr_zeroT, p.shift, p.shift]

theorem incoming (h A) : F.c.arr (v.incoming h A) = w.incoming h (F.c.ob A) := by
  rw [v.incoming_eq, p.step, w.incoming_eq]

theorem outgoing (h A) : F.c.arr (v.outgoing h A) = w.outgoing h (F.c.ob A) := by
  rw [v.outgoing_eq, p.step, w.outgoing_eq]

theorem power (h A) : F.c.cut (v.power h A) = w.power h (F.c.ob A) := by
  unfold Place.power
  rw [F.c.cut_imT, p.incoming]

theorem red (h A) : F.c.ob (v.red h A) = w.red h (F.c.ob A) := by
  focus (rewrite [v.red_eq_quot, F.c.ob_quotT, p.power, w.red_eq_quot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem reduce (h A) : F.c.arr (v.reduce h A) = w.reduce h (F.c.ob A) := by
  focus (rewrite [v.reduce_eq_proj, F.c.arr_projT, p.power, w.reduce_eq_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem tape (h) : F.c.ob (v.tape h) = w.tape h := by
  rw [← v.red_one, p.red, F.c.ob_one, w.red_one]

theorem tapeProj (h) : F.c.arr (v.tapeProj h) = w.tapeProj h := by
  rw [← v.reduce_one, p.reduce, F.c.ob_one, w.reduce_one]

theorem redArr (h f) : F.c.arr (v.redArr h f) = w.redArr h (F.c.arr f) := by
  unfold Place.redArr
  rw [F.c.arr_mulT, F.c.arr_idT, p.tape]

theorem down (h k A) : F.c.arr (v.down h k A) = w.down h k (F.c.ob A) := by
  unfold Place.down
  rw [p.reduce, p.red]

theorem up (h k A) : F.c.arr (v.up h k A) = w.up h k (F.c.ob A) := by
  apply (F.c.epi_arrT (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A))).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  · rw [p.shiftArr, p.reduce]
    (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))
  · have e : -(k-h) = h-k := neg_sub ..
    focus (rewrite [← F.c.arr_compT, v.up_reduce, F.c.arr_compT,
         p.reduce, p.incoming, p.shiftArr, p.reduce, w.up_reduce]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem killed_iff {h} : w.Killed h (F.c.ob A) ↔ v.Killed h A := by
  have e : w.power h (F.c.ob A) = ⊥ ↔ v.power h A = ⊥ := by
    rw [← F.c.cut_injT (v.power_le h A) bot_le, F.c.cut_bot, p.power]
  exact ⟨fun a => ⟨a.nonneg, e.mp a.power⟩, fun a => ⟨a.nonneg, e.mpr a.power⟩⟩

theorem killed {h} (a : v.Killed h A) : w.Killed h (F.c.ob A) :=
  p.killed_iff.mpr a

theorem local_iff : w.Local (F.c.ob A) ↔ v.Local A :=
  exists_congr fun _ => p.killed_iff

theorem coprime_iff {v' w'} (p' : F.Places v' w') :
    w.Coprime w' ↔ v.Coprime v' := by
  apply forall_congr' fun h => forall_congr' fun k => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [← F.c.cut_injT (sup_le (v.power_le h _) (v'.power_le k 1)) le_rfl,
      F.c.cut_sup, p.power, p'.power, F.c.cut_fullT, F.c.ob_one]

theorem coprime {v' w'} (p' : F.Places v' w') (h : v.Coprime v') :
    w.Coprime w' :=
  (p.coprime_iff p').mpr h

theorem spec_reg {h} (e : 0 ≤ h) (x : W.Reg A X) :
    F.c.cut (v.spec h A X) = w.spec h (F.c.ob A) (F.g.cut X) := by
  rw [v.spec_reg e x, w.spec_reg e (F.reg x),
    ← Place.tape, ← Place.tape, F.c.cut_mul, F.c.cut_fullT, p.tape, F.cut_sat x]

theorem win (l u A) :
    F.c.ob (v.win l u A) = w.win l u (F.c.ob A) := by
  unfold Place.win
  rw [p.shift, p.red]

theorem winArr (l u A) :
    F.c.arr (v.winArr l u A) = w.winArr l u (F.c.arr A) := by
  unfold Place.winArr
  rw [p.shiftArr, p.redArr]

theorem winProj (l u A) :
    F.c.arr (v.winProj l u A) = w.winProj l u (F.c.ob A) := by
  unfold Place.winProj
  rw [p.shiftArr, p.reduce]

theorem winDown (l m u A) :
    F.c.arr (v.winDown l m u A) = w.winDown l m u (F.c.ob A) := by
  unfold Place.winDown
  rw [p.shiftArr, p.down]

theorem winUp (l m u A) :
    F.c.arr (v.winUp l m u A) = w.winUp l m u (F.c.ob A) := by
  unfold Place.winUp
  rw [p.shiftArr, p.up]

theorem winSpec_reg {l u} (e : l ≤ u) (x : W.Reg A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec_reg (sub_nonneg.mpr e) x]

theorem bound {l u} (b : v.Bound l u A B) :
    w.Bound l u (F.c.ob A) (F.c.ob B) where
  le := b.le
  bundle := F.bundle b.bundle
  lo := p.shift l A ▸ F.below b.lo
  hi := p.shift u A ▸ F.below b.hi

theorem lat (b : v.Lat A B) :
    w.Lat (F.c.ob A) (F.c.ob B) := by
  obtain ⟨l,u,b⟩ := b
  exact ⟨l,u,p.bound b⟩

theorem modif {h U} (e : U ≤ (v.red h A).full) :
    F.c.ob (v.modif h A U) = w.modif h (F.c.ob A) (F.c.cut U) := by
  unfold Place.modif
  focus (rewrite [F.c.ob_subT, F.c.cut_comapT, p.reduce]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem modifCut (h) (b : W.Below B A) :
    F.c.cut (v.modifCut h A B) = w.modifCut h (F.c.ob A) (F.c.ob B) := by
  unfold Place.modifCut
  focus (rewrite [F.c.cut_mapT, p.reduce, F.c.cut_imT, F.arr_incl b]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem latticeOf {l u U} (e : U ≤ (v.win l u A).full) :
    F.c.ob (v.latticeOf l u A U) = w.latticeOf l u (F.c.ob A) (F.c.cut U) := by
  unfold Place.latticeOf
  focus (rewrite [F.c.ob_subT, F.c.cut_comapT, p.shift, p.winProj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem latticeCut {l u} (b : v.Bound l u A B) :
    F.c.cut (v.latticeCut l u A B) = w.latticeCut l u (F.c.ob A) (F.c.ob B) := by
  unfold Place.latticeCut
  focus (rewrite [F.c.cut_mapT, p.winProj, F.c.cut_imT, F.arr_incl b.hi, p.shift]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem val (A B) :
    w.val (F.c.ob A) (F.c.ob B) = v.val A B := by
  unfold Place.val
  rw [F.d, F.d, p.weight]

end Places

theorem specPlaces_id (e : v.Extended) : (id W).SpecPlaces v v where
  toPlaces := places_id v
  left := e
  right := e
  spec _ _ := rfl

namespace SpecPlaces

theorem comp (q : G.SpecPlaces w z) (p : F.SpecPlaces v w) :
    (G.comp F).SpecPlaces v z where
  toPlaces := q.toPlaces.comp p.toPlaces
  left := p.left
  right := q.right
  spec h x := by
    rw [comp_c_cut, p.spec h x, q.spec h (F.host x)]
    rfl

variable (p : F.SpecPlaces v w)
include p

theorem dom (x : v.Dom A X) : w.Dom (F.c.ob A) (F.g.cut X) :=
  p.right.dom (F.host x.toHost)

theorem winSpec {l u} (e : l ≤ u) (x : W.Host A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec (sub_nonneg.mpr e) x]

theorem panel {l u} (e : l ≤ u) (x : W.Host A X) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  have s : v.winSpec l u A X ≤ (v.win l u A).full :=
    v.shiftCut_le_full u (p.left.spec_le (sub_nonneg.mpr e) x)
  rw [p.latticeOf s, p.winSpec e x]

end SpecPlaces
end Conjectures.Bsd.SeedC03.Coh.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.J --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C : W.C.Ob}

namespace Comm
variable (h : W.Comm A B)
include h

theorem meet_meet_of_below (k : W.Below C B) :
    W.meet (W.meet A B) C = W.meet A C := by
  have x := h.meet_right.comm_left k
  have y := h.trans k.comm.symm
  exact ((x.meet_left.trans h.meet_left).meet x.meet_right).antisymm
    ((y.meet_left.meet (y.meet_right.trans k)).meet y.meet_right)

theorem join_join_of_below (k : W.Below B C) :
    W.join (W.join A B) C = W.join A C := by
  have x := h.join_right.comm_right k
  have y := h.trans k.comm
  exact ((y.join_left.join (k.trans y.join_right)).join y.join_right).antisymm
    ((h.join_left.trans x.join_left).join x.join_right)

theorem gap_join_of_below (k : W.Below B C) :
    W.formGap (W.join A B) C = W.formGap A C := by
  rw [(h.join_right.comm_right k).gap_join, h.join_join_of_below k, (h.trans k.comm).gap_join]

theorem gap_meet_of_below (k : W.Below C B) :
    W.formGap (W.meet A B) C = W.formGap A C - W.formGap A B := by
  rw [(h.meet_right.comm_left k).gap_meet, h.meet_meet_of_below k,
    (h.trans k.comm.symm).gap_meet, h.gap_meet]
  ring

end Comm

namespace Place

variable {v : W.Place} {X Y : W.G.Cut} {l u l' u' : ℝ}

namespace Dom

variable (x : v.Dom A X)
include x

private noncomputable def fee (v : W.Place) (l u : ℝ) (A B : W.C.Ob) (X : W.G.Cut) :=
  v.weight * u * len X - W.formGap (v.panel l u A X) B

private theorem fee_meet (b : v.Bound l u A B) :
    fee v l u A B X = v.weight * l * len X +
      (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [fee, ((x.hi_panel b.le).comm_left b.hi).gap_meet,
    x.d_panel b.le]
  ring

private theorem fee_lower (b : v.Bound l u A B) (p : l' ≤ l) :
    fee v l' u A B X = fee v l u A B X := by
  rw [fee, fee, ← x.panel_join p b.le, (x.comm_panel_shift (p.trans b.le) l).gap_join_of_below b.lo]

private theorem fee_upper (b : v.Bound l u A B) (p : u ≤ u') :
    fee v l u' A B X = fee v l u A B X := by
  rw [x.fee_meet (b.widen le_rfl p), x.fee_meet b, ← x.panel_meet b.le p,
    (x.comm_panel_shift (b.le.trans p) u).meet_meet_of_below b.hi]

private theorem fee_widen (b : v.Bound l u A B) (p : l' ≤ l) (q : u ≤ u') :
    fee v l' u' A B X = fee v l u A B X :=
  (x.fee_upper (b.widen p le_rfl) q).trans (x.fee_lower b p)

private theorem fee_indep (b : v.Bound l u A B) (b' : v.Bound l' u' A B) :
    fee v l u A B X = fee v l' u' A B X :=
  (x.fee_widen b (min_le_left ..) (le_max_left ..)).symm.trans
    (x.fee_widen b' (min_le_right ..) (le_max_right ..))

private theorem fee_formula (b : v.Bound l u A B) :
    fee v l u A B X / v.weight = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight := by
  rw [fee, ← (x.bound_panel b.le).gap_latticeCut b, x.latticeCut_panel b.le,
    Charge.gap, x.charge_winSpec b.le]
  have := v.pos
  field_simp
  ring

theorem J_eq (b : v.Bound l u A B) :
    v.J A B X = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight :=
  Classical.epsilon_spec (show ∃ r : ℝ, ∀ ⦃l u⦄, v.Bound l u A B →
      r = l * len X +
        W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight from
    ⟨fee v l u A B X / v.weight, fun _ _ b' => by
        rw [x.fee_indep b b', x.fee_formula b']⟩) b

private theorem weight_J (b : v.Bound l u A B) :
    v.weight * v.J A B X = fee v l u A B X := by
  rw [x.J_eq b, ← x.fee_formula b, mul_div_cancel₀ _ v.pos.ne']

theorem J_gap (b : v.Bound l u A B) :
    v.weight * v.J A B X = v.weight * u * len X - W.formGap (v.panel l u A X) B :=
  x.weight_J b

theorem J_meet (b : v.Bound l u A B) :
    v.weight * v.J A B X =
      v.weight * l * len X + (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) :=
  (x.weight_J b).trans (x.fee_meet b)

theorem J_self : v.J A A X = 0 := by
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (v.bound_refl x.bundle), x.panel_point, shift_zero, x.bundle.formGap_self]
  ring

theorem J_shift_right (b : v.Lat A B) (t) :
    v.J A (v.shift t B) X = v.J A B X + t * len X := by
  obtain ⟨l,u,b⟩ := b
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap (b.shift_right t), ← v.shift_panel,
    v.formGap_shift t ((x.hi_panel b.le).comm_left b.hi),
    mul_add _ (v.J ..), x.J_gap b]
  ring

theorem J_shift (t) : v.J A (v.shift t A) X = t * len X := by
  rw [x.J_shift_right (v.lat_refl x.bundle), x.J_self, zero_add]

theorem J_gap_le (b : v.Lat A B) (c : v.Lat A C) :
    v.weight * (v.J A B X - v.J A C X) ≤ W.formGap B C := by
  obtain ⟨l,u,b,c⟩ := b.common c
  rw [mul_sub, x.J_gap b, x.J_gap c]
  linarith only [((x.hi_panel b.le).comm_left b.hi).gap_triangle (b.hi.comm_left c.hi)]

theorem J_mono (b : v.Lat A B) (c : v.Lat A C) (h : W.Below B C) :
    v.J A B X ≤ v.J A C X := by
  have k := x.J_gap_le b c
  rwa [h.formGap, ← mul_zero v.weight, mul_le_mul_iff_right₀ v.pos, sub_nonpos] at k

theorem J_between (b : v.Bound l u A B) :
    l * len X ≤ v.J A B X ∧ v.J A B X ≤ u * len X := by
  rw [← x.J_shift, ← x.J_shift]
  exact ⟨x.J_mono (v.lat_shift x.bundle l) b.lat b.lo,
    x.J_mono b.lat (v.lat_shift x.bundle u) b.hi⟩

theorem J_sub_le (y : v.Dom A Y) (b : v.Bound l u A B) :
    v.J A B X - v.J A B Y ≤ u * gap X Y - l * gap Y X := by
  apply (mul_le_mul_iff_right₀ v.pos).mp
  rw [mul_sub, x.J_gap b, y.J_gap b]
  have e : len X = gap X Y - gap Y X + len Y := by
    rw [gap, gap, inf_comm]; ring
  rw [e]
  have c := (y.hi_panel b.le).comm_left (x.hi_panel b.le)
  linarith only [c.gap_triangle ((x.hi_panel b.le).comm_left b.hi), y.gap_panel_le b.le x]

theorem J_inc (y : v.Dom A Y) (b : v.Bound l u A B) (le : X ≤ Y) :
    l * (len Y - len X) ≤ v.J A B Y - v.J A B X ∧
    v.J A B Y - v.J A B X ≤ u * (len Y - len X) := by
  have e : gap X Y = 0 := by rw [gap, inf_of_le_left le, sub_self]
  have f : gap Y X = len Y - len X := by rw [gap, inf_of_le_right le]
  have h := x.J_sub_le y b
  have k := y.J_sub_le x b
  rw [e, f] at h k
  constructor <;> linarith only [h, k]

 

theorem lat (b : v.Lat A B) : v.Dom B X := b.comm.dom_iff.mp x

variable {s t : ℝ}

 
theorem panel_change (b : v.Lat A B) (p : l ≤ u) (q : s ≤ t)
    (lo : W.Below (v.shift l A) (v.shift s B))
    (hi : W.Below (v.shift t B) (v.shift u A)) :
    v.panel s t B X =
      W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B) := by
  have y := x.lat b
  have st := v.shift_mono q y.bundle
  have bs : v.Bound l u A (v.shift s B) := ⟨p, x.bundle, lo, st.trans hi⟩
  have bt : v.Bound l u A (v.shift t B) := ⟨p, x.bundle, lo.trans st, hi⟩
  have c := (x.hi_panel p).comm_left hi
  have d := c.meet_right.comm_left st
  have le : W.Below (v.panel s t B X)
      (W.join (W.meet (v.panel l u A X) (v.shift t B)) (v.shift s B)) := by
    have e : t - (u-l) ≤ t := sub_le_self t (sub_nonneg.mpr p)
    have k := (y.below_panel_eq_width e (sub_sub_cancel _ _).symm x hi le_rfl).meet
      (y.hi_panel e)
    rcases le_total s (t-(u-l)) with h | h
    · exact ((y.panel_lower h e).trans k).trans d.join_left
    · rw [← y.panel_join h q]
      exact (k.trans d.join_left).join d.join_right
  apply le.eq_of_d
  rw [d.d_join, d.gap_meet, c.meet_meet_of_below st, y.d_panel q]
  have e := x.J_meet bs
  have f := x.J_meet bt
  rw [x.J_shift_right b] at e f
  linarith only [e, f]

theorem J_cocycle (b : v.Lat A B) (c : v.Lat B C) :
    v.J A C X = v.J A B X + v.J B C X := by
  obtain ⟨s,t,c⟩ := c
  obtain ⟨l,u,bs,bt⟩ := (b.shift_right s).common (b.shift_right t)
  have ac : v.Bound l u A C :=
    ⟨bs.le, x.bundle, bs.lo.trans c.lo, c.hi.trans bt.hi⟩
  have e := (x.hi_panel bt.le).comm_left bt.hi
  have d := e.meet_right.comm_left (c.lo.trans c.hi)
  apply mul_left_cancel₀ v.pos.ne'
  rw [x.J_gap ac, mul_add, (x.lat b).J_gap c,
      x.panel_change b bs.le c.le bs.lo bt.hi,
      d.gap_join_of_below c.lo, e.gap_meet_of_below c.hi]
  have eq := x.J_gap bt
  rw [x.J_shift_right b] at eq
  linarith only [eq]

theorem J_symm (b : v.Lat A B) : v.J B A X = -v.J A B X :=
  eq_neg_of_add_eq_zero_right ((x.J_cocycle b b.symm).symm.trans x.J_self)

end Dom
end Place

namespace Reg
variable {v : W.Place} {X : W.G.Cut} {l u : ℝ} (x : W.Reg A X)
include x

theorem deg_lat (b : v.Lat A B) : W.deg B X = W.deg A X + v.weight * v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have y := x.shift v u
  have e : W.sat B X =
      (W.incl B (v.shift u A)).comap (W.sat (v.shift u A) X) := by
    rw [← y.sat_comap (W.incl_bundle_on ..), b.hi.eta_incl,
        comap_id, b.hi.eta, inf_of_le_left y.le]
  focus (rewrite [(x.dom v).J_gap b,
    ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, x.winSpec_eq_proj v b.le,
    W.charge.gap_map, b.comap_latticeCut, Charge.gap, charge_sat,
    v.deg_shift u x, inf_comm,
    ← W.charge.comap_mono_arr b.hi.mono_incl, ← e, charge_sat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  ring

theorem deg_bound (b : v.Bound l u A B) :
    W.deg B X - W.deg A X =
      v.weight * l * len X +
        (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [x.deg_lat b.lat, add_sub_cancel_left, (x.dom v).J_meet b]

theorem deg_modif {h} {U} (p : 0 ≤ h) (u : U ≤ (v.red h A).full) :
    W.deg (v.modif h A U) X =
      W.deg A X - W.charge.gap (v.spec h A X) U := by
  have b := v.bound_modif p x.bundle U
  rw [x.deg_lat b.lat, (x.dom v).J_gap b, ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, v.winSpec_neg_zero, v.latticeCut_neg_zero,
    v.modifCut_modif p x.bundle u]
  ring

end Reg

namespace Place.Lat

variable {v : W.Place} (b : v.Lat A B)
include b

theorem J_bot : v.J A B ⊥ = 0 := by
  have e := b.left.reg_bot.deg_lat b
  rw [b.left.deg_bot, b.right.deg_bot, zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left v.pos.ne'

theorem J_full : v.J A B (W.η.ob A).full = v.val A B := by
  unfold val
  rw [eq_div_iff v.pos.ne', mul_comm]
  have e := b.left.reg_full.deg_lat b
  rw [deg_full, b.comm.eta, deg_full, ← b.comm.eta] at e
  exact (eq_sub_iff_add_eq').mpr e.symm

end Place.Lat

namespace Map
variable {V : Coh} [V.Strict] {F : W.Map V} {v : W.Place} {w : V.Place} {X : W.G.Cut}

theorem Places.panel_reg (p : F.Places v w) (x : W.Reg A X) {l u} (e : l ≤ u) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  rw [p.latticeOf ((x.dom v).winSpec_le e), p.winSpec_reg e x]

theorem Places.J_reg (p : F.Places v w) (x : W.Reg A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  have e := (F.reg x).deg_lat (p.lat b)
  rw [F.deg x, F.deg (b.comm.reg_iff.mp x), p.weight, x.deg_lat b] at e
  exact mul_left_cancel₀ v.pos.ne' (add_left_cancel e.symm)

theorem SpecPlaces.J (p : F.SpecPlaces v w) (x : W.Host A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have d := p.left.dom x
  apply mul_left_cancel₀ w.pos.ne'
  rw [(p.dom d).J_gap (p.bound b), p.weight, d.J_gap b, F.len_cut x.le, ← p.panel b.le x,
      F.formGap ((d.hi_panel b.le).comm_left b.hi)]

end Map
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C : Sheet} {X Y : C.Ob} {U V U' V' : C.Cut}

namespace Charge
variable (q : C.Charge)

lemma codim_bot (X : C.Ob) : q.codim X ⊥ = q.obj X := by rw [codim, q.zero, sub_zero]

lemma codim_full (X : C.Ob) : q.codim X X.full = 0 := sub_self _

lemma add_codim (X : C.Ob) (U : C.Cut) : q U + q.codim X U = q.obj X := by
  unfold codim; ring

lemma codim_val (X : C.Ob) (U V : C.Cut) :
    q.codim X (U ⊓ V) + q.codim X (U ⊔ V) = q.codim X U + q.codim X V := by
  unfold codim
  rw [← add_sub_add_comm, ← add_sub_add_comm _ _ (q.eval U) (q.eval V), val]

lemma codim_sup (X : C.Ob) (U V : C.Cut) :
    q.codim X (U ⊔ V) = q.codim X U - q.gap V U := by
  rw [codim, codim, gap_eq_sup, sup_comm V]; ring

lemma codim_eq_gap (h : U ≤ X.full) : q.codim X U = q.gap X.full U := by
  rw [gap_eq_sup, sup_of_le_left h]; rfl

lemma codim_comap (f : C.Arr) (U : C.Cut) :
    q.codim f.src (f.comap U) = q.gap f.im U := by
  rw [q.codim_eq_gap (f.comap_le_full U), ← q.gap_map f le_rfl, f.map_full (by rfl)]

lemma codim_comap_epi {f : C.Arr} (he : f.Epi) (hu : U ≤ f.tgt.full) :
    q.codim f.src (f.comap U) = q.codim f.tgt U := by
  rw [codim_comap, codim_eq_gap q hu, he]

lemma codim_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    q.codim ((HasPlus.plus (X) (Y))) (X.box Y U V) = q.codim X U + q.codim Y V := by
  rw [codim, hp_ob_eq, obj_plus, box q X Y U V hu hv, codim, codim]; ring

lemma codim_eq_quot [C.Coker] (hu : U ≤ X.full) :
    q.codim X U = q.obj (X.quot U) :=
  (q.obj_quot X U hu).symm

end Charge

namespace Ob
lemma qprod_eq_cross [C.Tensor] [C.Rectangle] (X : C.Ob) (U : C.Cut) (Y : C.Ob)
    (V : C.Cut) : X.qprod U Y V = X.cross Y U V := rfl

variable [C.Length]

lemma codim_bot (X : C.Ob) : X.codim ⊥ = X.rk := (Length.charge C).codim_bot X

lemma codim_full (X : C.Ob) : X.codim X.full = 0 := sub_self _

lemma codim_anti (X : C.Ob) : Antitone X.codim :=
  fun _ _ h => sub_le_sub_left (len_mono h) _

lemma codim_nonneg (hu : U ≤ X.full) : 0 ≤ X.codim U :=
  (codim_full X).symm.trans_le (X.codim_anti hu)

lemma codim_le (X : C.Ob) (U : C.Cut) : X.codim U ≤ X.rk :=
  (X.codim_anti bot_le).trans_eq (codim_bot X)

lemma codim_eq_zero_iff [C.Ranked] (hu : U ≤ X.full) :
    X.codim U = 0 ↔ U = X.full :=
  ⟨fun h => eq_of_len_eq hu (eq_of_sub_eq_zero h).symm, fun h => h.symm ▸ codim_full X⟩

lemma continuous_codim (X : C.Ob) : Continuous X.codim :=
  continuous_const.sub Cut.len_lipschitz.continuous

lemma len_add_codim (X : C.Ob) (U : C.Cut) : len U + X.codim U = X.rk :=
  (Length.charge C).add_codim X U

lemma codim_val (X : C.Ob) (U V : C.Cut) :
    X.codim (U ⊓ V) + X.codim (U ⊔ V) = X.codim U + X.codim V :=
  (Length.charge C).codim_val X U V

lemma codim_sup (X : C.Ob) (U V : C.Cut) :
    X.codim (U ⊔ V) = X.codim U - gap V U :=
  (Length.charge C).codim_sup X U V

lemma codim_eq_gap (hu : U ≤ X.full) : X.codim U = gap X.full U :=
  (Length.charge C).codim_eq_gap hu

lemma codim_comap (f : C.Arr) (U : C.Cut) :
    f.src.codim (f.comap U) = gap f.im U :=
  (Length.charge C).codim_comap f U

lemma codim_comap_epi {f : C.Arr} (he : f.Epi) (hu : U ≤ f.tgt.full) :
    f.src.codim (f.comap U) = f.tgt.codim U :=
  (Length.charge C).codim_comap_epi he hu

lemma codim_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    ((HasPlus.plus (X) (Y))).codim (X.box Y U V) = X.codim U + Y.codim V :=
  (Length.charge C).codim_box hu hv

lemma codim_eq_quot [C.Coker] (hu : U ≤ X.full) :
    X.codim U = (X.quot U).rk :=
  (Length.charge C).codim_eq_quot hu

variable [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]

lemma len_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (X.cross Y U V) = len U * Y.rk + X.rk * len V - len U * len V := by
  rw [cross, eq_sub_iff_add_eq, add_comm]
  rw [← len_full, ← len_full, ← Cut.len_mul hu hv, ← Cut.len_mul hu le_rfl,
    ← Cut.len_mul le_rfl hv, ← PureRects.exchange hu hv]
  exact len_val _ _

lemma codim_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X * Y).codim (X.cross Y U V) = X.codim U * Y.codim V := by
  rw [codim, len_cross hu hv, rk_mul, codim, codim]
  ring

lemma gap_cross_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    gap (X.cross Y U V) (X.cross Y U' V') =
      X.codim U' * Y.codim V' - X.codim (U ⊔ U') * Y.codim (V ⊔ V') := by
  rw [← codim_cross hu' hv', ← codim_cross (sup_le hu hu') (sup_le hv hv'),
    cross_sup_sup, sup_comm, codim_sup]
  ring

lemma gap_cross_right (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    gap (X.cross Y U V) (X.cross Y U' V) = gap U U' * Y.codim V := by
  rw [gap_cross_cross hu hu' hv hv, sup_idem, sup_comm U, codim_sup]
  ring

lemma gap_cross_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    gap (X.cross Y U V) (X.cross Y U V') = X.codim U * gap V V' := by
  rw [gap_cross_cross hu hu hv hv', sup_idem, sup_comm V, codim_sup]
  ring

lemma dist_cross_right (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    dist (X.cross Y U V) (X.cross Y U' V) = dist U U' * Y.codim V := by
  rw [Cut.dist_eq, d1_eq, Cut.dist_eq, d1_eq, gap_cross_right hu hu' hv,
    gap_cross_right hu' hu hv, add_mul]

lemma dist_cross_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    dist (X.cross Y U V) (X.cross Y U V') = X.codim U * dist V V' := by
  rw [Cut.dist_eq, d1_eq, Cut.dist_eq, d1_eq, gap_cross_left hu hv hv',
    gap_cross_left hu hv' hv, mul_add]

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {A B : W.C.Ob} {U V : W.G.Cut}

lemma Bundle.qdeg_bot (h : W.Bundle A) : W.qdeg A ⊥ = W.d A := by
  simp [qdeg, h.deg_bot]

lemma qdeg_full (W : Coh) (A : W.C.Ob) :
    W.qdeg A (W.η.ob A).full = 0 := by simp [qdeg]

lemma Reg.qdeg (h : W.Reg A U) : W.qdeg A U = W.d (W.post A U) :=
  h.d_post.symm

lemma Reg.codim (h : W.Reg A U) :
    (W.η.ob A).codim U = W.r (W.post A U) :=
  h.r_post.symm

lemma Reg.qdeg_submod (hu : W.Reg A U) (hv : W.Reg A V) :
    W.qdeg A (U ⊓ V) + W.qdeg A (U ⊔ V) ≤ W.qdeg A U + W.qdeg A V := by
  unfold Coh.qdeg
  rw [sub_add_sub_comm, sub_add_sub_comm _ (W.deg A U)]
  exact sub_le_sub_left (W.supermod hu hv) _

lemma Integral.qdeg_submod {f} (h : W.Integral A B f) (hu : W.Reg A U) (hv : W.Reg B V) :
    W.qdeg A (U ⊓ f.comap V) + W.qdeg B (V ⊔ f.map U)
      ≤ W.qdeg A U + W.qdeg B V := by
  rw [← h.eta_lift]
  unfold qdeg
  rw [sub_add_sub_comm, sub_add_sub_comm _ (W.deg A U)]
  exact sub_le_sub_left (W.map_supermod (W.lift_on ..) hu hv) _

lemma Integral.qdeg_comap {f} (h : W.Integral A B f) (hv : W.Reg B V) :
    W.qdeg A (f.comap V) + W.qdeg B (V ⊔ f.im) ≤ W.qdeg B V := by
  have e := h.qdeg_submod h.left.reg_full hv
  rw [qdeg_full, zero_add, f.map_full h.on.src, inf_of_le_right] at e
  · exact e
  · rw [← h.on.src]
    exact f.comap_le_full V

lemma Isom.qdeg_map {f} (h : W.Isom A B f) (hu : W.Reg A U) :
    W.qdeg B (f.map U) = W.qdeg A U := by
  rw [qdeg, qdeg, h.deg_map hu, h.d]

 
lemma cutLoss_qdeg {f} (hf : (Arr.On (f) (A) (B))) (U V : W.G.Cut) :
    W.cutLoss f U V =
      W.qdeg A U + W.qdeg B V -
        W.qdeg A (U ⊓ (W.η.arr f).comap V) -
        W.qdeg B ((W.η.arr f).map U ⊔ V) := by
  rw [cutLoss, hf.src, hf.tgt]
  unfold qdeg
  ring

variable [W.Strict]

lemma Below.qdeg_le (h : W.Below A B) (hu : W.Reg A U) :
    W.qdeg A U ≤ W.qdeg B U := by
  rw [hu.qdeg, (h.reg_iff.mp hu).qdeg]
  exact (h.post hu).d_le

lemma Reg.qdeg_proj_map (hu : W.Reg A U) (hv : W.Reg A V) (h : U ≤ V) :
    W.qdeg (W.post A U) (((W.η.ob A).proj U).map V) = W.qdeg A V := by
  rw [Coh.qdeg, hu.d_post, hu.deg_proj_map hv h, Coh.qdeg]
  ring

lemma Reg.qdeg_proj_comap (hu : W.Reg A U) (hv : W.Reg (W.post A U) V) :
    W.qdeg A (((W.η.ob A).proj U).comap V) = W.qdeg (W.post A U) V := by
  rw [Coh.qdeg, hu.deg_proj_comap hv, Coh.qdeg, hu.d_post]
  ring

lemma Reg.qdeg_cross (hu : W.Reg A U) (hv : W.Reg B V) :
    W.qdeg (A * B) ((W.η.ob A).cross (W.η.ob B) U V) =
      (W.η.ob A).codim U * W.qdeg B V + W.qdeg A U * (W.η.ob B).codim V := by
  change W.qdeg _ (W.cyl A B U V) = _
  rw [Coh.qdeg, hu.deg_cyl hv, W.d_mul hu.bundle]
  change _ = (W.r A - len U) * (W.d B - _) + (W.d A - _) * (W.r B - len V)
  ring

namespace Place

variable (v : W.Place) {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) {S : W.C.Cut}
include p a

lemma below_qmod (S : W.C.Cut) : W.Below A (v.qmod h A S) := by
  simpa [qmod] using (v.below_modif p a S).shift v h

lemma bound_qmod (S : W.C.Cut) : v.Bound 0 h A (v.qmod h A S) :=
  ⟨p, a, by simpa using v.below_qmod p a S, (v.modif_below p a S).shift v h⟩

lemma bundle_qmod (S : W.C.Cut) : W.Bundle (v.qmod h A S) :=
  (v.below_qmod p a S).right

lemma eta_qmod (S : W.C.Cut) : W.η.ob (v.qmod h A S) = W.η.ob A :=
  (v.below_qmod p a S).eta.symm

lemma reg_qmod (S : W.C.Cut) :
    W.Reg (v.qmod h A S) U ↔ W.Reg A U :=
  (v.below_qmod p a S).reg_iff.symm

lemma qmod_bot : v.qmod h A ⊥ = A := by
  simp [qmod, v.modif_bot p a]

lemma qmod_full : v.qmod h A (v.red h A).full = v.shift h A := by
  rw [qmod, modif_full v p a]

lemma qmod_mono {S' : W.C.Cut} (hS : S ≤ S') :
    W.Below (v.qmod h A S) (v.qmod h A S') :=
  (v.modif_mono p a hS).shift v h

lemma qmod_mul_full (b : W.Bundle B) (hS : S ≤ (v.red h A).full) :
    v.qmod h (A * B) (S * B.full) = v.qmod h A S * B := by
  rw [qmod, qmod, v.modif_mul_full p a b hS, shift_mul]

lemma qmod_full_mul (b : W.Bundle B) (hS : S ≤ (v.red h B).full) :
    v.qmod h (A * B) (A.full * S) = A * v.qmod h B S := by
  rw [qmod, qmod, v.modif_full_mul p a b hS, mul_shift]

lemma d_qmod (hS : S ≤ (v.red h A).full) :
    W.d (v.qmod h A S) = W.d A + W.charge S := by
  rw [qmod, d_shift, v.d_modif p a hS, d_shift, (v.modif_below p a S).r]
  ring

omit a
lemma integral_qmod_iff {f} (hf : W.Integral A B f)
    (hS : S ≤ (v.red h A).full) (S' : W.C.Cut) :
    W.Integral (v.qmod h A S) (v.qmod h B S') f ↔
      (v.redArr h (W.lift A B f)).map S ≤ S' := by
  rw [qmod, qmod, integral_shift, v.integral_modif_iff p hf hS]

lemma deg_qmod (hu : W.Reg A U) (hS : S ≤ (v.red h A).full) :
    W.deg (v.qmod h A S) U = W.deg A U + W.charge (v.spec h A U ⊓ S) := by
  rw [qmod, v.deg_shift h ((v.modif_below p hu.bundle S).reg_iff.mpr hu),
    hu.deg_modif p hS, Charge.gap, (hu.dom v).charge_spec p]
  ring

lemma qdeg_qmod (hu : W.Reg A U) (hS : S ≤ (v.red h A).full) :
    W.qdeg (v.qmod h A S) U = W.qdeg A U + W.charge.gap S (v.spec h A U) := by
  rw [qdeg, qdeg, v.d_qmod p hu.bundle hS, v.deg_qmod p hu hS,
    Charge.gap, inf_comm S]
  ring

omit p
lemma qdeg_shift (t : ℝ) (hu : W.Reg A U) :
    W.qdeg (v.shift t A) U =
      W.qdeg A U + v.weight * t * (W.η.ob A).codim U := by
  rw [qdeg, qdeg, d_shift, v.deg_shift t hu]
  change _ = _ + _ * (W.r A - len U)
  ring

end Place
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ}
  {A B D : W.C.Ob} {U V U' V' : W.C.Cut} {X Y : W.G.Cut}

namespace Dom

lemma cross (a : v.Dom A X) (b : v.Dom B Y) :
    v.Dom (A*B) (W.cyl A B X Y) :=
  (a.mul (b.bundle.dom_full v)).sup ((a.bundle.dom_full v).mul b)

lemma codim_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge.codim (v.red h A) (v.spec h A X) =
      v.weight * h * (W.η.ob A).codim X := by
  change W.d (v.red h A) - _ = _
  rw [v.d_red p a.bundle, a.charge_spec p, Ob.codim, mul_sub]
  rfl

lemma codim_cross (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge.codim (v.red h A * v.red h B)
        ((v.red h A).cross (v.red h B) (v.spec h A X) U) =
      (W.η.ob A).codim X * W.charge.codim (v.red h B) U := by
  have hr {U} (hu : U ≤ (v.red h B).full) :
      W.charge ((v.red h A).full * U) = (W.η.ob A).rk * W.charge U := by
    have e := (a.bundle.dom_full v).charge_mul p b hu
    rwa [v.spec_full p a.bundle] at e
  rw [Charge.codim, Charge.obj, Ob.full_mul, hr le_rfl, Ob.cross,
    show ∀ s t, W.charge (s ⊔ t) = W.charge s + W.charge t - W.charge (s ⊓ t) from
      fun s t => by rw [← W.charge.val]; ring,
    a.exchange p b u, a.charge_mul p b le_rfl, hr u,
    a.charge_mul p b u, Ob.codim, Charge.codim, Charge.obj]
  ring

lemma codim_cross' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge.codim (v.red h B * v.red h A)
        ((v.red h B).cross (v.red h A) U (v.spec h A X)) =
      W.charge.codim (v.red h B) U * (W.η.ob A).codim X := by
  rw [mul_comm _ ((W.η.ob A).codim X), ← a.codim_cross p b u,
      ← Ob.map_swap_cross u (a.spec_le p)]
  rw [Charge.codim, Charge.codim, W.charge.map_mono_arr (Ob.mono_swap ..)]
  · change W.d _ - _ = W.d _ - _
    rw [W.d_mul_comm]
  · rw [Ob.src_swap]
    exact Ob.cross_le_full u (a.spec_le p)

omit [W.Strict] in
private lemma eq_of_codim (t : W.Tor A)
    (hu : U ≤ A.full) (hVU : V ≤ U)
    (e : W.charge.codim A U = W.charge.codim A V) :
    U = V := by
  rcases hVU.eq_or_lt with h|h
  · exact h.symm
  exact ((t.strict (hVU.trans hu) hu h).ne (sub_right_inj.mp e).symm).elim

lemma spec_cross (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A * B) (W.cyl A B X Y) =
      (v.red h A).cross (v.red h B) (v.spec h A X) (v.spec h B Y) := by
  apply eq_of_codim (v.tor_red p _) ((a.cross b).spec_le p)
  · rw [Ob.cross, ← a.spec_mul_red_full p b.bundle,
      ← b.spec_red_full_mul p a.bundle]
    exact (a.mul (b.bundle.dom_full v)).le_spec_sup p ((a.bundle.dom_full v).mul b)
  · rw [(a.cross b).codim_spec p, ← v.red_mul_red h A B,
      a.codim_cross p b.bundle (b.spec_le p), b.codim_spec p,
      W.η.ob_mulT, cyl, Ob.codim_cross a.le b.le]
    ring

omit [W.Strict] in
private lemma gap_of_codim {φ : W.C.Cut → W.C.Cut} {r : ℝ}
    (cd : ∀ ⦃X⦄, X ≤ A.full → W.charge.codim B (φ X) = r * W.charge.codim A X)
    (add : ∀ X Y, φ (X ⊔ Y) = φ X ⊔ φ Y)
    (u : U ≤ A.full) (v : V ≤ A.full) :
    W.charge.gap (φ U) (φ V) = r * W.charge.gap U V := by
  have h := cd (sup_le v u)
  rw [add, W.charge.codim_sup, cd v, W.charge.codim_sup, mul_sub] at h
  exact sub_right_inj.mp h

omit [W.Strict] in
private lemma inf_of_codim {φ : W.C.Cut → W.C.Cut} {r : ℝ}
    (t : W.Tor B)
    (cd : ∀ ⦃X⦄, X ≤ A.full → W.charge.codim B (φ X) = r * W.charge.codim A X)
    (full : ∀ ⦃X⦄, X ≤ A.full → φ X ≤ B.full)
    (mono : Monotone φ) (add : ∀ X Y, φ (X ⊔ Y) = φ X ⊔ φ Y)
    (u : U ≤ A.full) (v : V ≤ A.full) :
    φ (U ⊓ V) = φ U ⊓ φ V := by
  refine (eq_of_codim t (inf_le_left.trans (full u))
    (le_inf (mono inf_le_left) (mono inf_le_right)) ?_).symm
  apply add_right_cancel (b := W.charge.codim B (φ U ⊔ φ V))
  rw [W.charge.codim_val, ← add, cd u, cd v, cd (sup_le u v),
    cd (inf_le_left.trans u), ← mul_add, ← mul_add, W.charge.codim_val]

lemma gap_cross (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    W.charge.gap
        ((v.red h A).cross (v.red h B) (v.spec h A X) U)
        ((v.red h A).cross (v.red h B) (v.spec h A X) U') =
      (W.η.ob A).codim X * W.charge.gap U U' :=
  gap_of_codim (φ := (v.red h A).cross (v.red h B) (v.spec h A X))
    (fun _ u => a.codim_cross p b u) (fun _ _ => Ob.cross_sup_right ..) u u'

lemma gap_cross' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    W.charge.gap
        ((v.red h B).cross (v.red h A) U (v.spec h A X))
        ((v.red h B).cross (v.red h A) U' (v.spec h A X)) =
      (W.η.ob A).codim X * W.charge.gap U U' :=
  gap_of_codim (φ := (fun U => (v.red h B).cross (v.red h A) U (v.spec h A X)))
    (fun _ u => (a.codim_cross' p b u).trans (mul_comm ..)) (fun _ _ => Ob.cross_sup_left ..) u u'

lemma cross_inf (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    (v.red h A).cross (v.red h B) (v.spec h A X) (U ⊓ U') =
      (v.red h A).cross (v.red h B) (v.spec h A X) U ⊓
      (v.red h A).cross (v.red h B) (v.spec h A X) U' :=
  inf_of_codim (φ := (v.red h A).cross (v.red h B) (v.spec h A X))
    ((v.tor_red p _).mul_right _) (fun _ u => a.codim_cross p b u)
    (fun _ u => Ob.cross_le_full (a.spec_le p) u)
    (fun _ _ h => Ob.cross_mono _ _ le_rfl h)
    (fun _ _ => Ob.cross_sup_right ..) u u'

lemma cross_inf' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    (v.red h B).cross (v.red h A) (U ⊓ U') (v.spec h A X) =
      (v.red h B).cross (v.red h A) U (v.spec h A X) ⊓
      (v.red h B).cross (v.red h A) U' (v.spec h A X) :=
  inf_of_codim (φ := (fun U => (v.red h B).cross (v.red h A) U (v.spec h A X)))
    ((v.tor_red p _).mul_right _) (fun _ u => (a.codim_cross' p b u).trans (mul_comm ..))
    (fun _ u => Ob.cross_le_full u (a.spec_le p))
    (fun _ _ h => Ob.cross_mono _ _ h le_rfl)
    (fun _ _ => Ob.cross_sup_left ..) u u'

private lemma sup_insert_left {L : Type*} [SemilatticeSup L] (x y z : L) :
    x ⊔ (y ⊔ z) = (y ⊔ x) ⊔ (y ⊔ z) := by
  rw [sup_comm y x, sup_assoc x, ← sup_assoc y y, sup_idem]

private lemma sup_insert_right {L : Type*} [SemilatticeSup L] (x y z : L) :
    x ⊔ (z ⊔ y) = (x ⊔ y) ⊔ (z ⊔ y) := by
  rw [sup_comm z y, sup_comm x y]
  exact sup_insert_left x y z

lemma comap_cross (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (d : W.Bundle D)
    {f} (hf : (Arr.On (f) (v.red h B) (v.red h D))) (u : U ≤ (v.red h D).full) :
    ((v.red h A).id * f).comap
      ((v.red h A).cross (v.red h D) (v.spec h A X) U) =
      (v.red h A).cross (v.red h B) (v.spec h A X) (f.comap U) := by
  have src : ((v.red h A).id * f).src = (v.red h A) * (v.red h B) := by
    rw [Arr.src_mul, hf.src, Ob.src_id]
  have hu : f.comap U ≤ (v.red h B).full := hf.src ▸ f.comap_le_full U
  have hi : f.im ≤ (v.red h D).full := hf.tgt ▸ f.im_le_full
  apply eq_of_codim ((v.tor_red p _).mul_right _)
  · rw [← src]
    exact Arr.comap_le_full ..
  · simpa only [hf.src, hf.tgt, Ob.src_id, Ob.tgt_id, Ob.comap_id,
      inf_of_le_left (a.spec_le p)] using
      Arr.cross_le_comap_mul (v.red h A).id f (v.spec h A X) U
  rw [a.codim_cross p b hu,
    show W.charge.codim (v.red h B) (f.comap U) = W.charge.gap f.im U by
      rw [← hf.src, Charge.codim_comap],
    ← src, Charge.codim_comap, Arr.im_mul, Ob.im_id,
    ← a.gap_cross p d hi u, Charge.gap_eq_sup, Charge.gap_eq_sup,
    Ob.cross, Ob.cross]
  congr 2
  exact sup_insert_left ..

lemma comap_cross' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (d : W.Bundle D)
    {f} (hf : (Arr.On (f) (v.red h B) (v.red h D))) (u : U ≤ (v.red h D).full) :
    (f * (v.red h A).id).comap
      ((v.red h D).cross (v.red h A) U (v.spec h A X)) =
      (v.red h B).cross (v.red h A) (f.comap U) (v.spec h A X) := by
  have src : (f * (v.red h A).id).src = (v.red h B) * (v.red h A) := by
    rw [Arr.src_mul, hf.src, Ob.src_id]
  have hu : f.comap U ≤ (v.red h B).full := hf.src ▸ f.comap_le_full U
  have hi : f.im ≤ (v.red h D).full := hf.tgt ▸ f.im_le_full
  apply eq_of_codim ((v.tor_red p _).mul_right _)
  · rw [← src]
    exact Arr.comap_le_full ..
  · simpa only [hf.src, hf.tgt, Ob.src_id, Ob.tgt_id, Ob.comap_id,
      inf_of_le_left (a.spec_le p)] using
      Arr.cross_le_comap_mul f (v.red h A).id U (v.spec h A X)
  rw [a.codim_cross' p b hu, mul_comm,
    show W.charge.codim (v.red h B) (f.comap U) = W.charge.gap f.im U by
      rw [← hf.src, Charge.codim_comap],
    ← src, Charge.codim_comap, Arr.im_mul, Ob.im_id,
    ← a.gap_cross' p d hi u, Charge.gap_eq_sup, Charge.gap_eq_sup,
    Ob.cross, Ob.cross]
  congr 2
  exact sup_insert_right ..

end Dom
end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Local --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} (v : W.Place)

 
def dress (h : ℝ) (A B : W.C.Ob) (Y : W.G.Cut) (U : W.C.Cut) :=
  (v.red h A).cross (v.red h B) U (v.spec h B Y)

theorem dress_mono (h : ℝ) (A B : W.C.Ob) (Y : W.G.Cut) :
    Monotone (v.dress h A B Y) :=
  fun _ _ h => Ob.cross_mono _ _ h le_rfl

theorem dress_sup (h : ℝ) (A B : W.C.Ob) (Y : W.G.Cut) (U V : W.C.Cut) :
    v.dress h A B Y (U ⊔ V) = v.dress h A B Y U ⊔ v.dress h A B Y V :=
  Ob.cross_sup_left ..

variable [W.Strict]

theorem down_mul_down (h k : ℝ) (A B : W.C.Ob) :
    v.down h k A * v.down h k B = v.down h k (A * B) := by
  rw [down, down, down, reduce_mul_reduce, red_mul_red]

namespace Dom

variable {v} {A B : W.C.Ob} {h k : ℝ} {X Y : W.G.Cut} {U V : W.C.Cut}

theorem cyl (hx : v.Dom A X) (hy : v.Dom B Y) :
    v.Dom (A * B) (W.cyl A B X Y) :=
  hx.cross hy

theorem dress_le (hy : v.Dom B Y) (p : 0 ≤ h) (hu : U ≤ (v.red h A).full) :
    v.dress h A B Y U ≤ (v.red h (A * B)).full := by
  rw [← red_mul_red]
  exact Ob.cross_le_full hu (hy.spec_le p)

theorem down_dress (hy : v.Dom B Y) (p : 0 ≤ k) (le : k ≤ h)
    (hu : U ≤ (v.red h A).full) :
    (v.down h k (A * B)).map (v.dress h A B Y U) =
      v.dress k A B Y ((v.down h k A).map U) := by
  have t := (v.epi_down h k A).map_mul_cross (v.epi_down h k B)
    (by rwa [src_down] : U ≤ _)
    (by rw [src_down]; exact hy.spec_le (p.trans le) : v.spec h B Y ≤ _)
  rw [src_down, src_down, v.tgt_down p le, v.tgt_down p le,
      down_mul_down, hy.down_spec p le] at t
  exact t

theorem eval_dress (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (ℓ : W.C.LocLen) (hl : ℓ.Local (v.red h (A * B)).full)
    (hf : ∀ S ≤ (v.red h A).full, ℓ (S * (v.red h B).full) = ℓ S * W.r B)
    (hs : ∀ S ≤ (v.red h A).full, ℓ (S * v.spec h B Y) = ℓ S * len Y)
    (hu : U ≤ (v.red h A).full) :
    ℓ (v.dress h A B Y U) =
      ℓ U * (W.r B - len Y) + ℓ (v.red h A).full * len Y := by
  have hlocal := hl.of_le (hy.dress_le p hu)
  unfold dress Ob.cross at hlocal ⊢
  obtain ⟨h1, h2⟩ := ℓ.local_sup_iff.mp hlocal
  rw [eq_sub_of_add_eq' (ℓ.val h1 h2), hy.exchange' p a hu,
      hf _ hu, hs _ le_rfl, hs _ hu]
  ring

theorem charge_dress (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.red h A).full) :
    W.charge (v.dress h A B Y U) =
      W.charge U * (W.r B - len Y) + W.charge (v.red h A).full * len Y :=
  hy.eval_dress p a W.charge.loc
    (Charge.loc_local.mpr (v.tor_red p _).strict)
    (by
      intro S hs
      rw [← v.spec_full p hy.bundle]
      exact (hy.bundle.dom_full v).charge_mul' p a hs)
    (fun _ hs => hy.charge_mul' p a hs) hu

theorem dress_inf (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.red h A).full) (hv : V ≤ (v.red h A).full) :
    v.dress h A B Y (U ⊓ V) = v.dress h A B Y U ⊓ v.dress h A B Y V :=
  hy.cross_inf' p a hu hv

theorem gap_dress (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.red h A).full) (hv : V ≤ (v.red h A).full) :
    W.charge.gap (v.dress h A B Y U) (v.dress h A B Y V) =
      W.charge.gap U V * (W.r B - len Y) :=
  (hy.gap_cross' p a hu hv).trans (mul_comm ..)

theorem dress_spec (hx : v.Dom A X) (p : 0 ≤ h) (hy : v.Dom B Y) :
    v.dress h A B Y (v.spec h A X) =
      v.spec h (A * B) (W.cyl A B X Y) :=
  (hx.spec_cross p hy).symm

theorem spec_cyl (hx : v.Dom A X) (p : 0 ≤ h) (hy : v.Dom B Y) :
    v.spec h (A * B) (W.cyl A B X Y) =
      (v.red h A).cross (v.red h B) (v.spec h A X) (v.spec h B Y) :=
  (hx.dress_spec p hy).symm

end Dom

end Conjectures.Bsd.SeedC03.Coh.Place

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Loc.Coprime --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob Cut

variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B : W.C.Ob} {U : W.C.Cut} {h k : ℝ}

namespace Coprime

theorem symm (c : v.Coprime w) : w.Coprime v := by
  intro _ _ p q
  rw [sup_comm, c q p]

theorem sup_mul (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (U : W.C.Cut) :
    v.power h 1 * U ⊔ w.power k 1 * U = U := by
  rw [← sup_mul_cut, c p q, full_one, one_mul]

theorem sup (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (A : W.C.Ob) :
    v.power h A ⊔ w.power k A = A.full := by
  rw [← power_one_mul, ← power_one_mul w, c.sup_mul p q]

theorem crt (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (u : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  rw [ker_reduce, ker_reduce, ← power_one_mul, ← power_one_mul w]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((c.sup_mul p q U).symm.trans_le ?_)
  exact sup_le_sup
    (le_inf (v.power_one_mul_le ..) (mul_le_mul_right u _))
    (le_inf (w.power_one_mul_le ..) (mul_le_mul_right u _))

theorem eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local A) : A = 0 := by
  obtain ⟨h, a⟩ := a
  obtain ⟨k, b⟩ := b
  rw [← full_eq_bot, ← c.sup a.nonneg b.nonneg, a.power, b.power, sup_idem]

theorem iso_incoming (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) :
    (v.incoming h A).Iso := by
  apply W.iso_of_epi (v.incoming_on h A)
  · obtain ⟨k, b⟩ := a
    rw [Epi, tgt_incoming, ← c.sup p b.nonneg, b.power, sup_bot_eq]
    rfl
  · rw [v.eta_incoming p]; exact Ob.mono_id _
  · rw [d_shift, a.tor.r_eq, mul_zero, add_zero]

theorem iso_step (c : v.Coprime w) (le : h ≤ k) (a : w.Local A) :
    (v.step h k A).Iso := by
  rw [step_eq_incoming]
  exact c.iso_incoming (sub_nonneg.mpr le) (a.shift _ _)

theorem iso_outgoing (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) :
    (v.outgoing h A).Iso := by
  rw [outgoing_eq]; exact c.iso_step p a

theorem iso_redArr_step (c : v.Coprime w) (p : 0 ≤ h) {s t} (le : s ≤ t) (A) :
    (v.redArr h (w.step s t A)).Iso := by
  rw [redArr_step]
  exact c.symm.iso_step le (v.local_red p A)

theorem mul_eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local B) : A * B = 0 :=
  c.eq_zero (a.mul_right B) (b.mul_left A)

theorem red_eq_zero (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) : v.red h A = 0 :=
  c.eq_zero (v.local_red p A) (a.mul_left _)

theorem ne (c : v.Coprime w) : v ≠ w := by
  rintro rfl
  have a := v.local_red (show (0:ℝ) ≤ 1 by norm_num) 1
  have d := v.d_red (h := 1) (by norm_num) W.bundle_one
  rw [c.eq_zero a a, W.d_zero, W.r_one, mul_one, mul_one] at d
  exact v.pos.ne d

end Coprime

theorem coprime_of_disjoint (d : ∀ A, v.Local A → w.Local A → A = 0) : v.Coprime w := by
  intro h k p q
  let U := v.power h 1 ⊔ w.power k 1
  let X : W.C.Ob := 1
  have u : U ≤ X.full := sup_le (v.power_le ..) (w.power_le ..)
  have vz := ((v.killed_quot_iff p u).mpr le_sup_left).isLocal
  have wz := ((w.killed_quot_iff q u).mpr le_sup_right).isLocal
  exact (quot_eq_zero u).mp (d _ vz wz)

private theorem sup_full_any (p : 0 < h) (u : U ≤ (1 : W.C.Ob).full)
    (e : v.power h 1 ⊔ U = (1 : W.C.Ob).full) (q : 0 ≤ k) :
    v.power k 1 ⊔ U = (1 : W.C.Ob).full := by
  have en (n : ℕ) : v.power (n * h) 1 ⊔ U = (1 : W.C.Ob).full := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, power_zero, sup_of_le_left u]
    | succ n ih =>
      apply le_antisymm (sup_le (v.power_le ..) u)
      rw [Nat.cast_succ, add_mul, one_mul, v.power_add (by positivity) p.le]
      refine ih.symm.trans_le ?_
      refine sup_le ?_ le_sup_right
      calc
        v.power (n * h) 1 = v.power (n * h) 1 * (v.power h 1 ⊔ U) := by rw [e, full_one, mul_one]
        _ ≤ _ := by
          rw [mul_sup_cut]
          exact sup_le_sup le_rfl (v.power_one_mul_le ..)
  obtain ⟨n, hn⟩ := exists_nat_gt (k/h)
  exact le_antisymm (sup_le (v.power_le ..) u)
    ((en n).symm.trans_le (sup_le_sup (v.power_anti q ((div_lt_iff₀ p).mp hn).le _) le_rfl))

theorem coprime_of_pos (p : 0 < h) (q : 0 < k)
    (e : v.power h 1 ⊔ w.power k 1 = (1 : W.C.Ob).full) : v.Coprime w := by
  intro h' k' p' q'
  refine sup_full_any p (w.power_le ..) ?_ p'
  rw [sup_comm]
  exact sup_full_any q (v.power_le ..) ((sup_comm ..).trans e) q'

end Conjectures.Bsd.SeedC03.Coh.Place

end
