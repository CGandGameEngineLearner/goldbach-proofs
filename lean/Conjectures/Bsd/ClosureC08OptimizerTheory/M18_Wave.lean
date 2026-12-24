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
import Conjectures.Bsd.ClosureC08OptimizerTheory.M16_Wave
import Conjectures.Bsd.ClosureC08OptimizerTheory.M17_Wave

/-!
Auto-ported bundle `M18_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]

 
def pullCharge (q : D.Charge) : C.Charge :=
  Charge.ofFiber (fun _ U => q (F.cut U))
    (fun _ U V hu hv => by rw [F.cut_infT hu hv, F.cut_sup]; exact q.val ..)
    (fun f U hu => by
      rw [F.cut_mapT hu, F.cut_infT hu f.ker_le_full, F.cut_kerT]
      exact q.map _ (by simpa using F.cut_le_fullT hu))

theorem pullCharge_apply (q : D.Charge) {A : C.Ob} {U} (h : U ≤ A.full) :
    F.pullCharge q U = q (F.cut U) :=
  Charge.ofFiber_eval h

theorem pullCharge_preserves (q : D.Charge) : F.Preserves (F.pullCharge q) q :=
  fun _ _ _ h => (F.pullCharge_apply q h).symm

@[simp] theorem obj_pullCharge (q : D.Charge) (A : C.Ob) :
    (F.pullCharge q).obj A = q.obj (F.ob A) := by
  rw [Charge.obj, Charge.obj, F.pullCharge_apply q le_rfl, F.cut_fullT]

variable [D.Length]

def pullLength : C.Length :=
  ⟨F.pullCharge (Length.charge D), Charge.mono_of_fiber _ fun _ _ _ hu hv => by
    rw [F.pullCharge_apply _ (hu.trans hv), F.pullCharge_apply _ hv]
    exact Length.mono (F.cut_mono hu)⟩

theorem pullLength_lengthPreserving :
    letI := F.pullLength
    F.LengthPreserving :=
  let := F.pullLength
  ⟨fun h k => F.pullCharge_preserves _ h k⟩

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut} {t : ℝ}

private def rankQ : W.C.Charge := W.η.pullCharge (Length.charge W.G)

private def scoreQ (t : ℝ) : W.C.Charge where
  eval U := W.charge U - t * rankQ W U
  zero := by rw [W.charge.zero, rankQ, W.η.pullCharge_apply (A := 0) _ bot_le, W.η.cut_bot, show (Length.charge W.G).eval ⊥ = 0 from (Length.charge W.G).zero, mul_zero, sub_self]
  val U V := by rw [sub_add_sub_comm, sub_add_sub_comm (W.charge U), ← mul_add,
    W.charge.val, (rankQ W).val, mul_add]
  map f _ h := by rw [sub_add_sub_comm, ← mul_add, W.charge.map _ h, (rankQ W).map _ h]

private theorem score_eq (t : ℝ) (hu : U ≤ A.full) :
    scoreQ W t U = W.charge U - t * len (W.η.cut U) := by
  change _ - t * rankQ W U = _
  rw [rankQ, W.η.pullCharge_apply _ hu]
  rfl

private theorem obj_score (t : ℝ) (A) :
    (scoreQ W t).obj A = W.d A - t * W.r A := by
  rw [Charge.obj, score_eq _ _ le_rfl, W.η.cut_fullT]
  rfl

theorem semi_iff_charge :
    W.Semi A t ↔ W.d A = t * W.r A ∧
      ∀ ⦃U⦄, U ≤ A.full → W.charge U ≤ t * len (W.η.cut U) := by
  refine ⟨fun h => ⟨h.eq, fun U hu => (W.charge_le_deg hu rfl).trans (h.le ?_)⟩, ?_⟩
  · exact ⟨⟨h.bundle, W.η.cut_le_fullT hu⟩, U, hu, rfl⟩
  · rintro ⟨e, k⟩
    refine ⟨(W.bundle_iff A).mpr ?_, e, ?_⟩
    · intro U hu u
      have z := k hu
      rw [u, Cut.len_bot, mul_zero] at z
      by_contra hne
      exact z.not_gt (W.charge_pos hu u hne)
    · intro X hx
      simpa [deg, hx.eta_sat] using k hx.sat_le

private theorem semi_iff_balanced : W.Semi A t ↔ (scoreQ W t).Balanced A := by
  rw [semi_iff_charge]
  refine ⟨fun ⟨e,k⟩ => ⟨by rw [obj_score, e, sub_self], fun hu => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [score_eq _ _ hu]
    exact sub_nonpos.mpr (k hu)
  · have p := h.obj
    rwa [obj_score, sub_eq_zero] at p
  · intro U hu
    have p := h.le hu
    rwa [score_eq _ _ hu, sub_nonpos] at p

instance wide_semi (t : ℝ) : Wide (fun A => W.Semi A t) := by
  have e : (fun A => W.Semi A t) = (scoreQ W t).Balanced :=
    funext fun _ => propext (semi_iff_balanced W)
  rw [e]
  infer_instance

instance wide_neutral : Wide W.Neutral := W.wide_semi 0

theorem semi_zero (t : ℝ) : W.Semi 0 t := (W.wide_semi t).zero

theorem neutral_zero : W.Neutral 0 := W.semi_zero 0

variable {W} {f g : W.C.Arr}

theorem Semi.of_iso (h : W.Semi A t) (hf : (Arr.On (f) (A) (B))) (i : f.Iso) : W.Semi B t := by
  rw [semi_iff_balanced, ← hf.src] at h
  rw [semi_iff_balanced, ← hf.tgt]
  exact h.iso i

theorem Semi.shortExact (h : W.Semi f.src t) (k : W.Semi g.tgt t)
    (s : ShortExact f g) : W.Semi f.tgt t := by
  rw [semi_iff_balanced] at *
  exact h.ses k s

theorem Semi.plus (h : W.Semi A t) (k : W.Semi B t) : W.Semi ((HasPlus.plus (A) (B))) t :=
  (W.wide_semi t).plus h k

theorem Semi.le_charge (h : W.Semi A t) (hu : U ≤ A.full) :
    W.charge U ≤ t * len (W.η.cut U) :=
  ((W.semi_iff_charge).mp h).2 hu

theorem Semi.sub_iff (h : W.Semi A t) (hu : U ≤ A.full) :
    W.Semi (A.sub U) t ↔ W.charge U = t * len (W.η.cut U) := by
  rw [semi_iff_balanced] at h ⊢
  rw [h.sub_iff hu, score_eq _ _ hu, sub_eq_zero]

theorem Semi.quot_iff (h : W.Semi A t) (hu : U ≤ A.full) :
    W.Semi (A.quot U) t ↔ W.charge U = t * len (W.η.cut U) := by
  rw [semi_iff_balanced] at h ⊢
  rw [h.quot_iff hu, score_eq _ _ hu, sub_eq_zero]

theorem Semi.pre_iff (h : W.Semi A t) (hx : W.Reg A X) :
    W.Semi (W.pre A X) t ↔ W.deg A X = t * len X := by
  rw [pre, h.sub_iff hx.sat_le, deg, hx.eta_sat]

theorem Semi.post_iff (h : W.Semi A t) (hx : W.Reg A X) :
    W.Semi (W.post A X) t ↔ W.deg A X = t * len X := by
  rw [post, h.quot_iff hx.sat_le, deg, hx.eta_sat]

namespace Neutral

theorem of_iso (h : W.Neutral A) (hf : (Arr.On (f) (A) (B))) (i : f.Iso) : W.Neutral B :=
  h.semi.of_iso hf i

theorem plus (h : W.Neutral A) (k : W.Neutral B) : W.Neutral ((HasPlus.plus (A) (B))) :=
  h.semi.plus k.semi

theorem charge_nonpos (h : W.Neutral A) (hu : U ≤ A.full) :
    W.charge U ≤ 0 := by simpa using h.semi.le_charge hu

theorem sub_iff (h : W.Neutral A) (hu : U ≤ A.full) :
    W.Neutral (A.sub U) ↔ W.charge U = 0 := by
  rw [Neutral, h.semi.sub_iff hu, zero_mul]

theorem quot_iff (h : W.Neutral A) (hu : U ≤ A.full) :
    W.Neutral (A.quot U) ↔ W.charge U = 0 := by
  rw [Neutral, h.semi.quot_iff hu, zero_mul]

lemma clear_iff (h : W.Neutral A) : W.Clear A X ↔ W.Reg A X ∧ W.deg A X = 0 :=
  ⟨fun x => ⟨x.reg, x.eq⟩, fun x => ⟨x.1, h, x.2⟩⟩

theorem pre_iff (h : W.Neutral A) (hx : W.Reg A X) :
    W.Neutral (W.pre A X) ↔ W.Clear A X := by
  rw [Neutral, h.semi.pre_iff hx, zero_mul, h.clear_iff, and_iff_right hx]

theorem post_iff (h : W.Neutral A) (hx : W.Reg A X) :
    W.Neutral (W.post A X) ↔ W.Clear A X := by
  rw [Neutral, h.semi.post_iff hx, zero_mul, h.clear_iff, and_iff_right hx]

end Neutral

theorem Clear.neutral_pre (h : W.Clear A X) : W.Neutral (W.pre A X) :=
  (h.neutral.pre_iff h.reg).mpr h

theorem Clear.neutral_post (h : W.Clear A X) : W.Neutral (W.post A X) :=
  (h.neutral.post_iff h.reg).mpr h

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Action.Measured --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

 
def Length.multiple (C : Sheet) [C.Length] (c : ℝ) : C.Charge where
  eval x := len x * c
  zero := by rw [Cut.len_bot, zero_mul]
  val x y := by rw [← add_mul, ← add_mul, len_val]
  map f x h := by
    have h' := (Length.charge C).map f h
    exact (add_mul _ _ _).symm.trans (congrArg (· * c) h')

namespace Map
variable {C D : Sheet} [C.Length]

 
def Measured (F : C.Map D) [F.PP] (q : D.Charge) (c : ℝ) : Prop :=
  F.Preserves (Length.multiple C c) q

namespace Measured
variable {F : C.Map D} [F.PP] {q : D.Charge} {c : ℝ} (h : F.Measured q c)

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ X, F.Dom X → q.obj (F.ob X) = X.rk * c) :
    F.Measured q c := Preserves.of_obj h

include h

theorem obj {X} (d : F.Dom X) : q.obj (F.ob X) = X.rk * c :=
  Preserves.obj h d

theorem arr {f : C.Arr} (d : F.Dom f.src) (e : F.Dom f.tgt) :
    q.arr (F.arr f) = len f * c :=
  Preserves.arr h d e

theorem cut {X U} (d : F.Dom X) (u : U ≤ X.full) :
    q (F.cut U) = len U * c := h d u

theorem gap {X U V} (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    q.gap (F.cut U) (F.cut V) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap U V * c :=
  (Preserves.gap h d u v).trans (sub_mul _ _ _).symm

theorem d1 {X U V} (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    q.d1 (F.cut U) (F.cut V) = dist U V * c := by
  rw [Charge.d1, h.gap d u v, h.gap d v u, ← add_mul, Cut.dist_eq, d1_eq]

theorem reflects [C.Ranked] (hc : c ≠ 0) : F.Reflects where
  le_of d U V u v e := by
    have : Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap U V * c = 0 := by
      rw [← h.gap d u v, Charge.gap, inf_of_le_left e, sub_self]
    exact le_of_gap ((mul_eq_zero.mp this).resolve_right hc).le

omit h

theorem lp [D.Length] (h : F.Measured (Length.charge D) 1) : F.LengthPreserving where
  len_cut d u := (h.cut d u).trans (mul_one _)

end Measured
end Map
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlag --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C D : Sheet} [C.Length] [D.Length] {X : C.Ob} {Y : D.Ob}
variable {M : C.Map D} [M.PP] {c : ℝ}

 
structure ScaleLen (M : C.Map D) [M.PP] (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  len_cut {X U} : M.Dom X → U ≤ X.full → len (M.cut U) = c * len U

theorem scaleLen_one (M : C.Map D) [M.PP] [M.LengthPreserving] : M.ScaleLen 1 where
  nonneg := zero_le_one
  len_cut d u := (M.len_cut d u).trans (one_mul _).symm

theorem Measured.scaleLen (h : M.Measured (Length.charge D) c) (hc : 0 ≤ c) :
    M.ScaleLen c :=
  ⟨hc, fun d u => (h.cut d u).trans (mul_comm ..)⟩

namespace ScaleLen
variable (h : M.ScaleLen c)
include h

theorem measured : M.Measured (Length.charge D) c :=
  fun _ _ d u => (h.len_cut d u).trans (mul_comm ..)

theorem rk_ob (d : M.Dom X) : (M.ob X).rk = c * X.rk :=
  (h.measured.obj d).trans (mul_comm ..)

theorem len_arr {f : C.Arr} (d : M.Dom f.src) (e : M.Dom f.tgt) :
    len (M.arr f) = c * len f :=
  (h.measured.arr d e).trans (mul_comm ..)

theorem gap_cut {U V} (d : M.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (M.cut U) (M.cut V) = c * gap U V :=
  (h.measured.gap d u v).trans (mul_comm ..)

theorem len_link (l : M.Link) {U} (u : U ≤ l.src.full) :
    len (l.cut U) = c * len U :=
  (Preserves.link h.measured l u).trans (mul_comm ..)

theorem rk_tgt (l : M.Link) : l.tgt.rk = c * l.src.rk :=
  (Preserves.link_obj h.measured l).trans (mul_comm ..)

theorem len_link_arr (l m : M.Link) {f : C.Arr} (hf : (Arr.On (f) (l.src) (m.src))) :
    len (l.arr m f) = c * len f :=
  (Preserves.link_arr h.measured l m hf).trans (mul_comm ..)

theorem gap_link (l : M.Link) {U} (u : U ≤ l.src.full) (V) :
    gap (l.cut U) (l.cut V) = c * gap U V := by
  rw [gap_eq, gap_eq, ← l.cut_inf, h.len_link l u,
    h.len_link l (inf_le_left.trans u), mul_sub]

end ScaleLen

variable [C.Complete] [D.Complete]

 
def Link.flagTo (l : M.Link) (Y : D.Ob) (x : X.Flag) : Y.Flag :=
  Y.ofCuts fun t => l.cut (x.atCut t)

namespace ScaleLen
variable (h : M.ScaleLen c)
include h

theorem via_flag (d : M.Dom X) : ViaEmbed c M.cut (M.flag X) where
  nonneg := h.nonneg
  bot := M.cut_bot
  top := M.cut_full d
  gap_f a b := (h.gap_cut d a b).le
  eq _ := rfl
  len_f := h.len_cut d
  inf_f := M.cut_inf d

theorem via_link (l : M.Link) : ViaEmbed c l.cut l.flag where
  nonneg := h.nonneg
  bot := l.cut_bot
  top := l.cut_full
  gap_f a _ := (h.gap_link l a _).le
  eq _ := rfl
  len_f := h.len_link l
  inf_f _ _ := l.cut_inf ..

theorem via_flagTo {l : M.Link} (s : l.src = X) (t : l.tgt = Y) :
    ViaEmbed c l.cut (l.flagTo Y : X.Flag → Y.Flag) := by
  subst X Y
  exact h.via_link l

end ScaleLen

variable [M.LengthPreserving]

theorem via_flag (d : M.Dom X) : ViaEmbed 1 M.cut (M.flag X) := M.scaleLen_one.via_flag d

theorem Link.via_flag (l : M.Link) : ViaEmbed 1 l.cut l.flag := M.scaleLen_one.via_link l

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlagEq --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
variable (M : C.Map D) [M.PP] {X : C.Ob}

theorem link_flagTo (d : M.Dom X) (x : X.Flag) :
    (M.link X).flagTo (M.ob X) x = M.flag X x :=
  congrArg (M.ob X).ofCuts (funext fun t => M.link_cut d (x.atCut_le t))

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
variable (X Y : C.Ob)

theorem scale_tensorRight [Y.FlatCylinder] : Y.tensorRight.ScaleLen Y.rk where
  nonneg := Y.rk_nonneg
  len_cut _ u := (Cut.len_mul u le_rfl).trans (mul_comm ..)

theorem scale_tensorLeft [X.FlatCylinder] : X.tensorLeft.ScaleLen X.rk where
  nonneg := X.rk_nonneg
  len_cut _ u := Cut.len_mul le_rfl u

variable [C.Complete]

theorem via_lFlag : ViaEmbed Y.rk (· * Y.full) (X.lFlag Y) := by
  let : C.FlatRects := ProductLength.flatRects
  exact Y.scale_tensorRight.via_flag (X := X) trivial

theorem via_rFlag : ViaEmbed X.rk (X.full * ·) (X.rFlag Y) := by
  let : C.FlatRects := ProductLength.flatRects
  exact X.scale_tensorLeft.via_flag (X := Y) trivial

theorem atCut_lFlag (x : X.Flag) (t : ℝ) :
    (X.lFlag Y x).atCut t = x.atCut t * Y.full := (X.via_lFlag Y).cut ..

theorem atCut_rFlag (y : Y.Flag) (t : ℝ) :
    (X.rFlag Y y).atCut t = X.full * y.atCut t := (X.via_rFlag Y).cut ..

@[simp] theorem tensorFlag_zero (x : X.Flag) :
    X.tensorFlag Y x 0 = X.lFlag Y x := by
  rw [tensorFlag, (X.via_rFlag Y).map_zero, cadd_zero]

@[simp] theorem zero_tensorFlag (y : Y.Flag) :
    X.tensorFlag Y 0 y = X.rFlag Y y := by
  rw [tensorFlag, (X.via_lFlag Y).map_zero, zero_cadd]

omit [C.ProductLength] in
theorem link_tensorRight_flagTo [Y.FlatCylinder] (x : X.Flag) :
    (Y.tensorRight.link X).flagTo (X * Y) x = X.lFlag Y x :=
  Y.tensorRight.link_flagTo trivial x

omit [C.ProductLength] in
theorem link_tensorLeft_flagTo [X.FlatCylinder] (y : Y.Flag) :
    (X.tensorLeft.link Y).flagTo (X * Y) y = X.rFlag Y y :=
  X.tensorLeft.link_flagTo trivial y

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
variable (X Y : C.Ob)

 
def rectCut (U : Set.Iic X.full) (V : Set.Iic Y.full) : Set.Iic (X * Y).full :=
  ⟨U.1 * V.1, Cut.mul_le_full U.2 V.2⟩

theorem lFlag_eq_push : X.lFlag Y = pushF (X.rectCut Y · ⊤) :=
  (X.via_lFlag Y).function_eq

theorem rFlag_eq_push : X.rFlag Y = pushF (X.rectCut Y ⊤) :=
  (X.via_rFlag Y).function_eq

theorem tensorFlag_eq : X.tensorFlag Y = rectF (X.rectCut Y) := by
  funext x y
  rw [tensorFlag, rectF, lFlag_eq_push, rFlag_eq_push]

theorem tensorFlag_shift (x : X.Flag) (y : Y.Flag) (a b : ℝ) :
    X.tensorFlag Y (shift x a) (shift y b) = shift (X.tensorFlag Y x y) (a + b) := by
  rw [tensorFlag, (X.via_lFlag Y).map_shift, (X.via_rFlag Y).map_shift, cadd_shift, tensorFlag]

theorem tensorFlag_mono {x x' : X.Flag} {y y' : Y.Flag} (h : x ≤ x') (k : y ≤ y') :
    X.tensorFlag Y x y ≤ X.tensorFlag Y x' y' :=
  cadd_mono ((X.via_lFlag Y).map_mono h) ((X.via_rFlag Y).map_mono k)

theorem continuous_tensorFlag : Continuous (Function.uncurry (X.tensorFlag Y)) :=
  Continuous.cadd ((X.via_lFlag Y).continuous_map.comp continuous_fst)
    ((X.via_rFlag Y).continuous_map.comp continuous_snd)

variable [C.PureRects]

theorem isRect : IsRect (X.rectCut Y) where
  top := Subtype.ext (full_mul ..).symm
  inf u v x y := Subtype.ext (Cut.mul_inf_mul_cut u.2 v.2 x.2 y.2).symm
  len u v := Cut.len_mul u.2 v.2

theorem pair_cylinders (x : X.Flag) (y : Y.Flag) :
    pair (X.lFlag Y x) (X.rFlag Y y) = len x * len y := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).pair_push_push ..

theorem rotates_left (x x' : X.Flag) (y : Y.Flag) :
    Rotates (X.lFlag Y x) (X.lFlag Y x') (X.rFlag Y y) := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).rotates_left ..

theorem rotates_right (y y' : Y.Flag) (x : X.Flag) :
    Rotates (X.rFlag Y y) (X.rFlag Y y') (X.lFlag Y x) := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).rotates_right ..

theorem rotates_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    Rotates (X.tensorFlag Y x y) (X.lFlag Y x') (X.rFlag Y y') := by
  simp only [lFlag_eq_push, rFlag_eq_push, tensorFlag_eq]
  exact (X.isRect Y).rotates_rectF ..

theorem tensorFlag_cadd (x x' : X.Flag) (y y' : Y.Flag) :
    X.tensorFlag Y (cadd x x') (cadd y y') =
      cadd (X.tensorFlag Y x y) (X.tensorFlag Y x' y') := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).rectF_cadd ..

theorem pair_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    pair (X.tensorFlag Y x y) (X.tensorFlag Y x' y') =
      Y.rk * pair x x' + X.rk * pair y y' + len x * len y' + len x' * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).pair_rectF ..

theorem len_tensorFlag (x : X.Flag) (y : Y.Flag) :
    len (X.tensorFlag Y x y) = Y.rk * len x + X.rk * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).len_rectF ..

theorem dil_tensorFlag (t : ℝ) (x : X.Flag) (y : Y.Flag) :
    dil t (X.tensorFlag Y x y) = X.tensorFlag Y (dil t x) (dil t y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dil_rectF ..

theorem chord_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) (t : unitInterval) :
    chord (X.tensorFlag Y x y) (X.tensorFlag Y x' y') t =
      X.tensorFlag Y (chord x x' t) (chord y y' t) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).chord_rectF ..

theorem size_tensorFlag_sq (x : X.Flag) (y : Y.Flag) :
    size (X.tensorFlag Y x y) ^ 2 =
      Y.rk * size x ^ 2 + X.rk * size y ^ 2 + 2 * (len x * len y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).size_rectF_sq ..

theorem dist_tensorFlag_sq (x x' : X.Flag) (y y' : Y.Flag) :
    dist (X.tensorFlag Y x y) (X.tensorFlag Y x' y') ^ 2 =
      Y.rk * dist x x' ^ 2 + X.rk * dist y y' ^ 2 +
        2 * ((len x - len x') * (len y - len y')) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dist_rectF_sq ..

theorem displ_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    displ (X.tensorFlag Y x y) (X.tensorFlag Y x' y') = (displ x x').conv (displ y y') := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).displ_rectF ..

theorem marginal_tensorFlag (x : X.Flag) (y : Y.Flag) :
    displ 0 (X.tensorFlag Y x y) = (displ 0 x).conv (displ 0 y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).marginal_rectF ..

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltCompat --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Ob}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Bundle

theorem fullOn' (ha : W.Bundle A) (he : W.η.ob A = X) : (W.D A).FullOn X.full :=
  he ▸ ha.fullOn

theorem continuous_slope_tilt (ha : W.Bundle A) (he : W.η.ob A = X) :
    Continuous (fun x : ι → X.Flag => ((W.D A).tilt x).slope) :=
  (ha.fullOn' he).continuous_slope_tilt

end Bundle

namespace TiltCompat

theorem mul' [W.TiltCompat]
    (ha : W.Bundle A) (hb : W.Bundle B) (he : W.η.ob A = X) (hf : W.η.ob B = Y)
    (x : ι → X.Flag) (y : ι → Y.Flag) :
    ((W.D (A * B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  subst X Y
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.tilt_equiv _ _ e, ← Deg.tilt_equiv _ x e, ← Deg.tilt_equiv _ y e]
  exact mul ha hb (x ∘ e) (y ∘ e)

section Cylinder
variable [W.TiltCompat] (ha : W.Bundle A) (hb : W.Bundle B)
    (he : W.η.ob A = X) (hf : W.η.ob B = Y)
include ha hb he hf

theorem left (x : ι → X.Flag) :
    ((W.D (A * B)).tilt (fun i => X.lFlag Y (x i))).slope =
      ((W.D A).tilt x).slope * W.slope B := by
  simpa only [Ob.tensorFlag_zero, Deg.tilt_zero, slope] using mul' ha hb he hf x (fun _ => 0)

theorem right (y : ι → Y.Flag) :
    ((W.D (A * B)).tilt (fun i => X.rFlag Y (y i))).slope =
      W.slope A * ((W.D B).tilt y).slope := by
  simpa only [Ob.zero_tensorFlag, Deg.tilt_zero, slope] using mul' ha hb he hf (fun _ => 0) y

theorem mixed (x : ι → X.Flag) (y : κ → Y.Flag) :
    ((W.D (A * B)).tilt (Sum.elim
      (fun i => X.lFlag Y (x i))
      (fun j => X.rFlag Y (y j)))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  have h := mul' ha hb he hf (Sum.elim x (fun _ => 0)) (Sum.elim (fun _ => 0) y)
  simp only [Deg.tilt_sum, Deg.tilt_zero] at h
  refine Eq.trans ?_ h
  congr 2
  funext i
  cases i <;> simp

end Cylinder

omit [Fintype ι] in
private theorem mul_ext
    {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    {t : P → Q → R} (ct : Continuous (Function.uncurry t))
    {s : Set P} {u : Set Q} (ds : ∀ x, x ∈ closure s) (du : ∀ x, x ∈ closure u)
    {f : (ι → P) → SLaw} {g : (ι → Q) → SLaw} {k : (ι → R) → SLaw}
    (cf : Continuous f) (cg : Continuous g) (ck : Continuous k)
    (h : ∀ x y, (∀ i, x i ∈ s) → (∀ i, y i ∈ u) →
      k (fun i => t (x i) (y i)) = f x * g y) (x y) :
    k (fun i => t (x i) (y i)) = f x * g y := by
  have cl : Continuous (fun z : (ι → P) × (ι → Q) => k (fun i => t (z.1 i) (z.2 i))) := by
    refine ck.comp' (continuous_pi fun i => ?_)
    exact ct.comp₂ ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  refine congrFun (Continuous.ext_on
    ((dense_pi Set.univ (fun _ _ => ds)).prod (dense_pi Set.univ (fun _ _ => du)))
    cl ((cf.comp' continuous_fst).mul (cg.comp' continuous_snd)) ?_) (x,y)
  exact fun _ hz => h _ _ (fun i => hz.1 i trivial) (fun i => hz.2 i trivial)

variable [W.Strict]

theorem of_dense (S : (A : W.C.Ob) → Set (W.η.ob A).Flag)
    (hd : ∀ ⦃A⦄, W.Bundle A → ∀ x, x ∈ closure (S A))
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, x i ∈ S A) → (∀ i, y i ∈ S B) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat where
  mul {A B} ha hb {_} :=
    mul_ext (Ob.continuous_tensorFlag _ _) (hd ha) (hd hb)
      (ha.continuous_slope_tilt rfl) (hb.continuous_slope_tilt rfl)
      ((ha.mul hb).continuous_slope_tilt (W.η.ob_mulT A B)) (h ha hb)

theorem of_simple
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, Simple (x i)) → (∀ i, Simple (y i)) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat :=
  of_dense _ (fun _ _ => dense_simple) h

end TiltCompat
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltPenalty --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete] {ι κ : Type*}

namespace Pens
variable (p : Pens ι C.Cut)

 
def asFlags (U : C.Cut) (i : ι) : U.Flag :=
  shift (dil (p.w i) (indic (U.bound (p.tgt i)))) (-p.w i)

lemma asFlags_append (q : Pens κ C.Cut) (U : C.Cut) :
    (p.append q).asFlags U = Sum.elim (p.asFlags U) (q.asFlags U) := by
  ext i; cases i <;> rfl

lemma simple_asFlags (U : C.Cut) (i : ι) : Simple (p.asFlags U i) :=
  ((simple_ind _).dil _).shift _

lemma asFlags_map {D : Sheet} [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}
    {c : ℝ} {f : C.Cut → D.Cut} {g : U.Flag → V.Flag} (via : Via c f g)
    (le : ∀ i, p.tgt i ≤ U) :
    (p.map f).asFlags V = fun i => g (p.asFlags U i) := by
  funext i
  have eq : f (U.bound (p.tgt i)) = (V.bound ((p.map f).tgt i) : D.Cut) := by
    change f (_ ⊓ U) = f (p.tgt i) ⊓ V
    rw [inf_eq_left.mpr (le i), inf_eq_left.mpr (via.le (le i))]
  simp only [asFlags, via.map_shift, via.map_dil, via.map_indic eq]
  rfl

variable {p}

lemma Nonneg.pair_asFlags (h : p.Nonneg) {U : C.Cut} (i : ι) (X : Set.Iic U) :
    pair (p.asFlags U i) (indic X) =
      -(p.w i * (len (X : C.Cut) - len (X.val ⊓ p.tgt i))) := by
  rw [asFlags, pair_shift_left, pair_dil_left (h i), pair_indic, len_indic]
  change _ * len ((p.tgt i ⊓ U) ⊓ X.val) + _ * len X.val = _
  rw [inf_assoc, inf_eq_right.mpr (show X.val ≤ U from X.property), inf_comm]
  ring

end Pens

variable [Fintype ι] [Fintype κ]

namespace Deg
variable {D : Deg C.Cut ℝ} {U : C.Cut} {p : Pens ι C.Cut}

lemma same_penalize_tilt (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (hp : p.Nonneg) :
    (D.penalize p).Same (D.tilt (p.asFlags U)) where
  iff _ := .rfl
  eq {X} hx := by
    rw [deg_tilt_of_le _ _ (le hx)]
    simp only [penalize, Pens.loss, hp.pair_asFlags, Finset.sum_neg_distrib, sub_eq_add_neg]

namespace FullOn
variable (h : D.FullOn U)
include h

lemma slope_penalize_tilt (hp : p.Nonneg) :
    (D.penalize p).slope = (D.tilt (p.asFlags U)).slope :=
  (same_penalize_tilt (fun _ => h.le) hp).slope

lemma P_tilt (hp : p.Nonneg) (t : ℝ) : D.P p t = (D.tilt (p.asFlags U)).slope.call (-t) := by
  rw [P, (h.tilt _).call]
  exact congrFun (same_penalize_tilt (fun _ => h.le) hp).H _

end FullOn
end Deg

namespace Coh.TiltCompat

variable {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {A B : W.C.Ob}
    (ha : W.Bundle A) (hb : W.Bundle B) {p : Pens ι W.G.Cut}
include ha hb

lemma penalize_left (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    ((W.D (A * B)).penalize (p.map (· * (W.η.ob B).full))).slope =
      ((W.D A).penalize p).slope * W.slope B := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt (hp.map _), ha.fullOn.slope_penalize_tilt hp,
    p.asFlags_map (Ob.via_lFlag _ _).toVia le]
  exact left ha hb rfl rfl _

lemma penalize_right (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob B).full) :
    ((W.D (A * B)).penalize (p.map ((W.η.ob A).full * ·))).slope =
      W.slope A * ((W.D B).penalize p).slope := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt (hp.map _), hb.fullOn.slope_penalize_tilt hp,
    p.asFlags_map (Ob.via_rFlag _ _).toVia le]
  exact right ha hb rfl rfl _

lemma penalize_mixed {q : Pens κ W.G.Cut}
    (hp : p.Nonneg) (hq : q.Nonneg)
    (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) (le' : ∀ j, q.tgt j ≤ (W.η.ob B).full) :
    ((W.D (A * B)).penalize
      ((p.map (· * (W.η.ob B).full)).append (q.map ((W.η.ob A).full * ·)))).slope =
      ((W.D A).penalize p).slope * ((W.D B).penalize q).slope := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt ((hp.map _).append (hq.map _)),
    ha.fullOn.slope_penalize_tilt hp, hb.fullOn.slope_penalize_tilt hq,
    Pens.asFlags_append,
    p.asFlags_map (Ob.via_lFlag _ _).toVia le,
    q.asFlags_map (Ob.via_rFlag _ _).toVia le']
  exact mixed ha hb rfl rfl _ _

end Coh.TiltCompat
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Early --- -/
namespace Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Filter Topology Set

namespace Z

variable {G : QGroup}

 
def late : Filter (Z G) := comap t atTop

lemma tendsto_t_early : Tendsto (t : Z G → _) early atBot :=
  tendsto_comap

lemma tendsto_t_late : Tendsto (t : Z G → _) late atTop :=
  tendsto_comap

lemma tendsto_R_early : Tendsto (R : Z G → _) early (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_t_early

lemma tendsto_R_late : Tendsto (R : Z G → _) late atTop :=
  Real.tendsto_exp_atTop.comp tendsto_t_late

variable {α : Type*} {f : α → Z G} {l : Filter α}

lemma tendsto_early_iff :
    Tendsto f l early ↔ Tendsto (fun i => (f i).t) l atBot :=
  tendsto_comap_iff

lemma tendsto_late_iff :
    Tendsto f l late ↔ Tendsto (fun i => (f i).t) l atTop :=
  tendsto_comap_iff

lemma tendsto_tau_early : Tendsto (tau : ℝ → Z G) atBot early :=
  tendsto_early_iff.mpr tendsto_id

lemma tendsto_tau_neg_early : Tendsto (fun x => tau (-x) : ℝ → Z G) atTop early :=
  tendsto_tau_early.comp tendsto_neg_atTop_atBot

instance : (early : Filter (Z G)).NeBot := tendsto_tau_early.neBot

instance : (early : Filter (Z G)).IsCountablyGenerated := by
  unfold early
  infer_instance

lemma tendsto_inv_early : Tendsto (fun z : Z G => z⁻¹) early late :=
  tendsto_late_iff.mpr (tendsto_neg_atBot_atTop.comp tendsto_t_early)

lemma tendsto_mul_left_early (z : Z G) : Tendsto (z * ·) early early :=
  tendsto_early_iff.mpr (tendsto_atBot_add_const_left _ z.t tendsto_t_early)

lemma tendsto_mul_right_early (z : Z G) : Tendsto (· * z) early early :=
  tendsto_early_iff.mpr (tendsto_atBot_add_const_right _ z.t tendsto_t_early)

lemma tendsto_tau_late : Tendsto (tau : ℝ → Z G) atTop late :=
  tendsto_late_iff.mpr tendsto_id

lemma tendsto_tau_neg_late : Tendsto (fun x => tau (-x) : ℝ → Z G) atBot late :=
  tendsto_tau_late.comp tendsto_neg_atBot_atTop

instance : (late : Filter (Z G)).NeBot := tendsto_tau_late.neBot

instance : (late : Filter (Z G)).IsCountablyGenerated := by
  unfold late
  infer_instance

lemma tendsto_inv_late : Tendsto (fun z : Z G => z⁻¹) late early :=
  tendsto_early_iff.mpr (tendsto_neg_atTop_atBot.comp tendsto_t_late)

lemma tendsto_mul_left_late (z : Z G) : Tendsto (z * ·) late late :=
  tendsto_late_iff.mpr (tendsto_atTop_add_const_left _ z.t tendsto_t_late)

lemma tendsto_mul_right_late (z : Z G) : Tendsto (· * z) late late :=
  tendsto_late_iff.mpr (tendsto_atTop_add_const_right _ z.t tendsto_t_late)

end Z
end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Filter Topology Set

namespace Profile

variable {G : QGroup}

lemma eventually_disjoint_support_early (P Q : Profile G) :
    ∀ᶠ z in Z.early, Disjoint P.support (Q.rt z).support := by
  obtain ⟨a, ha⟩ := P.isCompact_closure_support.bddBelow_image Z.continuous_t.continuousOn
  obtain ⟨b, hb⟩ := Q.isCompact_closure_support.bddAbove_image Z.continuous_t.continuousOn
  filter_upwards [Z.tendsto_t_early.eventually (eventually_lt_atBot (a - b))] with z hz
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  have h : a ≤ y.t := ha ⟨y, subset_closure hy, rfl⟩
  have h' : y.t + -z.t ≤ b :=
    hb ⟨y * z⁻¹, subset_closure (show y * z⁻¹ ∈ Q.support from hy'), rfl⟩
  linarith

lemma eventually_disjoint_support_late (P Q : Profile G) :
    ∀ᶠ z in Z.late, Disjoint P.support (Q.rt z).support := by
  filter_upwards [Z.tendsto_inv_late.eventually (eventually_disjoint_support_early Q P)]
    with z hz
  refine Set.disjoint_left.mpr fun y hy hy' =>
    Set.disjoint_left.mp hz (show y * z⁻¹ ∈ Q.support from hy') ?_
  simpa using hy

lemma eventually_disjoint_early (P Q : Profile G) :
    ∀ᶠ z in Z.early, Disjoint P (Q.rt z) := by
  simpa only [disjoint_iff_support_disjoint] using eventually_disjoint_support_early P Q

lemma eventually_disjoint_late (P Q : Profile G) :
    ∀ᶠ z in Z.late, Disjoint P (Q.rt z) := by
  simpa only [disjoint_iff_support_disjoint] using eventually_disjoint_support_late P Q

end Profile
end Conjectures.Bsd.SeedC08

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Action --- -/
namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

namespace CoreAction

variable {W : Coh} {G : QGroup}
variable {Φ : CoreAction W G} [Φ.Basic]
variable {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
variable {x y : Z G → W.G.Cut} {z u : Z G}

private lemma tr_spec (h : Φ.Core A X) :
    Φ.Orbit A (Φ.tr A X) ∧ Φ.tr A X 1 = X :=
  Classical.epsilon_spec h.hasOrbit

lemma Core.orbit (h : Φ.Core A X) : Φ.Orbit A (Φ.tr A X) := (tr_spec h).1

lemma Core.tr_one (h : Φ.Core A X) : Φ.tr A X 1 = X := (tr_spec h).2

namespace Orbit

lemma neutral (h : Φ.Orbit A x) : W.Neutral A := Basic.neutral h
lemma visible (h : Φ.Orbit A x) (z) : W.Visible A (x z) := Basic.visible h z
lemma continuous (h : Φ.Orbit A x) : Continuous x := Basic.continuous h
lemma cheap (h : Φ.Orbit A x) : W.Cheap A Z.early x := Basic.cheap h
lemma len_eq (h : Φ.Orbit A x) (z) : len (x z) = len (x 1) := Basic.length h z

lemma early (h : Φ.Orbit A x) (h' : W.Visible A Y) :
    Tendsto (fun z => len (x z ⊓ Y)) Z.early (𝓝 (⨅ z, len (x z ⊓ Y))) :=
  Basic.early h h'

lemma shift (h : Φ.Orbit A x) (z) : Φ.Orbit A (fun y => x (z * y)) :=
  Basic.shift h z

lemma inf (h : Φ.Orbit A x) (h' : Φ.Orbit A y) :
    Φ.Orbit A (fun z => x z ⊓ y z) := Basic.inf h h'
lemma sup (h : Φ.Orbit A x) (h' : Φ.Orbit A y) :
    Φ.Orbit A (fun z => x z ⊔ y z) := Basic.sup h h'
lemma mul (h : Φ.Orbit A x) (h' : Φ.Orbit B y) :
    Φ.Orbit (A * B) (fun z => x z * y z) := Basic.mul h h'

lemma map (h : Φ.Orbit A x) (hf : W.Integral A B f) (hb : W.Neutral B) :
    Φ.Orbit B (fun z => f.map (x z)) := Basic.map h hf hb
lemma comap (h : Φ.Orbit B x) (hf : W.Integral A B f) (ha : W.Neutral A) :
    Φ.Orbit A (fun z => f.comap (x z)) := Basic.comap h hf ha

lemma core (h : Φ.Orbit A x) (z) : Φ.Core A (x z) :=
  ⟨_, h.shift z, congrArg x (mul_one _)⟩

lemma gap_eq (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    gap (x z) (y z) = gap (x 1) (y 1) :=
  congrArg₂ (· - ·) (h.len_eq z) ((h.inf h').len_eq z)

lemma dist_eq (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    dist (x z) (y z) = dist (x 1) (y 1) :=
  congrArg₂ (· + ·) (h.gap_eq h' z) (h'.gap_eq h z)

lemma le_iff (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    x z ≤ y z ↔ x 1 ≤ y 1 := by
  rw [← gap_eq_zero, h.gap_eq h', gap_eq_zero]

lemma unique (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (he : x 1 = y 1) : x = y := by
  funext z
  rw [← dist_eq_zero, h.dist_eq h', he, dist_self]

lemma tr_eq (h : Φ.Orbit A x) (he : x 1 = X) (z) : Φ.tr A X z = x z :=
  congrFun ((he ▸ h.core 1 : Φ.Core A X).orbit.unique h
    (by subst X; exact (h.core 1).tr_one)) z

lemma tr (h : Φ.Orbit A x) (z u) : Φ.tr A (x z) u = x (z * u) :=
  (h.shift z).tr_eq (congrArg x (mul_one _)) u

lemma uniformContinuous (h : Φ.Orbit A x) : UniformContinuous x := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hd, he⟩ := Metric.continuous_iff.mp h.continuous 1 ε hε
  refine ⟨δ, hd, fun {z u} hzu => ?_⟩
  have b : dist (z * u⁻¹) 1 < δ := by
    rw [← dist_mul_right _ _ u, one_mul, inv_mul_cancel_right]
    exact hzu
  have e := (h.shift z).dist_eq (h.shift u) u⁻¹
  simp only [mul_one, mul_inv_cancel] at e
  rw [← e]
  exact he _ b

lemma len_inf_inv (h : Φ.Orbit A x) (h' : Φ.Orbit A y) (z) :
    len (x z ⊓ y 1) = len (y z⁻¹ ⊓ x 1) := by
  rw [inf_comm _ (x 1)]
  simpa using ((h.shift z).inf h').len_eq z⁻¹ |>.symm

lemma late (h : Φ.Orbit A x) (h' : Φ.Orbit A y) :
    Tendsto (fun z => len (x z ⊓ y 1)) Z.late (𝓝 (⨅ z, len (x z ⊓ y 1))) := by
  simp only [h.len_inf_inv h']
  rw [Function.Surjective.iInf_comp inv_surjective (fun z => len (y z ⊓ x 1))]
  exact (h'.early (h.visible 1)).comp Z.tendsto_inv_late

end Orbit

lemma orbit_iff : Φ.Orbit A x ↔ Φ.Core A (x 1) ∧ Φ.tr A (x 1) = x :=
  ⟨fun h => ⟨h.core _, funext (h.tr_eq rfl)⟩, fun ⟨h,e⟩ => e ▸ h.orbit⟩

lemma isClosed_core (Φ : CoreAction W G) [Φ.Basic] (A : W.C.Ob) :
    IsClosed {X | Φ.Core A X} := Basic.closed _

namespace Core

lemma neutral (h : Φ.Core A X) : W.Neutral A := h.orbit.neutral
lemma bundle (h : Φ.Core A X) : W.Bundle A := h.neutral.bundle
lemma visible (h : Φ.Core A X) : W.Visible A X := h.tr_one ▸ h.orbit.visible 1
lemma host (h : Φ.Core A X) : W.Host A X := h.visible.toHost
lemma le (h : Φ.Core A X) : X ≤ (W.η.ob A).full := h.host.le
lemma continuous (h : Φ.Core A X) : Continuous (Φ.tr A X) := h.orbit.continuous
lemma uniformContinuous (h : Φ.Core A X) : UniformContinuous (Φ.tr A X) :=
  h.orbit.uniformContinuous
lemma cheap (h : Φ.Core A X) : W.Cheap A Z.early (Φ.tr A X) := h.orbit.cheap

lemma tr (h : Φ.Core A X) (z) : Φ.Core A (Φ.tr A X z) := h.orbit.core z
lemma tr_tr (h : Φ.Core A X) (z u) : Φ.tr A (Φ.tr A X z) u = Φ.tr A X (z * u) :=
  h.orbit.tr z u

lemma inf (h : Φ.Core A X) (h' : Φ.Core A Y) : Φ.Core A (X ⊓ Y) := by
  simpa only [h.tr_one, h'.tr_one] using (h.orbit.inf h'.orbit).core 1

lemma tr_inf (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A (X ⊓ Y) z = Φ.tr A X z ⊓ Φ.tr A Y z :=
  (h.orbit.inf h'.orbit).tr_eq (by simp [h.tr_one, h'.tr_one]) z

lemma sup (h : Φ.Core A X) (h' : Φ.Core A Y) : Φ.Core A (X ⊔ Y) := by
  simpa only [h.tr_one, h'.tr_one] using (h.orbit.sup h'.orbit).core 1

lemma tr_sup (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A (X ⊔ Y) z = Φ.tr A X z ⊔ Φ.tr A Y z :=
  (h.orbit.sup h'.orbit).tr_eq (by simp [h.tr_one, h'.tr_one]) z

lemma mul (h : Φ.Core A X) (h' : Φ.Core B Y) : Φ.Core (A * B) (X * Y) := by
  simpa only [h.tr_one, h'.tr_one] using (h.orbit.mul h'.orbit).core 1

lemma tr_mul (h : Φ.Core A X) (h' : Φ.Core B Y) (z) :
    Φ.tr (A * B) (X * Y) z = Φ.tr A X z * Φ.tr B Y z :=
  (h.orbit.mul h'.orbit).tr_eq (by simp [h.tr_one, h'.tr_one]) z

lemma map (h : Φ.Core A X) (hf : W.Integral A B f) (hb : W.Neutral B) :
    Φ.Core B (f.map X) := by
  simpa only [h.tr_one] using (h.orbit.map hf hb).core 1

lemma tr_map (h : Φ.Core A X) (hf : W.Integral A B f) (hb : W.Neutral B) (z) :
    Φ.tr B (f.map X) z = f.map (Φ.tr A X z) :=
  (h.orbit.map hf hb).tr_eq (by simp [h.tr_one]) z

lemma comap (h : Φ.Core B X) (hf : W.Integral A B f) (hb : W.Neutral A) :
    Φ.Core A (f.comap X) := by
  simpa only [h.tr_one] using (h.orbit.comap hf hb).core 1

lemma tr_comap (h : Φ.Core B X) (hf : W.Integral A B f) (hb : W.Neutral A) (z) :
    Φ.tr A (f.comap X) z = f.comap (Φ.tr B X z) :=
  (h.orbit.comap hf hb).tr_eq (by simp [h.tr_one]) z

lemma len_tr (h : Φ.Core A X) (z) : len (Φ.tr A X z) = len X :=
  (h.orbit.len_eq z).trans (congrArg len h.tr_one)

lemma gap_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    gap (Φ.tr A X z) (Φ.tr A Y z) = gap X Y := by
  simpa only [h.tr_one, h'.tr_one] using h.orbit.gap_eq h'.orbit z

lemma dist_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    dist (Φ.tr A X z) (Φ.tr A Y z) = dist X Y := by
  simpa only [h.tr_one, h'.tr_one] using h.orbit.dist_eq h'.orbit z

lemma tr_le_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A X z ≤ Φ.tr A Y z ↔ X ≤ Y := by
  simpa only [h.tr_one, h'.tr_one] using h.orbit.le_iff h'.orbit z

lemma tr_eq_tr (h : Φ.Core A X) (h' : Φ.Core A Y) (z) :
    Φ.tr A X z = Φ.tr A Y z ↔ X = Y := by
  rw [← dist_eq_zero, h.dist_tr h', dist_eq_zero]

lemma tr_tr_inv (h : Φ.Core A X) (z) : Φ.tr A (Φ.tr A X z) z⁻¹ = X := by
  rw [h.tr_tr, mul_inv_cancel, h.tr_one]

lemma tr_inv_tr (h : Φ.Core A X) (z) : Φ.tr A (Φ.tr A X z⁻¹) z = X := by
  rw [h.tr_tr, inv_mul_cancel, h.tr_one]

lemma early (h : Φ.Core A X) (h' : W.Visible A Y) :
    Tendsto (fun z => len (Φ.tr A X z ⊓ Y)) Z.early (𝓝 (⨅ z, len (Φ.tr A X z ⊓ Y))) :=
  h.orbit.early h'

lemma late (h : Φ.Core A X) (h' : Φ.Core A Y) :
    Tendsto (fun z => len (Φ.tr A X z ⊓ Y)) Z.late (𝓝 (⨅ z, len (Φ.tr A X z ⊓ Y))) := by
  simpa only [h'.tr_one] using h.orbit.late h'.orbit

end Core

section InfSup
variable [W.Metric] {ι : Sort*} [Nonempty ι] {F : ι → W.G.Cut}

omit [W.Metric] [Nonempty ι] in
lemma bddAbove_range (h : ∀ i, Φ.Core A (F i)) : BddAbove (Set.range F) :=
  ⟨_, Set.forall_mem_range.mpr (fun i => (h i).le)⟩

lemma core_iSup (h : ∀ i, Φ.Core A (F i)) : Φ.Core A (⨆ i, F i) :=
  Conjectures.Bsd.C08Opt.closed_ciSup (Φ.isClosed_core A) (fun _ _ => Core.sup) (bddAbove_range h) h

lemma core_iInf (h : ∀ i, Φ.Core A (F i)) : Φ.Core A (⨅ i, F i) :=
  Conjectures.Bsd.C08Opt.closed_ciInf (Φ.isClosed_core A) (fun _ _ => Core.inf) ⟨⊥, fun _ _ => bot_le⟩ h

lemma tr_iSup (h : ∀ i, Φ.Core A (F i)) (z) :
    Φ.tr A (⨆ i, F i) z = ⨆ i, Φ.tr A (F i) z := by
  apply le_antisymm
  · have hc := core_iSup (fun i => (h i).tr z)
    rw [← hc.tr_inv_tr z, (core_iSup h).tr_le_tr (hc.tr _)]
    refine ciSup_le fun i => ?_
    rw [← (h i).tr_le_tr (hc.tr _) z, hc.tr_inv_tr]
    exact le_ciSup (bddAbove_range (fun i => (h i).tr z)) i
  · exact ciSup_le (fun i => ((h i).tr_le_tr (core_iSup h) _).mpr
      (le_ciSup (bddAbove_range h) i))

lemma tr_iInf (h : ∀ i, Φ.Core A (F i)) (z) :
    Φ.tr A (⨅ i, F i) z = ⨅ i, Φ.tr A (F i) z := by
  apply le_antisymm
  · exact le_ciInf (fun i => ((core_iInf h).tr_le_tr (h i) _).mpr
      (ciInf_le ⟨⊥, fun _ _ => bot_le⟩ i))
  · have hc := core_iInf (fun i => (h i).tr z)
    rw [← hc.tr_inv_tr z, (hc.tr _).tr_le_tr (core_iInf h)]
    refine le_ciInf fun i => ?_
    rw [← (hc.tr _).tr_le_tr (h i) z, hc.tr_inv_tr]
    exact ciInf_le ⟨⊥, fun _ _ => bot_le⟩ i

end InfSup

section Continuity

variable {ι : Type*} {l : Filter ι} {x : ι → W.G.Cut} {v : ι → Z G}

lemma Core.tendsto_tr (h : Φ.Core A X) (hc : ∀ᶠ i in l, Φ.Core A (x i))
    (hx : Tendsto x l (𝓝 X)) (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun i => Φ.tr A (x i) (v i)) l (𝓝 (Φ.tr A X z)) := by
  apply ((h.continuous.tendsto z).comp hv).congr_dist
  refine (tendsto_iff_dist_tendsto_zero.mp hx).congr' ?_
  filter_upwards [hc] with i hi
  simp only [Function.comp_apply, h.dist_tr hi, dist_comm X]

lemma core_of_tendsto [l.NeBot] (hc : ∀ᶠ i in l, Φ.Core A (x i))
    (hx : Tendsto x l (𝓝 X)) : Φ.Core A X :=
  (Φ.isClosed_core A).mem_of_tendsto hx hc

end Continuity

namespace Code

lemma neutral (h : Φ.Code A X) : W.Neutral A := h.core.neutral
lemma bundle (h : Φ.Code A X) : W.Bundle A := h.core.bundle
lemma visible (h : Φ.Code A X) : W.Visible A X := h.core.visible
lemma host (h : Φ.Code A X) : W.Host A X := h.core.host
lemma le (h : Φ.Code A X) : X ≤ (W.η.ob A).full := h.core.le

variable [Scaling Φ]

lemma tr (h : Φ.Code A X) (z) : Φ.Code A (Φ.tr A X z) :=
  ⟨h.core.tr z, Scaling.reg h z⟩

omit [Φ.Basic] in
lemma deg_tr (h : Φ.Code A X) (z) : W.deg A (Φ.tr A X z) = z.R * W.deg A X :=
  Scaling.deg h z

end Code

lemma Core.reg_tr_iff [Scaling Φ] (h : Φ.Core A X) (z) :
    W.Reg A (Φ.tr A X z) ↔ W.Reg A X := by
  refine ⟨fun h' => ?_, fun h' => Scaling.reg ⟨h, h'⟩ z⟩
  rw [← h.tr_tr_inv z]
  exact Scaling.reg ⟨h.tr z, h'⟩ _

end CoreAction
end Conjectures.Bsd.SeedC08

namespace Conjectures.Bsd.SeedC03.Coh.Clear
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC08.CoreAction
variable {W : Coh} {G : QGroup} {A : W.C.Ob} {X : W.G.Cut}

lemma orbit (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] : Φ.Orbit A (fun _ => X) := Basic.clear h

lemma core (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] : Φ.Core A X := (h.orbit Φ).core 1

lemma code (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] : Φ.Code A X := ⟨h.core Φ, h.reg⟩

lemma tr (h : W.Clear A X)
    (Φ : CoreAction W G) [Φ.Basic] (z) : Φ.tr A X z = X := (h.orbit Φ).tr_eq rfl z
end Conjectures.Bsd.SeedC03.Coh.Clear

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

lemma chargeDist_def (W : Coh) (A : W.C.Ob) (X : W.G.Cut) :
    W.chargeDist A X = sInf ((fun Y => dist X Y - W.deg A Y) '' {Y | W.Reg A Y}) := rfl

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
variable {ι : Type*} {l : Filter ι} {x y : ι → W.G.Cut}

namespace Neutral
variable (a : W.Neutral A)
include a

lemma le_chargeDist {t : ℝ} (h : ∀ Y, W.Reg A Y → t ≤ dist X Y - W.deg A Y) :
    t ≤ W.chargeDist A X := by
  rw [chargeDist_def]
  exact le_csInf ⟨_, ⊥, a.bundle.reg_bot, rfl⟩ (by rintro _ ⟨Y,hY,rfl⟩; exact h Y hY)

lemma chargeDist_nonneg (X : W.G.Cut) : 0 ≤ W.chargeDist A X :=
  a.le_chargeDist fun _ h => sub_nonneg.mpr ((a.le h).trans dist_nonneg)

lemma chargeDist_le (X : W.G.Cut) (hy : W.Reg A Y) :
    W.chargeDist A X ≤ dist X Y - W.deg A Y := by
  rw [chargeDist_def]
  refine csInf_le ?_ ⟨Y, hy, rfl⟩
  exact ⟨0, by rintro _ ⟨_,h,rfl⟩; exact sub_nonneg.mpr ((a.le h).trans dist_nonneg)⟩

lemma chargeDist_le_cost (hx : W.Reg A X) :
    W.chargeDist A X ≤ -W.deg A X := by simpa using a.chargeDist_le X hx

lemma exists_dist_sub_deg_lt {t : ℝ} (ht : W.chargeDist A X < t) :
    ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y < t := by
  by_contra! h
  exact ht.not_ge (a.le_chargeDist h)

lemma chargeDist_triangle (X Y : W.G.Cut) :
    W.chargeDist A X ≤ dist X Y + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add']
  exact a.le_chargeDist fun Z hz => by
    linarith only [dist_triangle X Y Z, a.chargeDist_le X hz]

lemma chargeDist_lipschitz : LipschitzWith 1 (W.chargeDist A) :=
  .of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h := a.chargeDist_triangle Y X
    rw [dist_comm] at h
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (a.chargeDist_triangle X Y),
      sub_le_iff_le_add.mpr h⟩

lemma chargeDist_inf_le (X Y : W.G.Cut) :
    W.chargeDist A (X ⊓ Y) ≤ W.chargeDist A X + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add]
  refine a.le_chargeDist fun X' hx => ?_
  rw [sub_le_comm]
  exact a.le_chargeDist fun Y' hy => by
    linarith only [a.chargeDist_le (X ⊓ Y) (hx.inf hy),
      a.le_deg_inf hx hy, dist_inf_le X Y X' Y']

lemma chargeDist_sup_le (X Y : W.G.Cut) :
    W.chargeDist A (X ⊔ Y) ≤ W.chargeDist A X + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add]
  refine a.le_chargeDist fun X' hx => ?_
  rw [sub_le_comm]
  exact a.le_chargeDist fun Y' hy => by
    linarith only [a.chargeDist_le (X ⊔ Y) (hx.sup hy),
      a.le_deg_sup hx hy, dist_sup_le X Y X' Y']

lemma chargeDist_map_le (b : W.Neutral B) (h : W.Integral A B f) (X) :
    W.chargeDist B (f.map X) ≤ W.chargeDist A X :=
  a.le_chargeDist fun _ hx =>
    (b.chargeDist_le _ (h.reg_map hx)).trans
      (sub_le_sub (f.dist_map_le _ _) (a.le_deg_map hx h))

lemma chargeDist_comap_le (b : W.Neutral B) (h : W.Integral A B f) (Y) :
    W.chargeDist A (f.comap Y) ≤ W.chargeDist B Y :=
  b.le_chargeDist fun _ hy =>
    (a.chargeDist_le _ (h.reg_comap hy)).trans
      (sub_le_sub (f.dist_comap_le _ _) (a.le_deg_comap b hy h))

end Neutral

lemma Clear.chargeDist (h : W.Clear A X) : W.chargeDist A X = 0 :=
  le_antisymm ((h.neutral.chargeDist_le_cost h.reg).trans (by rw [h.eq, neg_zero]))
    (h.neutral.chargeDist_nonneg _)

namespace Neutral
variable (a : W.Neutral A)
include a

lemma chargeDist_eq_zero [W.Metric] :
    W.chargeDist A X = 0 ↔ W.Clear A X := by
  refine ⟨fun h => ?_, Clear.chargeDist⟩
  have hc : (X, (0:ℝ)) ∈ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
    refine (Metric.closed a.bundle).closure_subset (Metric.mem_closure_iff.mpr ?_)
    intro ε hε
    obtain ⟨Y, hY, hεY⟩ := a.exists_dist_sub_deg_lt (h.trans_lt hε)
    refine ⟨(Y, W.deg A Y), ⟨hY, le_rfl⟩, ?_⟩
    have hn := a.le hY
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hn)]
    exact max_lt (by linarith only [hεY, hn]) (by linarith only [hεY, dist_nonneg (x:=X) (y:=Y)])
  exact hc.1.clear_of_nonneg a hc.2

lemma exists_dist_sub_deg_le [W.Metric] (X : W.G.Cut) :
    ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y ≤ 2 * W.chargeDist A X := by
  rcases (a.chargeDist_nonneg X).eq_or_lt with h|h
  · have hc := a.chargeDist_eq_zero.mp h.symm
    exact ⟨X, hc.reg, by rw [hc.eq, dist_self, ← h, mul_zero, sub_zero]⟩
  · obtain ⟨Y, hr, he⟩ := a.exists_dist_sub_deg_lt (lt_two_mul_self h)
    exact ⟨Y, hr, he.le⟩

lemma cheap_of_deg (hr : ∀ᶠ i in l, W.Reg A (x i))
    (h : Tendsto (fun i => W.deg A (x i)) l (𝓝 0)) :
    W.Cheap A l x :=
  squeeze_zero' (Eventually.of_forall fun _ => a.chargeDist_nonneg _)
    (hr.mono fun _ hi => a.chargeDist_le_cost hi) (by simpa using h.neg)

end Neutral

lemma Clear.cheap (h : W.Clear A X) (l : Filter ι) :
    W.Cheap A l (fun _ => X) := by
  simp only [Cheap, h.chargeDist]
  exact tendsto_const_nhds

namespace Cheap

lemma tendsto (h : W.Cheap A l x) : Tendsto (fun i => W.chargeDist A (x i)) l (𝓝 0) := h

lemma comp {κ : Type*} {g : κ → ι} {m : Filter κ}
    (h : W.Cheap A l x) (hg : Tendsto g m l) :
    W.Cheap A m (fun i => x (g i)) := h.tendsto.comp hg

lemma of_dist (h : W.Cheap A l x) (a : W.Neutral A)
    (hd : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0)) :
    W.Cheap A l y := by
  refine squeeze_zero (fun _ => a.chargeDist_nonneg _)
    (fun i => a.chargeDist_triangle (y i) (x i)) ?_
  simpa only [dist_comm (y _) (x _), zero_add] using hd.add h.tendsto

lemma approx [W.Metric] (h : W.Cheap A l x) (a : W.Neutral A) :
    ∃ y : ι → W.G.Cut, (∀ i, W.Reg A (y i)) ∧
      Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) ∧
      Tendsto (fun i => W.deg A (y i)) l (𝓝 0) := by
  choose y hy he using fun i => a.exists_dist_sub_deg_le (x i)
  have hh := h.tendsto.const_mul 2
  rw [mul_zero] at hh
  refine ⟨y, hy, squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hh, ?_⟩
  · linarith only [a.le (hy i), he i]
  · suffices Tendsto (fun i => -W.deg A (y i)) l (𝓝 0) from by simpa using this.neg
    refine squeeze_zero (fun i => neg_nonneg.mpr (a.le (hy i))) (fun i => ?_) hh
    linarith only [dist_nonneg (x:=x i) (y:=y i), he i]

lemma clear [W.Metric] [l.NeBot] (h : W.Cheap A l x) (a : W.Neutral A)
    (hx : Tendsto x l (𝓝 X)) : W.Clear A X :=
  a.chargeDist_eq_zero.mp (tendsto_nhds_unique
    ((a.chargeDist_lipschitz.continuous.tendsto _).comp hx) h.tendsto)

lemma inf (h : W.Cheap A l x) (k : W.Cheap A l y) (a : W.Neutral A) :
    W.Cheap A l (fun i => x i ⊓ y i) :=
  squeeze_zero (fun _ => a.chargeDist_nonneg _) (fun _ => a.chargeDist_inf_le _ _)
    (by simpa using h.tendsto.add k.tendsto)

lemma sup (h : W.Cheap A l x) (k : W.Cheap A l y) (a : W.Neutral A) :
    W.Cheap A l (fun i => x i ⊔ y i) :=
  squeeze_zero (fun _ => a.chargeDist_nonneg _) (fun _ => a.chargeDist_sup_le _ _)
    (by simpa using h.tendsto.add k.tendsto)

lemma map (h : W.Cheap A l x) (hf : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap B l (fun i => f.map (x i)) :=
  squeeze_zero (fun _ => b.chargeDist_nonneg _) (fun _ => a.chargeDist_map_le b hf _) h

lemma comap (h : W.Cheap B l y) (hf : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap A l (fun i => f.comap (y i)) :=
  squeeze_zero (fun _ => a.chargeDist_nonneg _) (fun _ => a.chargeDist_comap_le b hf _) h

end Cheap

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.CheapProduct --- -/
namespace Conjectures.Bsd.SeedC03.Coh.Cheap
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
variable {A B : W.C.Ob} {ι : Type*} {l : Filter ι} {x y : ι → W.G.Cut}

omit [W.Strict] [W.TensorCompat] in
private lemma transform (h : W.Cheap A l x) (a : W.Neutral A) (b : W.Neutral B)
    (f : W.G.Cut → W.G.Cut) (r : ℝ)
    (hr : ∀ X, W.Reg A X → W.Reg B (f X))
    (hd : ∀ X, W.Reg A X → W.deg B (f X) = r * W.deg A X)
    (hl : ∀ X Y, dist (f X) (f Y) ≤ r * dist X Y) :
    W.Cheap B l (fun i => f (x i)) := by
  obtain ⟨z,hz,h1,h2⟩ := h.approx a
  have ht := (h1.const_mul r).sub (h2.const_mul r)
  rw [sub_self] at ht
  refine squeeze_zero (fun _ => b.chargeDist_nonneg _) (fun i => ?_) ht
  refine (b.chargeDist_le _ (hr _ (hz i))).trans ?_
  rw [hd _ (hz i)]
  exact sub_le_sub (hl _ _) le_rfl

lemma mul_full (h : W.Cheap A l x) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap (A * B) l (fun i => x i * (W.η.ob B).full) :=
  transform h a (a.mul b) (fun X => X * (W.η.ob B).full) (W.r B)
    (fun _ hr => hr.mul b.bundle.reg_full)
    (fun _ hr => by rw [hr.deg_mul_full b.bundle, b.eq, mul_zero, zero_add, mul_comm])
    (fun _ _ => (Cut.dist_mul_right_le ..).trans_eq (mul_comm ..))

lemma full_mul (h : W.Cheap B l y) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap (A * B) l (fun i => (W.η.ob A).full * y i) :=
  transform h b (a.mul b) (fun Y => (W.η.ob A).full * Y) (W.r A)
    (fun _ hr => a.bundle.reg_full.mul hr)
    (fun _ hr => by rw [hr.deg_full_mul a.bundle, a.eq, zero_mul, add_zero])
    (fun _ _ => Cut.dist_mul_left_le ..)

lemma cyl (hx : W.Cheap A l x) (hy : W.Cheap B l y) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap (A * B) l (fun i => W.cyl A B (x i) (y i)) :=
  (hx.mul_full a b).sup (hy.full_mul a b) (a.mul b)

end Conjectures.Bsd.SeedC03.Coh.Cheap

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Tape --- -/
namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {G : QGroup}

namespace Kernel

theorem ext {T₁ T₂ : Kernel W G} (h1 : T₁.obj = T₂.obj) (h2 : T₁.ker = T₂.ker)
    (h3 : T₁.width = T₂.width) (h4 : T₁.ρ = T₂.ρ) : T₁ = T₂ := by
  cases T₁; cases T₂; simp_all

def amplify (T : Kernel W G) (A : W.C.Ob) : Kernel W G where
  obj := A * T.obj
  ker P := (W.η.ob A).full * T.ker P
  width := T.width
  ρ := W.r A * T.ρ

@[simp] lemma amplify_obj (T : Kernel W G) (A : W.C.Ob) : (T.amplify A).obj = A * T.obj := rfl
@[simp] lemma amplify_ker (T : Kernel W G) (A : W.C.Ob) (P) : (T.amplify A).ker P = (W.η.ob A).full * T.ker P := rfl
@[simp] lemma amplify_width (T : Kernel W G) (A : W.C.Ob) : (T.amplify A).width = T.width := rfl
@[simp] lemma amplify_ρ (T : Kernel W G) (A : W.C.Ob) : (T.amplify A).ρ = W.r A * T.ρ := rfl

def amplifyRight (T : Kernel W G) (A : W.C.Ob) : Kernel W G where
  obj := T.obj * A
  ker P := T.ker P * (W.η.ob A).full
  width := T.width
  ρ := T.ρ * W.r A

@[simp] lemma amplifyRight_obj (T : Kernel W G) (A : W.C.Ob) : (T.amplifyRight A).obj = T.obj * A := rfl
@[simp] lemma amplifyRight_ker (T : Kernel W G) (A : W.C.Ob) (P) : (T.amplifyRight A).ker P = T.ker P * (W.η.ob A).full := rfl
@[simp] lemma amplifyRight_width (T : Kernel W G) (A : W.C.Ob) : (T.amplifyRight A).width = T.width := rfl
@[simp] lemma amplifyRight_ρ (T : Kernel W G) (A : W.C.Ob) : (T.amplifyRight A).ρ = T.ρ * W.r A := rfl

def map (T : Kernel W G) (B : W.C.Ob) (f : W.G.Arr) : Kernel W G where
  obj := B
  ker P := f.map (T.ker P)
  width := T.width
  ρ := T.ρ

@[simp] lemma map_obj (T : Kernel W G) (B : W.C.Ob) (f : W.G.Arr) : (T.map B f).obj = B := rfl
@[simp] lemma map_ker (T : Kernel W G) (B : W.C.Ob) (f : W.G.Arr) (P) : (T.map B f).ker P = f.map (T.ker P) := rfl
@[simp] lemma map_width (T : Kernel W G) (B : W.C.Ob) (f : W.G.Arr) : (T.map B f).width = T.width := rfl
@[simp] lemma map_ρ (T : Kernel W G) (B : W.C.Ob) (f : W.G.Arr) : (T.map B f).ρ = T.ρ := rfl

def tag (T : Kernel W G) [W.Strict] (r : ℝ) : Kernel W G :=
  T.map (T.obj.tag r) ((W.η.ob T.obj).enter r)

@[simp] theorem tag_obj (T : Kernel W G) [W.Strict] (r : ℝ) : (T.tag r).obj = T.obj.tag r := rfl
@[simp] theorem tag_ker (T : Kernel W G) [W.Strict] (r : ℝ) (P) :
    (T.tag r).ker P = ((W.η.ob T.obj).enter r).map (T.ker P) := rfl
@[simp] theorem tag_width (T : Kernel W G) [W.Strict] (r : ℝ) : (T.tag r).width = T.width := rfl
@[simp] theorem tag_ρ (T : Kernel W G) [W.Strict] (r : ℝ) : (T.tag r).ρ = T.ρ := rfl

 
structure Normal (T : Kernel W G) (R : Rotor W G) : Prop extends T.Input R where
  unit : T.ρ = 1

variable {T : Kernel W G} {R : Rotor W G}

lemma Normal.rank_eq (h : T.Normal R) : W.r T.obj = T.width := by
  rw [h.rank, h.unit, one_mul]

lemma Normal.len_eq (h : T.Normal R) (P : Profile G) :
    len (T.ker P) = max (T.width - P.mass) 0 := by
  rw [h.len_ker, h.unit, one_mul]

instance : Nonempty (Kernel W G) := ⟨⟨0, fun _ => ⊥, 0, 0⟩⟩

end Kernel

namespace Rotor

variable (R : Rotor W G)

@[simp] lemma tape_width (w : ℝ) : (tape R w).width = max w 0 := rfl
@[simp] lemma tape_ρ (w : ℝ) : (tape R w).ρ = 1 := rfl

lemma tape_width_of_nonneg {w : ℝ} (hw : 0 ≤ w) : (tape R w).width = w :=
  max_eq_left hw

variable [HasTapes R]

lemma tape_normal (w : ℝ) : (tape R w).Normal R := by
  refine ⟨?_, rfl⟩
  let T := rawTape R (max w 0)
  obtain ⟨hi, hw, hu⟩ : T.Input R ∧ T.width = max w 0 ∧ T.ρ = 1 :=
    Classical.epsilon_spec (HasTapes.exists_tape _ (le_max_right ..))
  rw [show tape R w = T from Kernel.ext rfl rfl hw.symm hu.symm]
  exact hi

lemma tape_input (w : ℝ) : (tape R w).Input R := (tape_normal R w).toInput

@[simp] lemma tape_rank (w : ℝ) : W.r (tape R w).obj = max w 0 :=
  (tape_normal R w).rank_eq

end Rotor
end Conjectures.Bsd.RadcomC08Spine

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.OutputDefs --- -/
namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup}

namespace Rotor
variable (R : Rotor W G)

 
structure Collapse (A : W.C.Ob) (x : ℝ → W.G.Cut) (Y : W.G.Cut) : Prop where
  visible (n) : W.Visible A (x n)
  target : W.Visible A Y
  leak (g : Germ R.rotation) : g.z = 1 →
    Tendsto (fun b => R.leak g b A x (fun _ => Y) / b) (𝓝[>] 0) (𝓝 0)

 
structure Agree (A : W.C.Ob) (F P : Profile G) (X Y : W.G.Cut) (D : ℝ) : Prop where
  visible : W.Visible A X
  core : R.action.Core A Y
  nonneg : 0 ≤ D
  bound (g : Germ R.rotation) (u : Z G) (b : ℝ) : 0 < P u → 0 < F (u * g.z) →
    0 < b → b < (u * g.z).R * (F (u * g.z) + P u) →
      R.leak g b A (fun _ => X) (fun n => R.action.tr A Y (Z.tau (-n))) ≤ b * D

 
def Pays (W : Coh) (l : Filter ℝ) (A : W.C.Ob) (q : ℝ) (y : ℝ → W.G.Cut) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in l, ∃ Y, W.Reg A Y ∧ dist (y n) Y ≤ ε ∧ s ≤ W.deg A Y + q * len Y + ε

 
structure Gain (T : Kernel W G) (A : W.C.Ob) (F : Profile G) (X U : W.G.Cut)
    (L : ℝ) : Prop where
  core : R.action.Core (T.obj * A) U
  move (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) (y : ℝ → W.G.Cut)
    (hy : ∀ n, W.Visible (T.obj * A) (y n)) (hle : ∀ n, y n ≤ W.cyl T.obj A (T.ker F) X)
    (s : ℝ) (hs : Pays W u (T.obj * A) F.comass y s) :
      Pays W u (T.obj * A) F.comass
        (fun n => y n ⊓ R.action.tr (T.obj * A) U (Z.tau (-n))) (s - F.comass * L)

end Rotor

namespace Kernel

 
structure GoodFocus (T : Kernel W G) (F : Profile G) (z : Z G) (M : W.G.Cut) (ε : ℝ) : Prop where
  lsc : F.Lsc
  thin : F.ThinAt z ε
  mass_pos : 0 < F.mass
  mass_le : F.mass ≤ ε
  comass_pos : 0 < F.comass
  comass_le : F.comass ≤ ε * z.R
  comass_close : |F.comass - z.R * F.mass| ≤ ε * z.R * F.mass
  reg : W.Reg T.obj (T.ker F)
  mask : W.Reg T.obj M
  rank : len (M ⊓ T.ker F) = len M - F.mass
  cost : -W.deg T.obj M ≤ ε * z.R * F.mass
  objective : - (ε * z.R * F.mass) ≤
    W.deg T.obj (M ⊓ T.ker F) + F.comass * len (M ⊓ T.ker F)
  dev : (W.slope (W.cell T.obj (M ⊓ T.ker F) M)).dev (z.R * len M) ≤ ε * z.R * F.mass

end Kernel

end Conjectures.Bsd.RadcomC08Spine

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory --- -/
namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter

namespace Rotor
variable {W : Coh} {G : QGroup}

 
class ActionRules (R : Rotor W G) : Prop where
  basic : R.action.Basic
  orbit_of_cancellation {A x} : W.Neutral A → (∀ z, W.Visible A (x z)) →
    W.Cheap A Z.early x →
    (∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
      R.action.Core S K ∧ R.action.Core (S * A) B ∧ len K < W.r S ∧
      ∀ z, dist (W.cyl S A (R.action.tr S K z) (x z)) (R.action.tr (S * A) B z)
        ≤ ε * (W.r S - len K)) →
    R.action.Orbit A x

  collapse_tr {A X} : R.action.Core A X →
    R.Collapse A (fun n => R.action.tr A X (Z.tau (-n))) X
  cyl {A B x y X Y} : R.Collapse A x X → R.Collapse B y Y →
    R.Collapse (A * B) (fun n => W.cyl A B (x n) (y n)) (W.cyl A B X Y)
  gap_le {A x Y X} {ε : ℝ} : R.Collapse A x Y → W.Visible A X →
    (∀ᶠ n in atTop, gap X (x n) ≤ ε) → gap X Y ≤ ε
  agree_len {A X Y} : R.action.Core A Y → W.Visible A X →
    ∀ F P, R.Agree A F P X Y (len X)
  exists_agree_thin {A Y} : R.action.Core A Y →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃z y : Z G⦄ ⦃X : W.G.Cut⦄ ⦃F P : Profile G⦄,
        W.Visible A X → X ≤ R.action.tr A Y z →
        F.ThinAt z δ → P.ThinAt y δ →
        R.Agree A F P X (R.action.tr A Y y) ε

 
class KernelRules [W.Strict] (R : Rotor W G) : Prop where
  amplify {T : Kernel W G} {A} : T.Input R → W.Neutral A →
    0 < W.r A → (T.amplify A).Input R
  amplifyRight {T : Kernel W G} {A} : T.Input R → W.Neutral A →
    0 < W.r A → (T.amplifyRight A).Input R

  map {T : Kernel W G} {B f} : T.Input R → W.Integral T.obj B f →
    f.Iso → W.Neutral B → (T.map B f).Input R
  tag {T : Kernel W G} : T.Input R → ∀ r, (T.tag r).Input R
  core {T : Kernel W G} : T.Input R →
    ∀ P, R.action.Core T.obj (T.ker P)
  tr_ker {T : Kernel W G} : T.Input R →
    ∀ P z, R.action.tr T.obj (T.ker P) z = T.ker (P.rt z)
  collapse {T : Kernel W G} : T.Input R →
    ∀ M P : Profile G,
      R.Collapse T.obj (fun n => T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))) (T.ker (M + P))
  agree_zero {T : Kernel W G} {F P D Q : Profile G} : T.Input R →
    (∀ (θ x y : Z G), 0 < P x → 0 < F (x * θ) → 0 < Q y →
      (x * θ).R * (F (x * θ) + P x) + (y * θ).R * Q y ≤ (y * θ).R * D (y * θ)) →
    R.Agree T.obj F P (T.ker D) (T.ker Q) 0

 
class GainRules (R : Rotor W G) : Prop where
  gain {T A F P X Y D} : R.Agree A F P X Y D → Kernel.Normal T R → F.Lsc →
    R.Gain T A F X (W.cyl T.obj A (T.ker P) Y)
      (D * (P.mass + F.height * (kappa G).real P.support))
  gain_full {T A} : Kernel.Normal T R → W.Neutral A →
    ∀ F X, R.Gain T A F X (W.η.ob (T.obj * A)).full 0

  inf {T A F X U V L M} : R.Gain T A F X U L → R.Gain T A F X V M →
    R.Gain T A F X (U ⊓ V) (L + M)
  gain_closed (T A F X L) : IsClosed {U | R.Gain T A F X U L}
  bound {T A F X U L Y} : R.Gain T A F X U L → W.Reg (T.obj * A) Y →
    Y ≤ W.cyl T.obj A (T.ker F) X →
    W.deg (T.obj * A) Y + F.comass * len Y ≤ F.comass * (len U + L)
  clip {T A F X U L Y} : R.Gain T A F X U L → W.Reg (T.obj * A) Y →
    Y ≤ W.cyl T.obj A (T.ker F) X → W.Clear (T.obj * A) U →
    W.deg (T.obj * A) Y + F.comass * len Y ≤
      W.deg (T.obj * A) (Y ⊓ U) + F.comass * (len (Y ⊓ U) + L)
  nonpos {T : Kernel W G} {F : Profile G} {Y} : T.Normal R → F.Lsc →
    W.Reg T.obj Y → Y ≤ T.ker F →
    W.deg T.obj Y + F.comass * len Y ≤ 0

 
class FocusRules (R : Rotor W G) : Prop where
  exists_focus {T : Kernel W G} : T.Normal R → 0 < T.width →
    ∀ (z : Z G) (ε : ℝ), 0 < ε →
      ∃ F, T.GoodFocus F z (W.η.ob T.obj).full ε
  exists_focus_mask [Scaling R.action] {T : Kernel W G} {P : Profile G} :
    T.Normal R → P.mass < T.width → P.Lsc → W.Reg T.obj (T.ker P) →
    ∀ (z : Z G) (ε : ℝ), 0 < ε →
      ∃ F, T.GoodFocus F z (W.η.ob T.obj).full ε ∧
        ∀ᶠ n in atTop, T.GoodFocus F z (T.ker (P.rt (Z.tau (-n)))) ε

instance (priority := low) {W : Coh} [W.Core] {G : QGroup} {R : Rotor W G} [h : R.ActionRules] : R.action.Basic := h.basic
end Rotor

 
namespace Rotor
export ActionRules (orbit_of_cancellation)
export GainRules (gain_closed)
namespace Collapse
export ActionRules (cyl gap_le)
end Collapse
namespace Agree
export GainRules (gain)
end Agree
namespace Gain
export GainRules (inf bound clip)
end Gain
end Rotor
end Conjectures.Bsd.RadcomC08Spine
namespace Conjectures.Bsd.SeedC08.CoreAction.Core
export Conjectures.Bsd.RadcomC08Spine.Rotor.ActionRules (collapse_tr agree_len exists_agree_thin)
end Conjectures.Bsd.SeedC08.CoreAction.Core
namespace Conjectures.Bsd.RadcomC08Spine
namespace Kernel.Input
export Rotor.KernelRules (amplify amplifyRight map tag core tr_ker collapse agree_zero)
end Kernel.Input
namespace Kernel.Normal
export Rotor.GainRules (gain_full nonpos)
export Rotor.FocusRules (exists_focus exists_focus_mask)
end Kernel.Normal
end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
namespace C08

 
class CoreTheory : Prop where
  action {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.ActionRules
  kernel {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.KernelRules
  gain {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.GainRules
  focus {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.FocusRules

instance {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] [h : CoreTheory] : R.ActionRules := h.action R
instance {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] [h : CoreTheory] : R.KernelRules := h.kernel R
instance {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] [h : CoreTheory] : R.GainRules := h.gain R
instance {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] [h : CoreTheory] : R.FocusRules := h.focus R
end C08
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory
def VisibleSeq (W : Coh) (A : W.C.Ob) (x : ℝ → W.G.Cut) : Prop :=
  ∀ n, W.Visible A (x n)
end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory

variable {W : Coh} {G : QGroup}

namespace Rotor

variable (R : Rotor W G)

 
def ulen {C : Sheet} [C.Length] (u : Ultrafilter ℝ) (x : ℝ → C.Cut) : ℝ :=
  limUnder u.toFilter (fun n => len (x n))

 
def ugap {C : Sheet} [C.Length] (u : Ultrafilter ℝ) (x y : ℝ → C.Cut) : ℝ :=
  ulen u x - ulen u (x ⊓ y)

 
def disc (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  b * ugap g.U x y - R.leak g b A x y

 
def surplus (W : Coh) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y

 
def Relay (g : Germ R.rotation) (L b : ℝ) (A : W.C.Ob) (x y x' y' : ℝ → W.G.Cut) : Prop :=
  Tendsto (fun i =>
    let p := i.2.1
    (R.eval p i.2.2).gap
      ((R.down p L b A).map (R.spec p L A (x i.1) ⊓ R.spec p L A (y i.1)))
      (R.spec p b A (x' i.1) ⊓ R.spec p b A (y' i.1))
      / pWeight p.val)
    g.u.toFilter (𝓝 0)

 
def cylSeq (W : Coh) (A B : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ → W.G.Cut :=
  fun n => W.cyl A B (x n) (y n)

 
class Atlas where
  Lat (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) : Type 1
  [rank (g b A) : RankLat (Lat g b A)]
  pin (g b A) (x : ℝ → W.G.Cut) : Lat g b A
  shorter {g L A} (b : ℝ) : Lat g L A → Lat g b A
  pin_mono (g) {b A x y} : 0 < b → W.VisibleSeq A x → W.VisibleSeq A y →
    x ≤ y → pin g b A x ≤ pin g b A y
  pin_full (g) {b A} : 0 < b → W.Bundle A →
    pin g b A (fun _ => (W.η.ob A).full) = ⊤
  len_pin (g) {b A x} : 0 < b → W.VisibleSeq A x →
    len (pin g b A x) = b * ulen g.U x
  gap_pin (g) {b A x y} : 0 < b → W.VisibleSeq A x → W.VisibleSeq A y →
    gap (pin g b A x) (pin g b A y) = R.leak g b A x y
  shorter_pin (g) {b L A x} : 0 < b → b ≤ L → W.VisibleSeq A x →
    shorter b (pin g L A x) = pin g b A x
  gap_shorter {g b L A} : 0 < b → b ≤ L → W.Bundle A → ∀ U V : Lat g L A,
    gap (shorter b U) (shorter b V) ≤ gap U V
  shorter_sup {g b L A} : 0 < b → b ≤ L → W.Bundle A → ∀ U V : Lat g L A,
    shorter b (U ⊔ V) = shorter b U ⊔ shorter b V
  relay_iff (g) {b L A x y x' y'} : 0 < b → b ≤ L →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq A x' → W.VisibleSeq A y' →
    (R.Relay g L b A x y x' y' ↔
      shorter b (pin g L A x ⊓ pin g L A y) ≤ pin g b A x' ⊓ pin g b A y')

instance {W : Coh} {G : QGroup} {R : Rotor W G} [h : R.Atlas] {g : Germ R.rotation} {b : ℝ} {A : W.C.Ob} : RankLat (h.Lat g b A) := h.rank g b A

 
class Passage : Prop where
  leak_cyl_left (g) {b A B s x y} : 0 < b →
    W.VisibleSeq A s → W.VisibleSeq B x → W.VisibleSeq B y →
    R.leak g b (A * B) (cylSeq W A B s x) (cylSeq W A B s y)
      = (W.r A - ulen g.U s) * R.leak g b B x y
  leak_cyl_right (g) {b A B x y s} : 0 < b →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq B s →
    R.leak g b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      = R.leak g b A x y * (W.r B - ulen g.U s)
  relay_cyl_right {g b L A B x y x' y' s} : 0 < b → b ≤ L →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq A x' → W.VisibleSeq A y' →
    W.VisibleSeq B s → R.Relay g L b A x y x' y' →
    R.Relay g L b (A * B) (cylSeq W A B x s) (cylSeq W A B y s)
      (cylSeq W A B x' s) (cylSeq W A B y' s)
  leak_map (g) {b A B f x y} : 0 < b → W.Neutral A → W.Neutral B →
    W.Integral A B f → f.Mono → W.VisibleSeq A x → W.VisibleSeq A y →
    R.leak g b B (fun n => f.map (x n)) (fun n => f.map (y n)) = R.leak g b A x y
  relay_map {g b L A B f x y x' y'} : 0 < b → b ≤ L → W.Neutral A → W.Neutral B →
    W.Integral A B f → f.Mono →
    W.VisibleSeq A x → W.VisibleSeq A y → W.VisibleSeq A x' → W.VisibleSeq A y' →
    R.Relay g L b A x y x' y' →
    R.Relay g L b B (fun n => f.map (x n)) (fun n => f.map (y n))
      (fun n => f.map (x' n)) (fun n => f.map (y' n))

 
class Audit : Prop where
  disc_const (g) {b A X Y} : 0 < b → W.Visible A X → W.Visible A Y →
    R.disc g b A (fun _ => X) (fun _ => Y) = 0
  disc_cheap (g : Germ R.rotation) {b A x y} : 0 < b → W.Neutral A →
    W.VisibleSeq A x → W.VisibleSeq A y →
    W.Cheap A g.U x → W.Cheap A g.U y →
    R.disc g b A x y = 0
  
 
  lower {b} {u : Ultrafilter ℝ} (N : ℕ) {A : W.C.Ob} (x y : ℕ → ℝ → W.G.Cut) :
    0 < b → u.toFilter ≤ atTop →
    (∀ i < N, ∀ n, W.Reg A (x i n)) → (∀ i < N, ∀ n, W.Reg A (y i n)) →
    ∀ f : Z G → ℝ, Integrable f (kappa G) →
      (∀ g : Germ R.rotation, g.U = u →
        f g.z ≤ ∑ i ∈ Finset.range N, R.disc g b A (x i) (y i)) →
      ∀ s < ∫ z, f z ∂kappa G,
        ∀ᶠ n in u.toFilter, s < ∑ i ∈ Finset.range N, surplus W A (x i n) (y i n)

 
class Fuse : Prop where
  fusion (g) {T : Kernel W G} (P Q D : Profile G) {L b : ℝ} :
    T.Input R → 0 < b → b ≤ L →
    (∀ z, 0 < D z → D z + b / z.R ≤ min (P z + Q z) (L / z.R)) →
    T.Fusion R g P Q D L b

end Rotor
end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology MeasureTheory

namespace C08.CoreTasks

 

def Atlas : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law],
    Nonempty R.Atlas

def Passage : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law],
    R.Passage

def Audit : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law] [R.Atlas],
    R.Audit

def Action : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit],
    R.ActionRules

def Fuse : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Audit],
    R.Fuse

def Kernels : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit] [R.ActionRules] [R.Fuse],
    R.KernelRules

def Gain : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit] [R.ActionRules] [R.Fuse] [R.KernelRules],
    R.GainRules

def Focus : Prop :=
  ∀ (W : Coh) [W.Core] (G : QGroup) (R : Rotor W G) [R.Law]
    [R.Atlas] [R.Passage] [R.Audit] [R.ActionRules] [R.Fuse] [R.KernelRules] [R.GainRules],
    R.FocusRules

theorem coreTheory (atlas : Atlas) (passage : Passage) (audit : Audit)
    (action : Action) (fuse : Fuse) (kernel : Kernels) (gain : Gain) (focus : Focus) :
    CoreTheory := by
  suffices ∀ {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law],
      R.ActionRules ∧ R.KernelRules ∧ R.GainRules ∧ R.FocusRules from
    ⟨fun R _ => (this R).1, fun R _ => (this R).2.1,
     fun R _ => (this R).2.2.1, fun R _ => (this R).2.2.2⟩
  intro W _ G R _
  obtain ⟨_⟩ := atlas W G R
  have := passage W G R
  have := audit W G R
  have a := action W G R
  have := fuse W G R
  have k := kernel W G R
  have d := gain W G R
  exact ⟨a, k, d, focus W G R⟩

end C08.CoreTasks
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C08.Core.AtlasAPI --- -/
namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {A B : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

namespace Rotor

section
variable {C : Sheet} [C.Length]

@[simp] lemma ulen_const (u : Ultrafilter ℝ) (X : C.Cut) :
    ulen u (fun _ => X) = len X :=
  tendsto_const_nhds.limUnder_eq

@[simp] lemma ugap_const (u : Ultrafilter ℝ) (X Y : C.Cut) :
    ugap u (fun _ => X) (fun _ => Y) = gap X Y :=
  congrArg₂ (· - ·) (ulen_const u X) (ulen_const u (X ⊓ Y))

 
def udist (u : Ultrafilter ℝ) (x y : ℝ → C.Cut) : ℝ :=
  ugap u x y + ugap u y x

@[simp] lemma udist_const (u : Ultrafilter ℝ) (X Y : C.Cut) :
    udist u (fun _ => X) (fun _ => Y) = dist X Y := by
  rw [udist, ugap_const, ugap_const]
  rfl

end

end Rotor
end Conjectures.Bsd.RadcomC08Spine

namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {A B : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

namespace Coh
open Rotor

lemma Visible.seq (h : W.Visible A X) : W.VisibleSeq A (fun _ => X) :=
  fun _ => h

namespace VisibleSeq
variable (hx : W.VisibleSeq A x)
include hx

lemma bundle : W.Bundle A := (hx 0).bundle

lemma le : x ≤ fun _ => (W.η.ob A).full :=
  fun n => (hx n).le

lemma inf (hy : W.VisibleSeq A y) : W.VisibleSeq A (x ⊓ y) :=
  fun n => (hx n).inf (hy n)

lemma sup (hy : W.VisibleSeq A y) : W.VisibleSeq A (x ⊔ y) :=
  fun n => (hx n).sup (hy n)

lemma cyl [W.Strict] (hy : W.VisibleSeq B y) :
    W.VisibleSeq (A * B) (cylSeq W A B x y) :=
  fun n => ((hx n).mul hy.bundle.visible_full).sup (hx.bundle.visible_full.mul (hy n))

lemma tendsto_ulen (u : Ultrafilter ℝ) :
    Tendsto (fun n => len (x n)) u.toFilter (𝓝 (ulen u x)) := by
  obtain ⟨_, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc 0 (W.r A))
    (u.map fun n => len (x n))
    (show ∀ᶠ n in u.toFilter, len (x n) ∈ Set.Icc 0 (W.r A) from
      .of_forall fun n => ⟨Cut.len_nonneg _, len_mono (hx.le n)⟩)
  have ht : Tendsto (fun n => len (x n)) u.toFilter _ := h
  rwa [ulen, ht.limUnder_eq]

lemma tendsto_ugap (hy : W.VisibleSeq A y) (u : Ultrafilter ℝ) :
    Tendsto (fun n => gap (x n) (y n)) u.toFilter (𝓝 (ugap u x y)) :=
  (hx.tendsto_ulen u).sub ((hx.inf hy).tendsto_ulen u)

lemma tendsto_udist (hy : W.VisibleSeq A y) (u : Ultrafilter ℝ) :
    Tendsto (fun n => dist (x n) (y n)) u.toFilter (𝓝 (udist u x y)) :=
  (hx.tendsto_ugap hy u).add (hy.tendsto_ugap hx u)

lemma ulen_nonneg (u : Ultrafilter ℝ) : 0 ≤ ulen u x :=
  ge_of_tendsto' (hx.tendsto_ulen u) fun _ => Cut.len_nonneg _

lemma ulen_le (u : Ultrafilter ℝ) : ulen u x ≤ W.r A :=
  le_of_tendsto' (hx.tendsto_ulen u) fun n => len_mono (hx.le n)

lemma ugap_eq_sup (hy : W.VisibleSeq A y) (u : Ultrafilter ℝ) :
    ugap u x y = ulen u (x ⊔ y) - ulen u y :=
  tendsto_nhds_unique ((hx.tendsto_ugap hy u).congr fun n => gap_eq_sup (x n) (y n))
    (((hx.sup hy).tendsto_ulen u).sub (hy.tendsto_ulen u))

end VisibleSeq
end Coh
end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {A B : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

namespace Rotor.Atlas
variable [R.Atlas] (g : Germ R.rotation) {b : ℝ} (hb : 0 < b)
open Conjectures.Bsd.RadcomC08Spine.Rotor.Atlas
include hb

lemma shorter_mono {L : ℝ} (h : b ≤ L) (a : W.Bundle A) :
    Monotone (shorter b : Lat g L A → _) :=
  fun _ _ huv => le_of_gap ((gap_shorter hb h a ..).trans_eq (gap_of_le huv))

lemma pin_bot (a : W.Bundle A) :
    pin g b A (fun _ => ⊥) = ⊥ := by
  rw [← len_eq_zero, len_pin g hb a.visible_bot.seq, ulen_const,
    Cut.len_bot, mul_zero]

lemma len_pin_const (hx : W.Visible A X) :
    len (pin g b A (fun _ => X)) = b * len X := by
  rw [len_pin g hb hx.seq, ulen_const]

variable (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
include hx hy

lemma pin_inf_le : pin g b A (x ⊓ y) ≤ pin g b A x ⊓ pin g b A y :=
  le_inf (pin_mono g hb (hx.inf hy) hx inf_le_left)
         (pin_mono g hb (hx.inf hy) hy inf_le_right)

lemma le_pin_sup : pin g b A x ⊔ pin g b A y ≤ pin g b A (x ⊔ y) :=
  sup_le (pin_mono g hb hx (hx.sup hy) le_sup_left)
         (pin_mono g hb hy (hx.sup hy) le_sup_right)

lemma dist_pin : dist (pin g b A x) (pin g b A y) = R.miss g b A x y := by
  rw [dist_eq_d1, d1_eq, gap_pin g hb hx hy, gap_pin g hb hy hx, miss]

lemma disc_eq_gap_inf :
    R.disc g b A x y =
    gap (pin g b A x ⊓ pin g b A y) (pin g b A (x ⊓ y)) := by
  rw [gap_of_ge (pin_inf_le g hb hx hy), disc,
    ← gap_pin g hb hx hy, gap_eq,
    ugap, len_pin g hb hx, len_pin g hb (hx.inf hy)]
  ring

lemma disc_eq_gap_sup :
    R.disc g b A x y =
    gap (pin g b A (x ⊔ y)) (pin g b A x ⊔ pin g b A y) := by
  rw [gap_of_ge (le_pin_sup g hb hx hy), disc,
    ← gap_pin g hb hx hy, gap_eq_sup,
    hx.ugap_eq_sup hy, len_pin g hb hy, len_pin g hb (hx.sup hy)]
  ring

lemma disc_comm :
    R.disc g b A x y = R.disc g b A y x := by
  rw [disc_eq_gap_inf g hb hx hy, disc_eq_gap_inf g hb hy hx, inf_comm, inf_comm x y]

lemma disc_nonneg : 0 ≤ R.disc g b A x y := by
  rw [disc_eq_gap_inf g hb hx hy]
  exact gap_nonneg ..

lemma disc_mono {L : ℝ} (h : b ≤ L) :
    R.disc g b A x y ≤ R.disc g L A x y := by
  rw [disc_eq_gap_sup g hb hx hy, disc_eq_gap_sup g (hb.trans_le h) hx hy,
    ← shorter_pin g hb h (hx.sup hy), ← shorter_pin g hb h hx,
    ← shorter_pin g hb h hy, ← shorter_sup hb h hx.bundle]
  exact gap_shorter hb h hx.bundle ..

lemma pin_inf (e : R.disc g b A x y = 0) :
    pin g b A (x ⊓ y) = pin g b A x ⊓ pin g b A y := by
  rw [disc_eq_gap_inf g hb hx hy, gap_eq_zero] at e
  exact le_antisymm (pin_inf_le g hb hx hy) e

lemma pin_sup (e : R.disc g b A x y = 0) :
    pin g b A (x ⊔ y) = pin g b A x ⊔ pin g b A y := by
  rw [disc_eq_gap_sup g hb hx hy, gap_eq_zero] at e
  exact le_antisymm e (le_pin_sup g hb hx hy)

lemma leak_nonneg : 0 ≤ R.leak g b A x y := by
  rw [← gap_pin g hb hx hy]
  exact gap_nonneg ..

lemma leak_le_miss : R.leak g b A x y ≤ R.miss g b A x y :=
  le_add_of_nonneg_right (leak_nonneg g hb hy hx)

lemma leak_le : R.leak g b A x y ≤ b * ugap g.U x y :=
  sub_nonneg.mp (disc_nonneg g hb hx hy)

lemma miss_le : R.miss g b A x y ≤ b * udist g.U x y := by
  rw [udist, mul_add]
  exact add_le_add (leak_le g hb hx hy) (leak_le g hb hy hx)

lemma gap_pin_le : gap (pin g b A x) (pin g b A y) ≤ b * ugap g.U x y :=
  (gap_pin g hb hx hy).trans_le (leak_le g hb hx hy)

lemma dist_pin_le : dist (pin g b A x) (pin g b A y) ≤ b * udist g.U x y :=
  (dist_pin g hb hx hy).trans_le (miss_le g hb hx hy)

lemma pin_eq_of_close
    (h : Tendsto (fun n => dist (x n) (y n)) g.U.toFilter (𝓝 0)) :
    pin g b A x = pin g b A y := by
  have hh := dist_pin_le g hb hx hy
  rw [tendsto_nhds_unique (hx.tendsto_udist hy g.U) h, mul_zero] at hh
  exact dist_le_zero.mp hh

lemma disc_eq_of_close {x' y'} (hx' : W.VisibleSeq A x') (hy' : W.VisibleSeq A y')
    (ex : Tendsto (fun n => dist (x n) (x' n)) g.U.toFilter (𝓝 0))
    (ey : Tendsto (fun n => dist (y n) (y' n)) g.U.toFilter (𝓝 0)) :
    R.disc g b A x y = R.disc g b A x' y' := by
  rw [disc_eq_gap_inf g hb hx hy, disc_eq_gap_inf g hb hx' hy',
    pin_eq_of_close g hb hx hx' ex, pin_eq_of_close g hb hy hy' ey,
    pin_eq_of_close g hb (hx.inf hy) (hx'.inf hy')]
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_inf_le (x n) (y n) (x' n) (y' n))
  simpa using ex.add ey

lemma dist_pin_le_of_bound {d : ℝ}
    (h : ∀ᶠ n in g.U.toFilter, dist (x n) (y n) ≤ d) :
    dist (pin g b A x) (pin g b A y) ≤ b * d :=
  (dist_pin_le g hb hx hy).trans <| mul_le_mul_of_nonneg_left
    (le_of_tendsto (hx.tendsto_udist hy g.U) h) hb.le

omit hx hy

lemma tendsto_pin_const {ι : Type*} {l : Filter ι} {v : ι → W.G.Cut}
    (hv : ∀ i, W.Visible A (v i)) (hX : W.Visible A X) (ht : Tendsto v l (𝓝 X)) :
    Tendsto (fun i => pin g b A (fun _ => v i)) l (𝓝 (pin g b A (fun _ => X))) := by
  have h i := dist_pin_le g hb (hv i).seq hX.seq
  simp only [udist_const] at h
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact squeeze_zero (fun _ => dist_nonneg) h (by simpa using ht.const_mul b)

lemma tendsto_disc_const {ι : Type*} {l : Filter ι} {v w : ι → W.G.Cut}
    (hv : ∀ i, W.Visible A (v i)) (hw : ∀ i, W.Visible A (w i))
    (hX : W.Visible A X) (hY : W.Visible A Y) (tv : Tendsto v l (𝓝 X)) (tw : Tendsto w l (𝓝 Y)) :
    Tendsto (fun i => R.disc g b A (fun _ => v i) (fun _ => w i)) l
      (𝓝 (R.disc g b A (fun _ => X) (fun _ => Y))) := by
  rw [disc_eq_gap_inf g hb hX.seq hY.seq]
  apply Tendsto.congr (fun i => (disc_eq_gap_inf g hb (hv i).seq (hw i).seq).symm)
  exact ((tendsto_pin_const g hb hv hX tv).inf_nhds (tendsto_pin_const g hb hw hY tw)).gap
    (tendsto_pin_const g hb (fun i => (hv i).inf (hw i)) (hX.inf hY) (tv.inf_nhds tw))

section Audit
variable [R.Audit]

lemma pin_const_inf (hX : W.Visible A X) (hY : W.Visible A Y) :
    pin g b A (fun _ => X ⊓ Y) = pin g b A (fun _ => X) ⊓ pin g b A (fun _ => Y) :=
  pin_inf g hb hX.seq hY.seq (Audit.disc_const g hb hX hY)

lemma pin_const_sup (hX : W.Visible A X) (hY : W.Visible A Y) :
    pin g b A (fun _ => X ⊔ Y) = pin g b A (fun _ => X) ⊔ pin g b A (fun _ => Y) :=
  pin_sup g hb hX.seq hY.seq (Audit.disc_const g hb hX hY)

omit [R.Atlas] in
lemma leak_const (hX : W.Visible A X) (hY : W.Visible A Y) :
    R.leak g b A (fun _ => X) (fun _ => Y) = b * gap X Y := by
  have h := Audit.disc_const g hb hX hY
  rw [disc, ugap_const, sub_eq_zero] at h
  exact h.symm

lemma gap_pin_const (hX : W.Visible A X) (hY : W.Visible A Y) :
    gap (pin g b A (fun _ => X)) (pin g b A (fun _ => Y)) = b * gap X Y :=
  (gap_pin g hb hX.seq hY.seq).trans (leak_const g hb hX hY)

omit [R.Atlas] in
lemma disc_cheap (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    (a : W.Neutral A) (cx : W.Cheap A atTop x) (cy : W.Cheap A atTop y) :
    R.disc g b A x y = 0 :=
  Audit.disc_cheap g hb a hx hy
    (Tendsto.mono_left cx g.U_le)
    (Tendsto.mono_left cy g.U_le)

end Audit
end Rotor.Atlas
end Conjectures.Bsd.RadcomC08Spine

end
