import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

noncomputable section

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.RadcomMegaC07C08

namespace Conjectures.Bsd.C08AlgebraProof

/-! ## Elementary profile and kernel facts -/

private lemma zR_mul {G : QGroup} (x y : Z G) : (x * y).R = x.R * y.R := by
  simp [Z.R, Real.exp_add]

private lemma zR_inv {G : QGroup} (x : Z G) : x⁻¹.R = x.R⁻¹ := by
  have h : x.R * x⁻¹.R = 1 := by
    rw [← zR_mul, mul_inv_cancel]
    simp [Z.R]
  have h' : x⁻¹.R * x.R = 1 := by simpa [mul_comm] using h
  exact eq_inv_of_mul_eq_one_left h'

private lemma profile_mass_zero {G : QGroup} : (0 : Profile G).mass = 0 := by
  simp [Profile.mass]

private lemma profile_mass_add {G : QGroup} (P Q : Profile G) :
    (P + Q).mass = P.mass + Q.mass := by
  unfold Profile.mass
  rw [← integral_add P.integrable Q.integrable]
  rfl

private lemma profile_mass_sub_of_le {G : QGroup} {P Q : Profile G} (h : Q ≤ P) :
    (P - Q).mass = P.mass - Q.mass := by
  unfold Profile.mass
  rw [← integral_sub P.integrable Q.integrable]
  apply integral_congr_ae
  filter_upwards with z
  exact Profile.sub_apply_of_le h z

private lemma profile_dist_add_sub {G : QGroup} (P Q : Profile G) :
    dist P Q = (Q - P).mass + (P - Q).mass := by
  unfold Profile.mass
  rw [Profile.dist_eq, ← integral_add (Q - P).integrable (P - Q).integrable]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.add_apply, Profile.sub_apply]
  rcases le_total (P z) (Q z) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right (by linarith : P z - Q z ≤ 0)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (by linarith : Q z - P z ≤ 0),
      max_eq_left (sub_nonneg.mpr h)]
    ring

private lemma profile_dist_of_le {G : QGroup} {P Q : Profile G} (h : Q ≤ P) :
    dist P Q = P.mass - Q.mass := by
  rw [profile_dist_add_sub]
  have hzero : (Q - P : Profile G) = 0 := by
    apply Profile.ext
    intro z
    rw [Profile.sub_apply, Profile.zero_apply, max_eq_right]
    exact sub_nonpos.mpr (h z)
  rw [hzero, profile_mass_zero, zero_add, profile_mass_sub_of_le h]

private lemma kernel_ker_le {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic)
    (P : Profile G) : T.ker P ≤ (W.η.ob T.obj).full :=
  (hT.visible P).le

private lemma kernel_ker_zero {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic) :
    T.ker 0 = (W.η.ob T.obj).full := by
  apply eq_of_len_eq (kernel_ker_le hT 0)
  rw [hT.len_ker 0, profile_mass_zero, sub_zero, max_eq_left hT.width_nonneg, ← hT.rank]
  rfl

private lemma kernel_ker_anti {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic)
    {P Q : Profile G} (h : P ≤ Q) : T.ker Q ≤ T.ker P := by
  have hsup : P ⊔ Q = Q := sup_eq_right.mpr h
  have hs := hT.ker_sup P Q
  rw [hsup] at hs
  rw [hs]
  exact inf_le_left

private lemma sub_max_sub (a b : ℝ) (hb : 0 ≤ b) :
    max a 0 - max (a - b) 0 = min b (max a 0) := by
  obtain ha | ha := le_total a 0
  · rw [max_eq_right ha, max_eq_right (sub_nonpos.mpr (ha.trans hb)), min_eq_right hb,
      sub_zero]
  · rcases le_total a b with hab | hba
    · rw [max_eq_left ha, max_eq_right (sub_nonpos.mpr hab), min_eq_right hab, sub_zero]
    · rw [max_eq_left ha, max_eq_left (sub_nonneg.mpr hba), min_eq_left hba,
        sub_sub_cancel]

private lemma kernel_gap_eq {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic)
    (P Q : Profile G) :
    gap (T.ker P) (T.ker Q) =
      T.ρ * min (Q - P).mass (max (T.width - P.mass) 0) := by
  have hsup : P ⊔ Q = P + (Q - P) := by
    apply Profile.ext
    intro z
    rw [Profile.add_apply, Profile.sub_apply, Profile.sup_apply]
    rcases le_total (P z) (Q z) with h | h
    · rw [sup_eq_right.mpr h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
    · rw [sup_eq_left.mpr h, max_eq_right (sub_nonpos.mpr h), add_zero]
  unfold gap
  rw [← hT.ker_sup P Q, hT.len_ker P, hT.len_ker (P ⊔ Q), hsup, profile_mass_add]
  have hsub : T.width - (P.mass + (Q - P).mass) =
      (T.width - P.mass) - (Q - P).mass := by ring
  rw [hsub]
  calc
    T.ρ * max (T.width - P.mass) 0 -
        T.ρ * max (T.width - P.mass - (Q - P).mass) 0 =
      T.ρ * (max (T.width - P.mass) 0 -
        max (T.width - P.mass - (Q - P).mass) 0) := by ring
    _ = T.ρ * min (Q - P).mass (max (T.width - P.mass) 0) := by
      rw [sub_max_sub _ _ (Q - P).mass_nonneg]

private lemma kernel_gap_le {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic)
    (P Q : Profile G) : gap (T.ker P) (T.ker Q) ≤ T.ρ * (Q - P).mass := by
  rw [kernel_gap_eq hT]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hT.ρ_pos.le

private lemma kernel_dist_le {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic)
    (P Q : Profile G) : dist (T.ker P) (T.ker Q) ≤ T.ρ * dist P Q := by
  rw [Sheet.Cut.dist_eq]
  change gap (T.ker P) (T.ker Q) + gap (T.ker Q) (T.ker P) ≤ T.ρ * dist P Q
  rw [profile_dist_add_sub, mul_add]
  exact add_le_add (kernel_gap_le hT P Q) (kernel_gap_le hT Q P)

private lemma kernel_lipschitz {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic) :
    LipschitzWith ⟨T.ρ, hT.ρ_pos.le⟩ T.ker :=
  LipschitzWith.of_dist_le_mul (kernel_dist_le hT)

private lemma kernel_continuous {W : Coh} {G : QGroup} {T : Kernel W G} (hT : T.Basic) :
    Continuous T.ker :=
  (kernel_lipschitz hT).continuous

private lemma profile_mass_tendsto {G : QGroup} {p : ℕ → Profile G} {P : Profile G}
    (hm : Monotone p) (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => (p n).mass) atTop (𝓝 P.mass) := by
  have hle : ∀ n z, (p n) z ≤ P z := by
    intro n z
    have hev : ∀ᶠ m in atTop, (p n) z ≤ (p m) z :=
      eventually_atTop.mpr ⟨n, fun m hnm => hm hnm z⟩
    exact ge_of_tendsto (hl z) hev
  unfold Profile.mass
  exact tendsto_integral_of_dominated_convergence (fun z => P z)
    (fun n => (p n).measurable.aestronglyMeasurable)
    P.integrable
    (fun n => Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg ((p n).nonneg z)]
      exact hle n z)
    (Eventually.of_forall hl)

/-! ## Rectangle calculus for ranked sheets -/

private lemma cut_mul_mono_left {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V W : C.Cut} (h : U ≤ V) : U * W ≤ V * W := by
  have hs := Rectangle.sup_mul U V W
  rw [sup_eq_right.mpr h] at hs
  exact sup_eq_right.mp hs.symm

private lemma cut_mul_mono_right {C : Sheet} [C.Tensor] [C.Rectangle]
    {U V W : C.Cut} (h : V ≤ W) : U * V ≤ U * W := by
  have hs := Rectangle.mul_sup U V W
  rw [sup_eq_right.mpr h] at hs
  exact sup_eq_right.mp hs.symm

private lemma cut_mul_mono {C : Sheet} [C.Tensor] [C.Rectangle]
    {U U' V V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') : U * V ≤ U' * V' :=
  (cut_mul_mono_left hu).trans (cut_mul_mono_right hv)

private lemma cut_mul_le_full {C : Sheet} [C.Tensor] [C.Rectangle]
    {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * V ≤ (X * Y).full := by
  rw [Rectangle.full_mul]
  exact cut_mul_mono hu hv

private lemma im_right {C : Sheet} [C.Tensor] [C.Rectangle] (f : C.Arr) (Z : C.Ob) :
    (f * Z.id).im = f.im * Z.full := by
  unfold Arr.im
  rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl,
    Ob.src_id, Ob.map_id, inf_idem]

private lemma ker_right {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle]
    (f : C.Arr) {Z : C.Ob} (hZ : Z.Flat) :
    (f * Z.id).ker = f.ker * Z.full := by
  have e : Exact (f.src.incl f.ker) f := ⟨Ob.tgt_incl .., Ob.im_incl f.ker_le_full⟩
  rw [← (hZ e).eq, im_right, e.eq]

private lemma inf_mul_cut_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength]
    {X Y : C.Ob} {U V W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V) * W = U * W ⊓ V * W := by
  have hle : (U ⊓ V) * W ≤ U * W ⊓ V * W :=
    le_inf (cut_mul_mono_left inf_le_left) (cut_mul_mono_left inf_le_right)
  have hval := len_val (U * W) (V * W)
  rw [← Rectangle.sup_mul, ProductLength.len_mul (sup_le hu hv) hw,
    ProductLength.len_mul hu hw, ProductLength.len_mul hv hw] at hval
  have hval0 := congrArg (· * len W) (len_val U V)
  have hlen : len (U * W ⊓ V * W) = len ((U ⊓ V) * W) := by
    rw [ProductLength.len_mul (inf_le_left.trans hu) hw]
    linarith
  by_contra hne
  exact (strictMono_len (lt_of_le_of_ne hle hne)).ne hlen.symm

private lemma swap_mono {C : Sheet} [C.Tensor] (X Y : C.Ob) : (X.swap Y).Mono := by
  apply Arr.mono_of_left_inv (g := Y.swap X)
  have h := Tensor.braid_braid (C := C) Y X
  have hs := (Tensor.braid_on (C := C) X Y).src
  change (Tensor.braid Y X).comp (Tensor.braid X Y) = (Tensor.braid X Y).src.id
  rw [h, hs]

private lemma mul_inf_cut_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength]
    {X Y : C.Ob} {U V W : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    U * (V ⊓ W) = U * V ⊓ U * W := by
  have hm : (Y.swap X).Mono := swap_mono Y X
  rw [← Rectangle.map_swap (X := Y) (Y := X) (U := V ⊓ W) (V := U)
    (inf_le_left.trans hv) hu]
  rw [← Rectangle.map_swap (X := Y) (Y := X) (U := V) (V := U) hv hu,
    ← Rectangle.map_swap (X := Y) (Y := X) (U := W) (V := U) hw hu]
  rw [inf_mul_cut_ranked hv hw hu, hm.map_inf]

private lemma im_mul {C : Sheet} [C.Tensor] [C.Rectangle] (f g : C.Arr) :
    (f * g).im = f.im * g.im := by
  unfold Arr.im
  rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]

private lemma map_mul_cross_eq {C : Sheet} [C.Tensor] [C.Rectangle]
    {f g : C.Arr} {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f * g).map (obCross f.src g.src U V) =
      f.map U * g.im ⊔ f.im * g.map V := by
  unfold obCross
  rw [Arr.map_sup, Rectangle.map_mul hu le_rfl, Rectangle.map_mul le_rfl hv]
  rfl

private lemma cross_le_full {C : Sheet} [C.Tensor] [C.Rectangle]
    {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    obCross X Y U V ≤ (X * Y).full := by
  unfold obCross
  rw [Rectangle.full_mul]
  exact sup_le (cut_mul_mono_left hu) (cut_mul_mono_right hv)

private lemma cross_mono {C : Sheet} [C.Tensor] [C.Rectangle]
    (X Y : C.Ob) {U U' V V' : C.Cut} (hu : U ≤ U') (hv : V ≤ V') :
    obCross X Y U V ≤ obCross X Y U' V' :=
  sup_le_sup (cut_mul_mono_left hu) (cut_mul_mono_right hv)

private lemma map_swap_cross {C : Sheet} [C.Tensor] [C.Rectangle]
    {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (obCross X Y U V) = obCross Y X V U := by
  unfold obCross
  rw [Arr.map_sup, Rectangle.map_swap hu le_rfl, Rectangle.map_swap le_rfl hv, sup_comm]

private lemma map_mul_cross_le {C : Sheet} [C.Tensor] [C.Rectangle]
    {f g : C.Arr} {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f * g).map (obCross f.src g.src U V) ≤
      obCross f.tgt g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross_eq hu hv]
  exact sup_le_sup (cut_mul_mono_right g.im_le_full) (cut_mul_mono_left f.im_le_full)

private lemma eta_ob_mul (W : Coh) [W.Strict] (X Y : W.C.Ob) :
    W.η.ob (X * Y) = W.η.ob X * W.η.ob Y := by
  have hsm : W.η.StrictMul := (inferInstance : W.η.Strict).toStrictMul
  have hid : W.η.split X Y = (W.η.ob X * W.η.ob Y).id :=
    hsm.split_id X Y (Map.Total.all X) (Map.Total.all Y)
  have h_on := (Map.splits (F := W.η)).split_on X Y
  have hid' : (Map.splits (F := W.η)).split X Y = (W.η.ob X * W.η.ob Y).id := by
    simpa only [Map.split] using hid
  rw [hid'] at h_on
  exact h_on.src.symm

private instance profileBox_nonempty {G : QGroup} (P : Profile G) :
    Nonempty (KernelExt.ProfileBox P) :=
  ⟨{ left := 0, right := 0, rect := by
      intro x y hx hy
      exact absurd hx (lt_irrefl (0 : ℝ)) }⟩

private lemma diag_le_rect {W : Coh} [W.Metric] {G : QGroup} {T S : Kernel W G}
    {P F H : Profile G} (h : P.Rect F H) :
    KernelExt.diag T S P ≤ KernelExt.rect T S F H :=
  ciInf_le (by bddDefault) (⟨F, H, h⟩ : KernelExt.ProfileBox P)

private lemma le_diag {W : Coh} [W.Metric] {G : QGroup} {T S : Kernel W G}
    {P : Profile G} {X : W.G.Cut}
    (h : ∀ ⦃F H⦄, P.Rect F H → X ≤ KernelExt.rect T S F H) :
    X ≤ KernelExt.diag T S P := by
  exact le_ciInf (fun b : KernelExt.ProfileBox P => h b.rect)

private lemma rect_le_mul_full {W : Coh} [W.Strict] {G : QGroup} {T S : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) (F H : Profile G) :
    KernelExt.rect T S F H ≤ ((W.η.ob T.obj) * (W.η.ob S.obj)).full := by
  rw [KernelExt.rect, cohCyl]
  exact cross_le_full (kernel_ker_le hT F) (kernel_ker_le hS H)

private lemma rect_le_full {W : Coh} [W.Strict] {G : QGroup} {T S : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) (F H : Profile G) :
    KernelExt.rect T S F H ≤ (W.η.ob (T.obj * S.obj)).full := by
  rw [eta_ob_mul W T.obj S.obj]
  exact rect_le_mul_full hT hS F H

private lemma diag_le {W : Coh} [W.Strict] [W.Metric] {G : QGroup} {T S : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) (P : Profile G) :
    KernelExt.diag T S P ≤ (W.η.ob (T.obj * S.obj)).full := by
  let b : KernelExt.ProfileBox P :=
    ⟨0, 0, by intro x y hx hy; exact absurd hx (lt_irrefl (0 : ℝ))⟩
  exact (diag_le_rect (T := T) (S := S) b.rect).trans (rect_le_full hT hS 0 0)

private lemma zero_rect {G : QGroup} {F H : Profile G}
    (r : (0 : Profile G).Rect F H) : F = 0 ∨ H = 0 := by
  by_cases h : ∃ x, 0 < F x
  · obtain ⟨x, hx⟩ := h
    right
    apply Profile.ext
    intro y
    refine le_antisymm ?_ (H.nonneg y)
    by_contra! hy
    have he := r hx hy
    rw [Profile.zero_apply, mul_zero] at he
    exact (add_pos (mul_pos x.R_pos hx) (mul_pos y.R_pos hy)).not_ge he
  · push_neg at h
    left
    apply Profile.ext
    intro x
    exact le_antisymm (h x) (F.nonneg x)

private lemma diag_zero {W : Coh} [W.Strict] [W.Metric] {G : QGroup} {T S : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) :
    KernelExt.diag T S 0 = (W.η.ob (T.obj * S.obj)).full := by
  apply le_antisymm (diag_le hT hS 0)
  apply le_diag
  intro F H r
  rcases zero_rect r with hF | hH
  · subst F
    have hrect : KernelExt.rect T S 0 H = (W.η.ob (T.obj * S.obj)).full := by
      unfold KernelExt.rect cohCyl obCross
      rw [eta_ob_mul W T.obj S.obj, Rectangle.full_mul, kernel_ker_zero hT,
        sup_eq_left.mpr (cut_mul_mono_right (kernel_ker_le hS H))]
    rw [hrect]
  · subst H
    have hrect : KernelExt.rect T S F 0 = (W.η.ob (T.obj * S.obj)).full := by
      unfold KernelExt.rect cohCyl obCross
      rw [eta_ob_mul W T.obj S.obj, Rectangle.full_mul, kernel_ker_zero hS,
        sup_eq_right.mpr (cut_mul_mono_left (kernel_ker_le hT F))]
    rw [hrect]

private lemma diag_antitone {W : Coh} [W.Strict] [W.Metric] {G : QGroup} {T S : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) {P Q : Profile G} (h : P ≤ Q) :
    KernelExt.diag T S Q ≤ KernelExt.diag T S P := by
  apply le_diag
  intro F H r
  apply diag_le_rect (T := T) (S := S) (P := Q)
  intro x y hx hy
  exact (r hx hy).trans (mul_le_mul_of_nonneg_left (h _) y.R_pos.le)

private lemma rect_rev {G : QGroup} {P F H : Profile G} (r : P.Rect F H) :
    P.rev.Rect H F := by
  intro x y hx hy
  have hxy : (y * x⁻¹)⁻¹ = x * y⁻¹ := by group
  have hr := r hy hx
  calc
    x.R * H x + y.R * F y = y.R * F y + x.R * H x := by ring
    _ ≤ x.R * P (x * y⁻¹) := hr
    _ = y.R * (P.rev (y * x⁻¹)) := by
      rw [Profile.rev_apply, hxy]
      have hR : y.R * (x * y⁻¹).R = x.R := by
        rw [zR_mul, zR_inv]
        field_simp [(Z.R_pos y).ne']
      rw [← mul_assoc, hR]

private lemma epi_map_mul_cross {C : Sheet} [C.Tensor] [C.Rectangle]
    {f g : C.Arr} {U V : C.Cut} (hf : f.Epi) (hg : g.Epi)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f * g).map (obCross f.src g.src U V) =
      obCross f.tgt g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross_eq hu hv]
  unfold obCross
  rw [show f.im = f.tgt.full from hf, show g.im = g.tgt.full from hg]

private lemma arr_comap_iInf {C : Sheet} [C.Length] [C.Complete] {ι : Type*} [Nonempty ι] (f : C.Arr)
    (x : ι → C.Cut) : f.comap (⨅ i, x i) = ⨅ i, f.comap (x i) := by
  apply le_antisymm
  · exact le_ciInf fun i => f.comap_mono (ciInf_le (by bddDefault) i)
  · have hW : (⨅ i, f.comap (x i)) ≤ f.src.full :=
      (ciInf_le (by bddDefault) (Classical.arbitrary ι)).trans (f.comap_le_full _)
    rw [← f.map_le_iff_le_comap hW]
    refine le_ciInf fun i => ?_
    calc
      f.map (⨅ j, f.comap (x j)) ≤ f.map (f.comap (x i)) :=
        f.map_mono (ciInf_le (by bddDefault) i)
      _ = f.im ⊓ x i := f.map_comap (x i)
      _ ≤ x i := inf_le_right

private lemma mono_map_iInf {C : Sheet} [C.Length] [C.Complete] {ι : Type*} [Nonempty ι]
    {f : C.Arr} (hm : f.Mono) (x : ι → C.Cut) (hx : ∀ i, x i ≤ f.src.full) :
    f.map (⨅ i, x i) = ⨅ i, f.map (x i) := by
  apply le_antisymm
  · exact le_ciInf fun i => f.map_mono (ciInf_le (by bddDefault) i)
  · have hE : (⨅ i, f.map (x i)) ≤ f.im :=
      (ciInf_le (by bddDefault) (Classical.arbitrary ι)).trans (f.map_le_im _)
    have hcomap : f.comap (⨅ i, f.map (x i)) = ⨅ i, x i := by
      rw [arr_comap_iInf]
      exact iInf_congr fun i => hm.comap_map (hx i)
    apply le_of_eq
    calc
      (⨅ i, f.map (x i)) = f.im ⊓ (⨅ i, f.map (x i)) :=
        (inf_eq_right.mpr hE).symm
      _ = f.map (f.comap (⨅ i, f.map (x i))) := (f.map_comap _).symm
      _ = f.map (⨅ i, x i) := by rw [hcomap]

private lemma iso_mul_mono {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.Ranked] [C.ProductLength] {f g : C.Arr} (hf : f.Iso) (hg : g.Iso) :
    (f * g).Mono := by
  apply Arr.mono_of_le
  rw [Tensor.src_mul, ← Ob.len_full, Rectangle.full_mul,
    ProductLength.len_mul le_rfl le_rfl]
  apply le_of_eq
  calc
    f.src.rk * g.src.rk = f.tgt.rk * g.tgt.rk := by rw [hf.rk_eq, hg.rk_eq]
    _ = len ((f * g).im) := by
      rw [im_mul, show f.im = f.tgt.full from hf.2, show g.im = g.tgt.full from hg.2,
        ProductLength.len_mul le_rfl le_rfl]
      rfl
    _ = len (f * g) := by rw [Arr.len_im]

private lemma diag_map_iso {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S T' S' : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) (hT' : T'.Basic) (hS' : S'.Basic)
    {f g : W.G.Arr}
    (hf : Arr.On f (W.η.ob T.obj) (W.η.ob T'.obj)) (hi : f.Iso)
    (hk : ∀ P, f.map (T.ker P) = T'.ker P)
    (hg : Arr.On g (W.η.ob S.obj) (W.η.ob S'.obj)) (hj : g.Iso)
    (hl : ∀ P, g.map (S.ker P) = S'.ker P) (P : Profile G) :
    (f * g).map (KernelExt.diag T S P) = KernelExt.diag T' S' P := by
  have hm : (f * g).Mono := iso_mul_mono hi hj
  have hbound : ∀ b : KernelExt.ProfileBox P,
      KernelExt.rect T S b.left b.right ≤ (f * g).src.full := by
    intro b
    calc
      KernelExt.rect T S b.left b.right ≤ (W.η.ob (T.obj * S.obj)).full :=
        rect_le_full hT hS _ _
      _ = ((W.η.ob T.obj) * (W.η.ob S.obj)).full := by rw [eta_ob_mul W T.obj S.obj]
      _ = (f.src * g.src).full := by rw [hf.src, hg.src]
      _ = (f * g).src.full := by rw [Tensor.src_mul]
  rw [KernelExt.diag, mono_map_iInf hm (fun b : KernelExt.ProfileBox P =>
    KernelExt.rect T S b.left b.right) hbound, KernelExt.diag]
  apply iInf_congr
  intro b
  have he := epi_map_mul_cross (f := f) (g := g) (U := T.ker b.left) (V := S.ker b.right)
    hi.2 hj.2
    (by rw [hf.src]; exact kernel_ker_le hT b.left)
    (by rw [hg.src]; exact kernel_ker_le hS b.right)
  simpa [KernelExt.rect, cohCyl, hf.src, hg.src, hf.tgt, hg.tgt,
    hk b.left, hl b.right] using he

private lemma diag_map_left {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S T' : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) (hT' : T'.Basic) {f : W.G.Arr}
    (hf : Arr.On f (W.η.ob T.obj) (W.η.ob T'.obj))
    (hk : ∀ P, f.map (T.ker P) ≤ T'.ker P) (P : Profile G) :
    (f * (W.η.ob S.obj).id).map (KernelExt.diag T S P) ≤
      KernelExt.diag T' S P := by
  apply le_diag
  intro F H r
  refine (Arr.map_mono _ (diag_le_rect (T := T) (S := S) r)).trans ?_
  have hle := map_mul_cross_le (f := f) (g := (W.η.ob S.obj).id)
    (U := T.ker F) (V := S.ker H)
    (by rw [hf.src]; exact kernel_ker_le hT F)
    (by rw [Ob.src_id]; exact kernel_ker_le hS H)
  rw [hf.src, hf.tgt, Ob.src_id, Ob.tgt_id, Ob.map_id,
    inf_eq_left.mpr (kernel_ker_le hS H)] at hle
  have hlt := hle.trans (cross_mono (W.η.ob T'.obj) (W.η.ob S.obj) (hk F) le_rfl)
  simpa [KernelExt.rect, cohCyl] using hlt

private lemma diag_swap {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic) (P : Profile G) :
    ((W.η.ob T.obj).swap (W.η.ob S.obj)).map (KernelExt.diag T S P) =
      KernelExt.diag S T P.rev := by
  have hm : ((W.η.ob T.obj).swap (W.η.ob S.obj)).Mono := swap_mono _ _
  have hsrc : ((W.η.ob T.obj).swap (W.η.ob S.obj)).src =
      (W.η.ob T.obj) * (W.η.ob S.obj) := (Tensor.braid_on _ _).src
  have hbound : ∀ b : KernelExt.ProfileBox P,
      KernelExt.rect T S b.left b.right ≤
        ((W.η.ob T.obj).swap (W.η.ob S.obj)).src.full := by
    intro b
    calc
      KernelExt.rect T S b.left b.right ≤
          ((W.η.ob T.obj) * (W.η.ob S.obj)).full := rect_le_mul_full hT hS _ _
      _ = ((W.η.ob T.obj).swap (W.η.ob S.obj)).src.full := by rw [hsrc]
  rw [KernelExt.diag, mono_map_iInf hm (fun b : KernelExt.ProfileBox P =>
    KernelExt.rect T S b.left b.right) hbound, KernelExt.diag]
  apply le_antisymm
  · apply le_ciInf
    intro c
    rw [← mono_map_iInf hm (fun b : KernelExt.ProfileBox P =>
      KernelExt.rect T S b.left b.right) hbound]
    have hc : P.Rect c.right c.left := by
      simpa using rect_rev c.rect
    refine (Arr.map_mono _ (diag_le_rect (T := T) (S := S) hc)).trans ?_
    exact le_of_eq (by
      simpa [KernelExt.rect, cohCyl] using map_swap_cross (X := W.η.ob T.obj) (Y := W.η.ob S.obj)
        (U := T.ker c.right) (V := S.ker c.left)
        (kernel_ker_le hT _) (kernel_ker_le hS _))
  · apply le_ciInf
    intro b
    refine (diag_le_rect (T := S) (S := T) (P := P.rev) (rect_rev b.rect)).trans ?_
    have hmap : ((W.η.ob T.obj).swap (W.η.ob S.obj)).map
        (KernelExt.rect T S b.left b.right) = KernelExt.rect S T b.right b.left := by
      simpa [KernelExt.rect, cohCyl] using map_swap_cross (X := W.η.ob T.obj) (Y := W.η.ob S.obj)
        (U := T.ker b.left) (V := S.ker b.right)
        (kernel_ker_le hT _) (kernel_ker_le hS _)
    exact le_of_eq hmap.symm

/-! ## Pullbacks and crosses in ranked sheets -/

private lemma pull_len {C : Sheet} [C.Length] (f : C.Arr) {V : C.Cut}
    (h : V ≤ f.src.full) (U : C.Cut) :
    len (V ⊓ f.comap U) = len V - len (f.map V) + len (f.map V ⊓ U) := by
  have hk : f.ker ≤ f.comap U := f.ker_le_comap U
  have hr := f.len_map_add (U := V ⊓ f.comap U) (inf_le_left.trans h)
  rw [Arr.map_inf_comap, inf_assoc, inf_eq_right.mpr hk] at hr
  linarith only [hr, f.len_map_add (U := V) h]

private lemma comap_mul_cut_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength]
    {f : C.Arr} {Y : C.Ob} {U V : C.Cut} (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U * V) := by
  have hv' : V ≤ (Y.id).src.full := by rw [Ob.src_id]; exact hv
  have hsrc : f.src.full * V ≤ (f * Y.id).src.full := by
    rw [Tensor.src_mul, Rectangle.full_mul, Ob.src_id]
    exact cut_mul_mono_right hv
  have hle : f.comap U * V ≤ f.src.full * V := cut_mul_mono_left (f.comap_le_full U)
  have hm : f.map (f.comap U) ≤ U := by
    rw [Arr.map_comap]
    exact inf_le_right
  have hm' : (f * Y.id).map (f.comap U * V) ≤ U * V := by
    rw [Rectangle.map_mul (f.comap_le_full U) hv', Ob.map_id, inf_eq_left.mpr hv]
    exact cut_mul_mono_left hm
  have hsrcW : f.comap U * V ≤ (f * Y.id).src.full := hle.trans hsrc
  have hc : f.comap U * V ≤ (f * Y.id).comap (U * V) :=
    (Arr.map_le_iff_le_comap hsrcW).mp hm'
  rcases (le_inf hle hc).eq_or_lt with heq | hlt
  · exact heq
  · exfalso
    have hl := strictMono_len hlt
    have e := pull_len (f * Y.id) hsrc (U * V)
    have e2 := pull_len f (le_rfl : f.src.full ≤ f.src.full) U
    rw [inf_eq_right.mpr (f.comap_le_full U)] at e2
    have e2' : len (f.comap U) = len f.src.full - len f.im + len (f.im ⊓ U) := by
      simpa [Arr.im] using e2
    rw [e, Rectangle.map_mul le_rfl hv', Ob.map_id, inf_eq_left.mpr hv,
      show f.map f.src.full = f.im from rfl,
      ← inf_mul_cut_ranked f.im_le_full hu hv,
      ProductLength.len_mul (f.comap_le_full U) hv,
      ProductLength.len_mul le_rfl hv,
      ProductLength.len_mul f.im_le_full hv,
      ProductLength.len_mul (inf_le_left.trans f.im_le_full) hv, e2'] at hl
    linarith only [hl]

private lemma cut_exchange_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Coker]
    {X Y : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U * Y.full ⊓ X.full * V = U * V := by
  let f := Coker.proj X U hu
  have ks : f.src = X := Coker.proj_src X U hu
  have ke : f.comap ⊥ = U := Coker.proj_ker X U hu
  have hker := comap_mul_cut_ranked (f := f) (Y := Y) (U := ⊥) (V := V) bot_le hv
  have htop := comap_mul_cut_ranked (f := f) (Y := Y) (U := ⊥) (V := Y.full) bot_le le_rfl
  rw [ke, ks, Rectangle.bot_mul] at hker htop
  rw [htop, hker, inf_right_comm, inf_eq_right.mpr (cut_mul_mono_right hv)]

private lemma mul_inf_mul_cut_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Coker]
    {X Y : C.Ob} {U U' V V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U * V ⊓ U' * V' = (U ⊓ U') * (V ⊓ V') := by
  rw [← cut_exchange_ranked hu hv, ← cut_exchange_ranked hu' hv',
    ← cut_exchange_ranked (inf_le_left.trans hu) (inf_le_left.trans hv),
    inf_mul_cut_ranked hu hu' le_rfl, mul_inf_cut_ranked le_rfl hv hv', inf_inf_inf_comm]

private lemma modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h, sup_comm e,
      ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
    ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]

private lemma inf_sup_rect_left_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Coker]
    {X Y : C.Ob} {U U' V P Q : C.Cut}
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U * Q ⊓ (U' * Q ⊔ P * V) = (U ⊓ U') * Q ⊔ U * V := by
  rw [inf_mul_cut_ranked (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (cut_mul_mono_right hv) (cut_mul_mono_right hv)
  rw [← Rectangle.sup_mul,
    mul_inf_mul_cut_ranked ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
    inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, Rectangle.sup_mul]

private lemma inf_sup_rect_right_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Coker]
    {X Y : C.Ob} {U V V' P Q : C.Cut}
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q) (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P * V ⊓ (P * V' ⊔ U * Q) = P * (V ⊓ V') ⊔ U * V := by
  rw [mul_inf_cut_ranked hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (cut_mul_mono_left hu) (cut_mul_mono_left hu)
  rw [← Rectangle.mul_sup,
    mul_inf_mul_cut_ranked hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
    inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), Rectangle.mul_sup]

private lemma inf_sup_rect_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Coker]
    {X Y : C.Ob} {U U' V V' P Q : C.Cut}
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U * V ⊓ (U' * Q ⊔ P * V') = (U ⊓ U') * V ⊔ U * (V ⊓ V') := by
  have hleUV : U * V ≤ U * Q := cut_mul_mono_right hv
  rw [← inf_eq_left.mpr hleUV, inf_assoc, inf_sup_rect_left_ranked hu hu' hv' hp hq,
    sup_comm _ (U * V'), inf_sup_rect_right_ranked inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

private lemma mul_inf_cross_ranked {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Coker]
    (X Y : C.Ob) {U U' V V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U * V ⊓ obCross X Y U' V' = (U ⊓ U') * V ⊔ U * (V ⊓ V') := by
  unfold obCross
  exact inf_sup_rect_ranked hu hu' hv hv' le_rfl le_rfl

private lemma comap_mul_id_cross_ranked {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength] [C.Biexact]
    {Y : C.Ob} {f : C.Arr} {U V : C.Cut}
    (hU : U ≤ f.tgt.full) (hV : V ≤ Y.full) :
    (f * Y.id).comap (obCross f.tgt Y U V) =
      obCross f.src Y (f.comap U) V := by
  have hv' : V ≤ (Y.id).src.full := by rw [Ob.src_id]; exact hV
  have hmap := map_mul_cross_eq (f := f) (g := Y.id) (U := f.comap U) (V := V)
    (f.comap_le_full U) hv'
  simp only [Ob.src_id] at hmap
  rw [Ob.im_id, Arr.map_comap, Ob.map_id, inf_eq_left.mpr hV] at hmap
  have e : (f * Y.id).map ((f * Y.id).comap (obCross f.tgt Y U V)) =
      (f * Y.id).map (obCross f.src Y (f.comap U) V) := by
    rw [Arr.map_comap, im_mul, Ob.im_id,
      mul_inf_cross_ranked f.tgt Y (U := f.im) (U' := U) (V := Y.full) (V' := V)
        f.im_le_full hU le_rfl hV,
      inf_eq_right.mpr hV, ← hmap]
  have hker : (f * Y.id).ker ≤ obCross f.src Y (f.comap U) V := by
    rw [ker_right f (Biexact.flat Y)]
    exact (cut_mul_mono_left (f.ker_le_comap U)).trans le_sup_left
  have hsrc : (f * Y.id).src = f.src * Y := by
    rw [Tensor.src_mul, Ob.src_id]
  have hRsrc : obCross f.src Y (f.comap U) V ≤ (f * Y.id).src.full := by
    have h := cross_le_full (X := f.src) (Y := Y) (U := f.comap U) (V := V)
      (f.comap_le_full U) hV
    rwa [hsrc]
  have ec := congrArg (f * Y.id).comap e
  have hL : (f * Y.id).comap ((f * Y.id).map ((f * Y.id).comap (obCross f.tgt Y U V))) =
      (f * Y.id).comap (obCross f.tgt Y U V) :=
    Arr.comap_map_of_le ((f * Y.id).ker_le_comap _) ((f * Y.id).comap_le_full _)
  have hR : (f * Y.id).comap ((f * Y.id).map (obCross f.src Y (f.comap U) V)) =
      obCross f.src Y (f.comap U) V :=
    Arr.comap_map_of_le hker hRsrc
  rw [hL, hR] at ec
  exact ec

private lemma diag_comap_left {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S T' : Kernel W G} (hT : T.Basic) (hS : S.Basic) (hT' : T'.Basic)
    {f : W.G.Arr} (hf : Arr.On f (W.η.ob T.obj) (W.η.ob T'.obj))
    (hk : ∀ P, f.comap (T'.ker P) = T.ker P) (P : Profile G) :
    (f * (W.η.ob S.obj).id).comap (KernelExt.diag T' S P) =
      KernelExt.diag T S P := by
  rw [KernelExt.diag, arr_comap_iInf (f := f * (W.η.ob S.obj).id)
      (x := fun b : KernelExt.ProfileBox P => KernelExt.rect T' S b.left b.right),
    KernelExt.diag]
  apply iInf_congr
  intro b
  have hcross := comap_mul_id_cross_ranked (C := W.G) (Y := W.η.ob S.obj) (f := f)
      (U := T'.ker b.left) (V := S.ker b.right)
      (by rw [hf.tgt]; exact kernel_ker_le hT' b.left) (kernel_ker_le hS b.right)
  simpa [KernelExt.rect, cohCyl, hf.src, hf.tgt, hk b.left] using hcross

/-! ## Finite anchored meets and continuity of left multiplication -/

private def meetsFin {α : Type*} [InfSet α] {ι : Type*} (x : α) (f : ι → α)
    (s : Finset ι) : α :=
  meets x (fun i : s => f i)

private lemma meets_le' {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Sort*} (x : α) (f : ι → α) (i : ι) : meets x f ≤ f i := by
  unfold meets
  exact csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem x (Set.mem_range_self i))

private lemma le_meetsFin_iff {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} {x y : α} {f : ι → α} {s : Finset ι} :
    y ≤ meetsFin x f s ↔ y ≤ x ∧ ∀ i ∈ s, y ≤ f i := by
  unfold meetsFin
  rw [le_meets_iff]
  constructor
  · rintro ⟨hx, hf⟩
    exact ⟨hx, fun i hi => hf ⟨i, hi⟩⟩
  · rintro ⟨hx, hf⟩
    exact ⟨hx, fun i => hf i i.2⟩

private lemma meetsFin_le_self {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) (s : Finset ι) : meetsFin x f s ≤ x :=
  (le_meetsFin_iff.mp le_rfl).1

private lemma meetsFin_le {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    meetsFin x f s ≤ f i :=
  (le_meetsFin_iff.mp le_rfl).2 i hi

private lemma le_meetsFin {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} {x y : α} {f : ι → α} {s : Finset ι}
    (h : y ≤ x) (hf : ∀ i ∈ s, y ≤ f i) : y ≤ meetsFin x f s :=
  le_meetsFin_iff.mpr ⟨h, hf⟩

private lemma meets_le_meetsFin {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) (s : Finset ι) :
    meets x f ≤ meetsFin x f s :=
  le_meetsFin (meets_le_self x f) (fun i _ => meets_le' x f i)

private lemma antitone_meetsFin {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) : Antitone (meetsFin x f) := by
  intro s t hst
  exact le_meetsFin (meetsFin_le_self x f t) (fun i hi => meetsFin_le x f (hst hi))

private lemma iInf_meetsFin {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) : (⨅ s : Finset ι, meetsFin x f s) = meets x f := by
  apply le_antisymm
  · rw [le_meets_iff]
    constructor
    · exact (ciInf_le (by bddDefault) (∅ : Finset ι)).trans (meetsFin_le_self x f ∅)
    · intro i
      exact (ciInf_le (by bddDefault) ({i} : Finset ι)).trans
        (meetsFin_le x f (Finset.mem_singleton_self i))
  · exact le_ciInf (meets_le_meetsFin x f)

private lemma meetsFin_empty {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) : meetsFin x f ∅ = x := by
  apply le_antisymm (meetsFin_le_self x f ∅)
  exact le_meetsFin le_rfl (by simp)

private lemma meetsFin_singleton {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} (x : α) (f : ι → α) (i : ι) :
    meetsFin x f {i} = x ⊓ f i := by
  apply le_antisymm
  · exact le_inf (meetsFin_le_self x f {i}) (meetsFin_le x f (Finset.mem_singleton_self i))
  · exact le_meetsFin inf_le_left (by
      intro j hj
      rw [Finset.mem_singleton] at hj
      subst j
      exact inf_le_right)

private lemma meetsFin_insert {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} [DecidableEq ι] (x : α) (f : ι → α) (i : ι) (s : Finset ι) :
    meetsFin x f (insert i s) = meetsFin x f s ⊓ f i := by
  apply le_antisymm
  · refine le_inf ?_ (meetsFin_le x f (Finset.mem_insert_self i s))
    exact le_meetsFin (meetsFin_le_self x f (insert i s)) (fun j hj =>
      meetsFin_le x f (Finset.mem_insert_of_mem hj))
  · apply le_meetsFin
    · exact inf_le_left.trans (meetsFin_le_self x f s)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact inf_le_right
      · exact inf_le_left.trans (meetsFin_le x f hjs)

private lemma rel_meetsFin {α β : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    [ConditionallyCompleteLattice β] [OrderBot β] {ι : Type*}
    {R : α → β → Prop} {x : α} {x' : β} {f : ι → α} {g : ι → β} {s : Finset ι}
    (h : R x x') (step : ∀ i ∈ s, ∀ ⦃z z'⦄, R z z' →
      R (z ⊓ f i) (z' ⊓ g i)) : R (meetsFin x f s) (meetsFin x' g s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [meetsFin_empty, meetsFin_empty]
  | @insert i s hi ih =>
    rw [meetsFin_insert, meetsFin_insert]
    exact step i (Finset.mem_insert_self i s)
      (ih fun j hj => step j (Finset.mem_insert_of_mem hj))

private lemma map_meetsFin {α β : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    [ConditionallyCompleteLattice β] [OrderBot β] {ι : Type*}
    (φ : α → β) (x : α) (f : ι → α) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meetsFin x f s) = meetsFin (φ x) (fun i => φ (f i)) s :=
  (rel_meetsFin (R := fun z z' => z ≤ x ∧ φ z = z') ⟨le_rfl, rfl⟩
    (fun i hi z z' hz => ⟨inf_le_left.trans hz.1,
      by rw [h i hi z hz.1, hz.2]⟩)).2

private lemma tendsto_meetsFin {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    [TopologicalSpace α] [InfConvergenceClass α] {ι : Type*}
    (x : α) (f : ι → α) :
    Tendsto (meetsFin x f) atTop (𝓝 (meets x f)) := by
  rw [← iInf_meetsFin x f]
  exact tendsto_atTop_ciInf (antitone_meetsFin x f) (OrderBot.bddBelow _)

private lemma map_meets {C : Sheet} [C.Length] [C.Complete] {ι : Type*}
    (x : C.Cut) (f : ι → C.Cut) {β : Type*} [ConditionallyCompleteLattice β]
    [OrderBot β] [TopologicalSpace β] [T2Space β] [InfConvergenceClass β]
    (φ : C.Cut → β) (hc : ContinuousOn φ (Iic x))
    (h : ∀ i, ∀ z ≤ x, φ (z ⊓ f i) = φ z ⊓ φ (f i)) :
    φ (meets x f) = meets (φ x) (fun i => φ (f i)) := by
  have hlim := (hc _ (meets_le_self x f)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_meetsFin x f, Eventually.of_forall (meetsFin_le_self x f)⟩)
  exact tendsto_nhds_unique
    (hlim.congr (fun s => map_meetsFin φ x f s (fun i _ => h i)))
    (tendsto_meetsFin (φ x) (fun i => φ (f i)))

private lemma meets_eq_iInf_of_le {α : Type*} [ConditionallyCompleteLattice α] [OrderBot α]
    {ι : Type*} [Nonempty ι] {f : ι → α} {a : α} (ha : ∀ i, f i ≤ a) :
    meets a f = ⨅ i, f i := by
  apply le_antisymm
  · exact le_ciInf fun i => meets_le' a f i
  · apply le_meets_iff.mpr
    constructor
    · exact (ciInf_le (by bddDefault) (Classical.arbitrary ι)).trans (ha _)
    · intro i
      exact ciInf_le (by bddDefault) i

private lemma cut_mul_iInf_left {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Rectangle]
    [C.Ranked] [C.ProductLength] {X Y : C.Ob} {U : C.Cut} {ι : Type*} [Nonempty ι]
    {y : ι → C.Cut} (hu : U ≤ X.full) (hy : ∀ i, y i ≤ Y.full) :
    U * (⨅ i, y i) = ⨅ i, U * y i := by
  let φ : C.Cut → C.Cut := fun z => U * z
  have hgap_mul : ∀ {a b : C.Cut}, a ≤ Y.full → b ≤ Y.full →
      gap (U * a) (U * b) = len U * gap a b := by
    intro a b ha hb
    unfold gap
    rw [← mul_inf_cut_ranked hu ha hb, ProductLength.len_mul hu ha,
      ProductLength.len_mul hu (inf_le_left.trans ha)]
    ring
  have hdist_eq : ∀ {a b : C.Cut}, a ≤ Y.full → b ≤ Y.full →
      dist (U * a) (U * b) = len U * dist a b := by
    intro a b ha hb
    rw [Sheet.Cut.dist_eq, Sheet.Cut.dist_eq]
    change gap (U * a) (U * b) + gap (U * b) (U * a) =
      len U * (gap a b + gap b a)
    rw [hgap_mul ha hb, hgap_mul hb ha, mul_add]
  have hcont : ContinuousOn φ (Iic Y.full) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / (len U + 1), div_pos hε (by linarith [Cut.len_nonneg U]), ?_⟩
    intro a ha hdist
    rw [hdist_eq ha hb]
    by_cases hU0 : len U = 0
    · rw [hU0, zero_mul]
      exact hε
    · have hUpos : 0 < len U := lt_of_le_of_ne (Cut.len_nonneg U) (Ne.symm hU0)
      have hlt : len U * dist a b < len U * (ε / (len U + 1)) :=
        mul_lt_mul_of_pos_left hdist hUpos
      have hbound : len U * (ε / (len U + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith [Cut.len_nonneg U])]
        nlinarith [Cut.len_nonneg U, hε]
      exact hlt.trans hbound
  have hpres : ∀ i, ∀ z ≤ Y.full, φ (z ⊓ y i) = φ z ⊓ φ (y i) :=
    fun i z hz => mul_inf_cut_ranked hu hz (hy i)
  have hmeets := map_meets Y.full y φ hcont hpres
  rw [meets_eq_iInf_of_le hy] at hmeets
  rw [meets_eq_iInf_of_le (f := fun i => φ (y i)) (a := φ Y.full)
    (fun i => cut_mul_mono_right (hy i))] at hmeets
  exact hmeets

private lemma diag_amplify {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic) (A : W.C.Ob) (P : Profile G) :
    KernelExt.diag (KernelExt.amplify T A) S P =
      (W.η.ob A).full * KernelExt.diag T S P := by
  have hβ : ∀ b : KernelExt.ProfileBox P,
      KernelExt.rect (KernelExt.amplify T A) S b.left b.right =
        (W.η.ob A).full * KernelExt.rect T S b.left b.right := by
    intro b
    unfold KernelExt.rect cohCyl obCross KernelExt.amplify
    rw [eta_ob_mul W A T.obj, Rectangle.full_mul, mul_assoc, mul_assoc,
      ← Rectangle.mul_sup]
  have hdiag : KernelExt.diag (KernelExt.amplify T A) S P =
      ⨅ b : KernelExt.ProfileBox P,
        (W.η.ob A).full * KernelExt.rect T S b.left b.right := by
    rw [KernelExt.diag]
    exact iInf_congr hβ
  rw [hdiag, KernelExt.diag]
  symm
  exact cut_mul_iInf_left (C := W.G) (X := W.η.ob A)
    (Y := W.η.ob T.obj * W.η.ob S.obj) (U := (W.η.ob A).full)
    (y := fun b : KernelExt.ProfileBox P => KernelExt.rect T S b.left b.right)
    le_rfl (fun b => rect_le_mul_full hT hS _ _)

private lemma measurableSet_support {G : QGroup} (P : Profile G) :
    MeasurableSet P.support := by
  have h : P.support = {z : Z G | 0 < P z} := by
    ext z
    simp only [Set.mem_setOf_eq]
    exact Profile.mem_support P
  rw [h]
  exact measurableSet_lt measurable_const P.measurable

private lemma profile_mass_scale {G : QGroup} (P : Profile G) {c : ℝ} (hc : 0 ≤ c) :
    (P.scale c).mass = c * P.mass := by
  unfold Profile.mass
  have hcongr : (fun z => (P.scale c) z) = fun z => c * P z :=
    funext fun z => Profile.scale_apply_of_nonneg P hc z
  rw [hcongr, integral_const_mul]

private def posGraph {G : QGroup} (P : Profile G) : Set (Z G × ℝ) :=
  {q | 0 < q.2 ∧ P q.1 = q.2}

private lemma measurableSet_posGraph {G : QGroup} (P : Profile G) :
    MeasurableSet (posGraph P) := by
  have h1 : MeasurableSet {q : Z G × ℝ | 0 < q.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {q : Z G × ℝ | P q.1 = q.2} :=
    measurableSet_eq_fun (P.measurable.comp measurable_fst) measurable_snd
  have heq : posGraph P = {q : Z G × ℝ | 0 < q.2} ∩ {q : Z G × ℝ | P q.1 = q.2} := by
    ext q
    simp [posGraph]
  rw [heq]
  exact h1.inter h2

private lemma exists_compact_graph_le {G : QGroup} (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Profile G, Q ≤ P ∧ IsCompact (posGraph Q) ∧ dist P Q < ε := by
  let f (x : Z G) := (x, P x)
  have hf : Measurable f := measurable_id.prodMk P.measurable
  have hs : f ⁻¹' posGraph P = P.support := by
    ext x
    constructor
    · rintro ⟨hpos, he⟩
      exact ne_of_gt hpos
    · intro hne
      exact ⟨lt_of_le_of_ne (P.nonneg x) (Ne.symm hne), rfl⟩
  let μ := (kappa G).withDensity (fun x => ENNReal.ofReal (P x))
  have hμ (s : Set (Z G)) (h : MeasurableSet s) :
      μ s = ENNReal.ofReal (∫ x in s, P x ∂kappa G) :=
    (withDensity_apply _ h).trans
      (ofReal_integral_eq_lintegral_ofReal P.integrable.integrableOn
        (Eventually.of_forall P.nonneg)).symm
  have : IsFiniteMeasure μ :=
    ⟨by rw [hμ _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨K, hk, hc, hsmall⟩ :=
    (measurableSet_posGraph P).exists_isCompact_sdiff_lt (μ := μ.map f)
      (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hε).ne'
  let S := f ⁻¹' K
  have hm : MeasurableSet S := hf hc.measurableSet
  have hsp : S ⊆ P.support := by
    rw [← hs]
    exact preimage_mono hk
  refine ⟨P.piece S, ?_, ?_, ?_⟩
  · intro z
    rw [Profile.piece_apply P hm]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      exact P.nonneg z
  · have hpos : posGraph (P.piece S) = K := by
      apply Set.Subset.antisymm
      · rintro ⟨x, y⟩ ⟨hy, he⟩
        dsimp only at hy he
        by_cases hx : x ∈ S
        · rw [Profile.piece_apply P hm, Set.indicator_of_mem hx] at he
          rw [← he]
          exact hx
        · rw [Profile.piece_apply P hm, Set.indicator_of_notMem hx] at he
          exfalso
          exact (ne_of_gt hy) he.symm
      · rintro ⟨x, y⟩ hp
        have hk' : 0 < y ∧ P x = y := by simpa [posGraph] using hk hp
        obtain ⟨hy, he⟩ := hk'
        subst y
        have hx : x ∈ S := hp
        refine ⟨hy, ?_⟩
        rw [Profile.piece_apply P hm, Set.indicator_of_mem hx]
    rw [hpos]
    exact hc
  · have hmass_piece : (P.piece S).mass = ∫ x in S, P x ∂kappa G := by
      unfold Profile.mass
      rw [← integral_indicator hm]
      exact integral_congr_ae (Eventually.of_forall fun z => Profile.piece_apply P hm z)
    rw [Measure.map_apply hf ((measurableSet_posGraph P).diff hc.measurableSet),
      preimage_sdiff, hs, hμ _ ((measurableSet_support P).diff hm),
      setIntegral_sdiff hm P.integrable.integrableOn hsp,
      ENNReal.ofReal_lt_ofReal_iff hε] at hsmall
    rw [profile_dist_of_le (show P.piece S ≤ P from fun z => by
        rw [Profile.piece_apply P hm]
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz]
          exact P.nonneg z), hmass_piece, Profile.mass, ← setIntegral_support]
    exact hsmall

private lemma rect_of_strict {G : QGroup} {p : ℕ → Profile G} {P F H : Profile G}
    (hp : ∀ n, (p n).Lsc) (hm : Monotone p)
    (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z)))
    (hf : IsCompact (posGraph F)) (hh : IsCompact (posGraph H))
    {c : ℝ} (hc : 0 < c)
    (h : ∀ x y, 0 < F x → 0 < H y →
      x.R * (c * F x) + y.R * H y < y.R * P (y * x⁻¹)) :
    ∃ n, (p n).Rect (F.scale c) H := by
  let f (t : (Z G × ℝ) × (Z G × ℝ)) :=
    (t.2.1 * t.1.1⁻¹,
      (t.1.1.R * (c * t.1.2) + t.2.1.R * t.2.2) / t.2.1.R)
  have hcf : Continuous f := by
    unfold f
    have hZR : Continuous fun z : Z G => z.R := Z.continuous_R
    have hR1 : Continuous fun t : (Z G × ℝ) × (Z G × ℝ) => t.1.1.R :=
      hZR.comp continuous_fst.fst
    have hR2 : Continuous fun t : (Z G × ℝ) × (Z G × ℝ) => t.2.1.R :=
      hZR.comp continuous_snd.fst
    have hx : Continuous fun t : (Z G × ℝ) × (Z G × ℝ) => t.1.2 := continuous_fst.snd
    have hy : Continuous fun t : (Z G × ℝ) × (Z G × ℝ) => t.2.2 := continuous_snd.snd
    have hnum : Continuous fun t : (Z G × ℝ) × (Z G × ℝ) =>
        t.1.1.R * (c * t.1.2) + t.2.1.R * t.2.2 :=
      (hR1.mul (continuous_const.mul hx)).add (hR2.mul hy)
    have hpair : Continuous fun t : (Z G × ℝ) × (Z G × ℝ) =>
        t.2.1 * t.1.1⁻¹ :=
      (continuous_snd.fst).mul (continuous_fst.fst).inv
    exact hpair.prodMk (Continuous.div hnum hR2 (fun _ => (Z.R_pos _).ne'))
  let U (n : ℕ) := f ⁻¹' {q : Z G × ℝ | p n q.1 ≤ q.2}ᶜ
  have ho (n) : IsOpen (U n) := by
    have hcclosed : IsClosed {q : Z G × ℝ | p n q.1 ≤ q.2} := (hp n).isClosed_epigraph
    exact hcclosed.isOpen_compl.preimage hcf
  have hm' : Monotone U := by
    intro a b hab t ht
    simp only [U, Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at ht ⊢
    exact lt_of_lt_of_le ht (hm hab (f t).1)
  have hcov : posGraph F ×ˢ posGraph H ⊆ ⋃ n, U n := by
    rintro ⟨⟨x, r⟩, ⟨y, s⟩⟩ ⟨⟨hr, he⟩, ⟨hs, he'⟩⟩
    dsimp only at hr he hs he'
    subst r
    subst s
    obtain ⟨n, hn⟩ := ((hl (y * x⁻¹)).eventually
      (lt_mem_nhds ((div_lt_iff₀' y.R_pos).mpr (h x y hr hs)))).exists
    exact mem_iUnion.mpr ⟨n, by simpa [U, f, not_le] using hn⟩
  obtain ⟨n, hn⟩ := (hf.prod hh).elim_directed_cover U ho hcov hm'.directed_le
  use n
  intro x y hx hy
  rw [Profile.scale_apply_of_nonneg F hc.le] at hx ⊢
  refine le_of_lt ((div_lt_iff₀' y.R_pos).mp ?_)
  have hmemU : f ((x, F x), (y, H y)) ∈ {q : Z G × ℝ | p n q.1 ≤ q.2}ᶜ := by
    exact hn (a := ((x, F x), (y, H y)))
      ⟨⟨(mul_pos_iff_of_pos_left hc).mp hx, rfl⟩, ⟨hy, rfl⟩⟩
  simpa [U, f, not_le] using hmemU

private lemma rect_mem_closure {G : QGroup} {p : ℕ → Profile G} {P F H : Profile G}
    (h : P.Rect F H) (hp : ∀ n, (p n).Lsc) (hm : Monotone p)
    (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    (F, H) ∈ closure {q : Profile G × Profile G |
      q.1 ≤ F ∧ q.2 ≤ H ∧ ∃ n, (p n).Rect q.1 q.2} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨F', hle, hf, hd⟩ := exists_compact_graph_le F hε
  obtain ⟨H', hle', hh, hd'⟩ := exists_compact_graph_le H hε
  let slack : ℝ := ε - (F.mass - F'.mass)
  have hslack_pos : 0 < slack := by
    have hd0 := hd
    rw [profile_dist_of_le hle] at hd0
    dsimp only [slack]
    linarith
  let δ : ℝ := min slack 1 / 2
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact half_pos (lt_min hslack_pos zero_lt_one)
  have hmass_denom : 0 < F'.mass + 1 := by linarith [F'.mass_nonneg]
  let c : ℝ := 1 - δ / (F'.mass + 1)
  have hδle : δ ≤ slack / 2 := by
    dsimp only [δ]
    have hmin : min slack 1 ≤ slack := min_le_left _ _
    linarith
  have hδlt : δ < 1 := by
    dsimp only [δ]
    have hmin : min slack 1 ≤ 1 := min_le_right _ _
    linarith
  have hc_pos : 0 < c := by
    have hfrac : δ / (F'.mass + 1) < 1 := by
      rw [div_lt_iff₀ hmass_denom]
      linarith [F'.mass_nonneg]
    linarith
  have hc_lt_one : c < 1 := by
    have hfrac_pos : 0 < δ / (F'.mass + 1) := div_pos hδpos hmass_denom
    linarith
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hscale_le_F' : F'.scale c ≤ F' := by
    intro z
    rw [Profile.scale_apply_of_nonneg F' hc_nonneg]
    simpa using mul_le_mul_of_nonneg_right hc_lt_one.le (F'.nonneg z)
  have hscale_le_F : F'.scale c ≤ F := hscale_le_F'.trans hle
  have hdist' : dist F (F'.scale c) < ε := by
    rw [profile_dist_of_le hscale_le_F, profile_mass_scale F' hc_nonneg]
    have h1 : F.mass - c * F'.mass = (F.mass - F'.mass) + (1 - c) * F'.mass := by ring
    rw [h1]
    have hterm : (1 - c) * F'.mass < slack / 2 := by
      have h1mc : 1 - c = δ / (F'.mass + 1) := by unfold c; ring
      rw [h1mc]
      have hlt : δ * F'.mass / (F'.mass + 1) < δ := by
        rw [div_lt_iff₀ hmass_denom]
        nlinarith [hδpos, F'.mass_nonneg]
      have heq : δ / (F'.mass + 1) * F'.mass = δ * F'.mass / (F'.mass + 1) := by ring
      rw [heq]
      linarith [hδle]
    have hsum : F.mass - F'.mass + (1 - c) * F'.mass < ε := by
      dsimp only [slack] at hslack_pos
      linarith
    exact hsum
  refine ⟨(F'.scale c, H'), ?_, ?_⟩
  · refine ⟨hscale_le_F, hle', ?_⟩
    apply rect_of_strict hp hm hl hf hh hc_pos
    intro x y hx hy
    have hlt1 : c * F' x < F' x := by nlinarith [hx, hc_lt_one]
    have hstep : x.R * (c * F' x) < x.R * F x :=
      mul_lt_mul_of_pos_left (hlt1.trans_le (hle x)) x.R_pos
    have hle2 : y.R * H' y ≤ y.R * H y :=
      mul_le_mul_of_nonneg_left (hle' y) y.R_pos.le
    exact lt_of_lt_of_le (add_lt_add_of_lt_of_le hstep hle2)
      (h (hx.trans_le (hle x)) (hy.trans_le (hle' y)))
  · rw [Prod.dist_eq]
    exact max_lt hdist' hd'

private lemma continuousOn_mul_left {C : Sheet} [C.Length] [C.Complete] [C.Tensor]
    [C.Rectangle] [C.Ranked] [C.ProductLength] {X Y : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ContinuousOn (fun z : C.Cut => U * z) (Iic Y.full) := by
  have hgap_mul : ∀ {a b : C.Cut}, a ≤ Y.full → b ≤ Y.full →
      gap (U * a) (U * b) = len U * gap a b := by
    intro a b ha hb
    unfold gap
    rw [← mul_inf_cut_ranked hu ha hb, ProductLength.len_mul hu ha,
      ProductLength.len_mul hu (inf_le_left.trans ha)]
    ring
  have hdist_eq : ∀ {a b : C.Cut}, a ≤ Y.full → b ≤ Y.full →
      dist (U * a) (U * b) = len U * dist a b := by
    intro a b ha hb
    rw [Sheet.Cut.dist_eq, Sheet.Cut.dist_eq]
    change gap (U * a) (U * b) + gap (U * b) (U * a) =
      len U * (gap a b + gap b a)
    rw [hgap_mul ha hb, hgap_mul hb ha, mul_add]
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / (len U + 1), div_pos hε (by linarith [Cut.len_nonneg U]), ?_⟩
  intro a ha hdist
  rw [hdist_eq ha hb]
  by_cases hU0 : len U = 0
  · rw [hU0, zero_mul]
    exact hε
  · have hUpos : 0 < len U := lt_of_le_of_ne (Cut.len_nonneg U) (Ne.symm hU0)
    have hlt : len U * dist a b < len U * (ε / (len U + 1)) :=
      mul_lt_mul_of_pos_left hdist hUpos
    have hbound : len U * (ε / (len U + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith [Cut.len_nonneg U])]
      nlinarith [Cut.len_nonneg U, hε]
    exact hlt.trans hbound

private lemma continuousOn_mul_right {C : Sheet} [C.Length] [C.Complete] [C.Tensor]
    [C.Rectangle] [C.Ranked] [C.ProductLength] {X Y : C.Ob} {V : C.Cut} (hV : V ≤ Y.full) :
    ContinuousOn (fun z : C.Cut => z * V) (Iic X.full) := by
  have hgap_mul : ∀ {a b : C.Cut}, a ≤ X.full → b ≤ X.full →
      gap (a * V) (b * V) = gap a b * len V := by
    intro a b ha hb
    unfold gap
    rw [← inf_mul_cut_ranked ha hb hV, ProductLength.len_mul ha hV,
      ProductLength.len_mul (inf_le_left.trans ha) hV]
    ring
  have hdist_eq : ∀ {a b : C.Cut}, a ≤ X.full → b ≤ X.full →
      dist (a * V) (b * V) = dist a b * len V := by
    intro a b ha hb
    rw [Sheet.Cut.dist_eq, Sheet.Cut.dist_eq]
    change gap (a * V) (b * V) + gap (b * V) (a * V) =
      (gap a b + gap b a) * len V
    rw [hgap_mul ha hb, hgap_mul hb ha, add_mul]
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / (len V + 1), div_pos hε (by linarith [Cut.len_nonneg V]), ?_⟩
  intro a ha hdist
  rw [hdist_eq ha hb]
  by_cases hV0 : len V = 0
  · rw [hV0, mul_zero]
    exact hε
  · have hVpos : 0 < len V := lt_of_le_of_ne (Cut.len_nonneg V) (Ne.symm hV0)
    have hlt : dist a b * len V < (ε / (len V + 1)) * len V :=
      mul_lt_mul_of_pos_right hdist hVpos
    have hbound : (ε / (len V + 1)) * len V < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [Cut.len_nonneg V])]
      nlinarith [Cut.len_nonneg V, hε]
    exact hlt.trans hbound

private lemma continuous_rect {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic) :
    Continuous fun q : Profile G × Profile G => KernelExt.rect T S q.1 q.2 := by
  have hleft : ContinuousOn (fun V : W.G.Cut => (W.η.ob T.obj).full * V)
      (Iic (W.η.ob S.obj).full) :=
    continuousOn_mul_left (C := W.G) (X := W.η.ob T.obj) (Y := W.η.ob S.obj)
      (U := (W.η.ob T.obj).full) le_rfl
  have hright : ContinuousOn (fun U : W.G.Cut => U * (W.η.ob S.obj).full)
      (Iic (W.η.ob T.obj).full) :=
    continuousOn_mul_right (C := W.G) (X := W.η.ob T.obj) (Y := W.η.ob S.obj)
      (V := (W.η.ob S.obj).full) le_rfl
  have h1 : Continuous fun q : Profile G × Profile G =>
      (W.η.ob T.obj).full * S.ker q.2 :=
    hleft.comp_continuous ((kernel_continuous hS).comp continuous_snd)
      (fun q => kernel_ker_le hS q.2)
  have h2 : Continuous fun q : Profile G × Profile G =>
      T.ker q.1 * (W.η.ob S.obj).full :=
    hright.comp_continuous ((kernel_continuous hT).comp continuous_fst)
      (fun q => kernel_ker_le hT q.1)
  have hsup : Continuous fun q : Profile G × Profile G =>
      T.ker q.1 * (W.η.ob S.obj).full ⊔ (W.η.ob T.obj).full * S.ker q.2 :=
    h2.sup h1
  convert hsup using 1
  rfl

set_option maxHeartbeats 800000 in
private lemma diag_tendsto {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic)
    {p : ℕ → Profile G} {P : Profile G} (hp : ∀ n, (p n).Lsc)
    (hm : Monotone p) (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => KernelExt.diag T S (p n)) atTop (𝓝 (KernelExt.diag T S P)) := by
  have hcont : Continuous fun q : Profile G × Profile G => KernelExt.rect T S q.1 q.2 :=
    continuous_rect hT hS
  let U : W.G.Cut := ⨅ n, KernelExt.diag T S (p n)
  have hlim : Tendsto (fun n => KernelExt.diag T S (p n)) atTop (𝓝 U) := by
    have hanti : Antitone (fun n => KernelExt.diag T S (p n)) := by
      intro m n hmn
      exact diag_antitone hT hS (P := p m) (Q := p n) (fun z => hm hmn z)
    exact tendsto_atTop_ciInf hanti (OrderBot.bddBelow _)
  suffices hU : KernelExt.diag T S P = U by
    rw [hU]
    exact hlim
  apply le_antisymm
  · apply le_ciInf
    intro n
    apply diag_antitone hT hS
    intro z
    have hev : ∀ᶠ m in atTop, (p n) z ≤ (p m) z :=
      eventually_atTop.mpr ⟨n, fun m hnm => hm hnm z⟩
    exact ge_of_tendsto (hl z) hev
  · apply le_diag
    intro F H r
    have hclosed : IsClosed {q : Profile G × Profile G | U ≤ KernelExt.rect T S q.1 q.2} :=
      isClosed_le continuous_const hcont
    have hmem : (F, H) ∈ closure {q : Profile G × Profile G |
        q.1 ≤ F ∧ q.2 ≤ H ∧ ∃ n, (p n).Rect q.1 q.2} := rect_mem_closure r hp hm hl
    have hsub : {q : Profile G × Profile G |
        q.1 ≤ F ∧ q.2 ≤ H ∧ ∃ n, (p n).Rect q.1 q.2} ⊆
        {q : Profile G × Profile G | U ≤ KernelExt.rect T S q.1 q.2} := by
      rintro q ⟨hq1, hq2, n, hr⟩
      exact (ciInf_le (α := W.G.Cut) (f := fun n => KernelExt.diag T S (p n))
        (by bddDefault) n).trans (diag_le_rect hr)
    change (F, H) ∈ {q : Profile G × Profile G | U ≤ KernelExt.rect T S q.1 q.2}
    exact closure_minimal hsub hclosed hmem

private def diagAlgebra {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic) : DiagAlgebra T S where
  diag_le := diag_le hT hS
  diag_zero := diag_zero hT hS
  swap := diag_swap hT hS
  tendsto := fun {p P} hp hm hl => diag_tendsto hT hS hp hm hl
  map_left := fun {T'} hT' {f} hf hk P => diag_map_left hT hS hT' hf hk P
  comap_left := fun {T'} hT' {f} hf hk P => diag_comap_left hT hS hT' hf hk P
  map_iso := fun {T' S'} hT' hS' {f g} hf hi hk hg hj hl P =>
    diag_map_iso hT hS hT' hS' hf hi hk hg hj hl P
  amplify := fun A P => diag_amplify hT hS A P

end Conjectures.Bsd.C08AlgebraProof

theorem Conjectures.Bsd.ClosureC08AlgebraTheory :
    Conjectures.Bsd.RadcomMegaC07C08.AlgebraTheory := by
  refine ⟨?diag_algebra⟩
  intro W _ _ G T S hT hS
  exact Conjectures.Bsd.C08AlgebraProof.diagAlgebra hT hS
