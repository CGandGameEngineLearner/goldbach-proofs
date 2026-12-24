import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine Conjectures.Bsd.RadcomMegaC07C08
open scoped Quaternion

namespace C08RectAux

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {U V W : C.Cut} {X Y : C.Ob}

/-- Pull back a subobject and restrict to a second subobject, in either order. -/
theorem map_pull [C.Tensor] [C.Rectangle] (f : C.Arr) (h : V ≤ f.src.full) (U : C.Cut) :
    f.map (V ⊓ f.comap U) = f.map V ⊓ U := by
  apply Cut.sg_injective
  ext x
  constructor
  · rintro ⟨y, ⟨hy, _, hU⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hU⟩
  · rintro ⟨⟨y, hy, rfl⟩, hU⟩
    exact ⟨y, ⟨hy, h hy, hU⟩, rfl⟩

theorem pull_le [C.Tensor] [C.Rectangle] (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ h => h.1

theorem map_tgt [C.Tensor] [C.Rectangle] (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  rintro _ ⟨y, _, rfl⟩
  exact C.tgt_rule f.good y

theorem id_map [C.Tensor] [C.Rectangle] (h : V ≤ Y.full) : Y.id.map V = V := by
  apply Cut.sg_injective
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change C.pr Y y ∈ V.sg
    rw [C.pr_self Y (h hy)]
    exact hy
  · intro hx
    exact ⟨x, hx, C.pr_self Y (h hx)⟩

section Ranked

variable [C.Tensor] [C.Rectangle] [C.Length]

/-- Rank-nullity on a relative preimage. The kernel contribution is unchanged. -/
theorem pull_len (f : C.Arr) (h : V ≤ f.src.full) (U : C.Cut) :
    len (V ⊓ f.comap U) = len V - len (f.map V) + len (f.map V ⊓ U) := by
  have hk : f.ker ≤ f.comap U := by
    intro x hx
    exact ⟨hx.1, (bot_le : (⊥ : C.Cut) ≤ U) hx.2⟩
  have hr := f.len_map_add (inf_le_left.trans h : V ⊓ f.comap U ≤ _)
  rw [map_pull f h U, inf_assoc, inf_eq_right.mpr hk] at hr
  linarith only [hr, f.len_map_add h]

theorem mono (h : U ≤ V) (W : C.Cut) : U * W ≤ V * W :=
  sup_eq_right.mp ((Rectangle.sup_mul U V W).symm.trans (by rw [sup_eq_right.mpr h]))

theorem mono' (W : C.Cut) (h : U ≤ V) : W * U ≤ W * V :=
  sup_eq_right.mp ((Rectangle.mul_sup W U V).symm.trans (by rw [sup_eq_right.mpr h]))

variable [C.Ranked] [C.ProductLength]

/-- The modular law for rank recovers meet preservation from join preservation. -/
theorem meet (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V) * W = U * W ⊓ V * W := by
  have le := le_inf (mono (inf_le_left : U ⊓ V ≤ U) W) (mono inf_le_right W)
  refine le.eq_or_lt.resolve_right fun h => ?_
  have e := len_val (U * W) (V * W)
  have hl := Ranked.strict h
  rw [← Rectangle.sup_mul, ProductLength.len_mul (sup_le hu hv) hw,
    ProductLength.len_mul hu hw, ProductLength.len_mul hv hw] at e
  rw [ProductLength.len_mul (inf_le_left.trans hu) hw] at hl
  linarith only [e, hl, congrArg (· * len W) (len_val U V)]

theorem pull {f : C.Arr} (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U * V) := by
  have hsrc : f.src.full * V ≤ (f * Y.id).src.full := by
    rw [Tensor.src_mul, Rectangle.full_mul]
    exact mono' _ hv
  have le : f.comap U * V ≤ f.src.full * V := mono (pull_le f _) _
  have hm : f.map (f.comap U) ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hm' : (f * Y.id).map (f.comap U * V) ≤ U * V := by
    rw [Rectangle.map_mul (pull_le f U) hv, id_map hv]
    exact mono hm _
  have lc : f.comap U * V ≤ (f * Y.id).comap (U * V) :=
    fun x hx => ⟨hsrc (le hx), hm' ⟨x, hx, rfl⟩⟩
  refine (le_inf le lc).eq_or_lt.resolve_right fun h => ?_
  have hl := Ranked.strict h
  have e := pull_len f (le_refl _) U
  rw [inf_eq_right.mpr (pull_le f U)] at e
  rw [pull_len _ hsrc, Rectangle.map_mul (le_refl _) hv, id_map hv,
    ← meet (map_tgt f _) hu hv, ProductLength.len_mul (pull_le f U) hv,
    ProductLength.len_mul (le_refl _) hv, ProductLength.len_mul (map_tgt f _) hv,
    ProductLength.len_mul (inf_le_right.trans hu) hv, e] at hl
  linarith only [hl]

/-- No separate purity hypotheses are required for objects with quotients. -/
theorem pureRects [C.Coker] : C.PureRects where
  inf_mul := meet
  comap_mul := pull
  exchange := by
    intro X Y U V hu hv
    let f := Coker.proj X U hu
    have ks : f.src = X := Coker.proj_src X U hu
    have ke : f.comap ⊥ = U := Coker.proj_ker X U hu
    have ker := pull (f := f) (bot_le : (⊥ : C.Cut) ≤ _) hv
    have top := pull (f := f) (bot_le : (⊥ : C.Cut) ≤ _) (le_refl Y.full)
    rw [ke, ks, Rectangle.bot_mul] at ker top
    rw [top, ker, inf_right_comm, inf_eq_right.mpr (mono' _ hv)]

end Ranked

section ProfileAux

variable {G : QGroup}

lemma zR_mul (z w : Z G) : (z * w).R = z.R * w.R := by
  simp only [Z.R, Z.t_mul, Real.exp_add]

lemma zR_inv (z : Z G) : (z⁻¹).R = z.R⁻¹ := by
  have h : z.R * (z⁻¹).R = 1 := by
    have h' := zR_mul z z⁻¹
    simpa [Z.R] using h'.symm
  exact eq_inv_of_mul_eq_one_right h

lemma zR_one : (1 : Z G).R = 1 := by simp [Z.R]

lemma zR_mul_inv_cancel (z : Z G) : z.R * (z⁻¹).R = 1 := by
  rw [← zR_mul, mul_inv_cancel, zR_one]

lemma profile_lsc_open_under {P : Profile G} (h : P.Lsc) :
    IsOpen {p : Z G × ℝ | p.2 < P p.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro p (hp : p.2 < P p.1)
  obtain ⟨t, hp, hq⟩ := exists_between hp
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp),
    continuous_fst.continuousAt.eventually (h p.1 t hq)]
    with q h1 h2
  exact h1.trans h2

lemma profile_mk_mem_closure_hypo {P : Profile G} {x : Z G} (h : 0 < P x) :
    (x, P x) ∈ closure P.hypo := by
  have H : MapsTo (Prod.mk x) (Ico (0 : ℝ) (P x)) P.hypo := fun _ hp => hp
  apply H.closure (by fun_prop)
  rw [closure_Ico h.ne]
  exact ⟨h.le, le_rfl⟩

lemma profile_nonneg_of_mem_closure_hypo {P : Profile G} {p : Z G × ℝ}
    (hp : p ∈ closure P.hypo) : 0 ≤ p.2 := by
  have hsub : P.hypo ⊆ {q : Z G × ℝ | 0 ≤ q.2} := fun _ hq => hq.1
  exact (isClosed_le continuous_const continuous_snd).closure_subset (closure_mono hsub hp)

lemma profile_hypo_subset_iff {P Q : Profile G} : P.hypo ⊆ Q.hypo ↔ P ≤ Q := by
  refine ⟨fun h x => le_of_not_gt fun hlt => ?_, fun h => ?_⟩
  · exact lt_irrefl (Q x) (h (a := (x, Q x)) ⟨Q.nonneg x, hlt⟩).2
  · intro p hp
    exact ⟨hp.1, hp.2.trans_le (h p.1)⟩

lemma compactlyBelow_le {P Q : Profile G} (h : P.CompactlyBelow Q) : P ≤ Q :=
  profile_hypo_subset_iff.mp (subset_closure.trans h)

lemma compactlyBelow_slack {P Q : Profile G} (h : P.CompactlyBelow Q) (hl : Q.Lsc) :
    ∃ δ > 0, ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ → P x + δ ≤ Q y := by
  obtain ⟨δ, hd, hd'⟩ :=
    P.isCompact_closure_hypo.exists_cthickening_subset_open (profile_lsc_open_under hl)
      (fun _ hp => (h hp).2)
  refine ⟨δ, hd, fun x y hx hxy => le_of_lt ?_⟩
  have he : dist (y, P x + δ) (x, P x) ≤ δ := by
    simpa only [Prod.dist_eq, dist_comm y x, max_le_iff, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hd] using And.intro hxy (le_refl δ)
  exact hd' (Metric.mem_cthickening_of_dist_le _ _ _ _ (profile_mk_mem_closure_hypo hx) he)

lemma compactlyBelow_freq_slack {P Q : Profile G} (h : P.CompactlyBelow Q) (hl : Q.Lsc) :
    ∃ δ > 0, ∀ ⦃x y⦄, 0 < P x → dist x y ≤ δ →
      x.R * P x + δ ≤ x.R * Q y ∧ y.R * P x + δ ≤ y.R * Q y := by
  obtain ⟨r, hr, hr'⟩ := Q.isCompact_closure_support.exists_forall_le'
    Z.continuous_R.continuousOn (fun z _ => Z.R_pos z)
  obtain ⟨δ, hd, hd'⟩ := compactlyBelow_slack h hl
  refine ⟨min δ (r * δ), lt_min hd (mul_pos hr hd), fun x y hx hxy => ?_⟩
  have hi := hd' hx (hxy.trans (min_le_left ..))
  have hx' := hx.trans_le (compactlyBelow_le h x)
  have hy' : 0 < Q y := (add_pos hx hd).trans_le hi
  have aux (z : Z G) (hz : 0 < Q z) :
      z.R * P x + min δ (r * δ) ≤ z.R * Q y := by
    calc
      _ ≤ z.R * P x + z.R * δ := by
        gcongr
        exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right
          (hr' z (subset_closure (Q.mem_support.mpr hz))) hd.le)
      _ = z.R * (P x + δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi z.R_pos.le
  exact ⟨aux _ hx', aux _ hy'⟩

lemma profile_rect_rt {P F H : Profile G} (h : P.Rect F H) (z : Z G) :
    P.Rect (F.rt z) (H.rt z) := by
  intro x y hx hy
  have hx' : 0 < F (x * z⁻¹) := hx
  have hy' : 0 < H (y * z⁻¹) := hy
  have k := h hx' hy'
  have hxz : (x * z⁻¹).R = x.R * (z⁻¹).R := zR_mul x z⁻¹
  have hyz : (y * z⁻¹).R = y.R * (z⁻¹).R := zR_mul y z⁻¹
  have hgrp : (y * z⁻¹) * (x * z⁻¹)⁻¹ = y * x⁻¹ := by group
  rw [hxz, hyz, hgrp] at k
  have hxmul : z.R * ((x.R * (z⁻¹).R) * F (x * z⁻¹)) = x.R * F (x * z⁻¹) := by
    rw [zR_inv]; field_simp [Z.R_ne_zero z]
  have hymul : z.R * ((y.R * (z⁻¹).R) * H (y * z⁻¹)) = y.R * H (y * z⁻¹) := by
    rw [zR_inv]; field_simp [Z.R_ne_zero z]
  have hyP : z.R * ((y.R * (z⁻¹).R) * P (y * x⁻¹)) = y.R * P (y * x⁻¹) := by
    rw [zR_inv]; field_simp [Z.R_ne_zero z]
  have hk := mul_le_mul_of_nonneg_left k (Z.R_pos z).le
  rw [mul_add, hxmul, hymul, hyP] at hk
  simpa only [Profile.rt_apply] using hk

end ProfileAux

section CohAux

lemma visible_eq_full_of_len {W : Coh} {A : W.C.Ob} {X : W.G.Cut}
    (h : W.Visible A X) (hlen : len X = len (W.η.ob A).full) :
    X = (W.η.ob A).full := by
  set F := (W.η.ob A).full with hF
  have hdist : dist X F = 0 := by
    apply le_antisymm _ dist_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Y, hY, hXY⟩ := Metric.mem_closure_iff.mp h.mem_closure (ε / 2) (half_pos hε)
    have hYF : Y ≤ F := hY.le
    have hlenY : len Y ≤ len X := by
      rw [hlen]
      exact len_mono hYF
    have hlen_close : |len X - len Y| ≤ dist X Y := by
      have hl := (Cut.len_lipschitz (C := W.G)).dist_le_mul X Y
      simpa [Real.dist_eq] using hl
    have hdiff : len X - len Y ≤ dist X Y := (le_abs_self _).trans hlen_close
    have hdistYF : dist Y F = len F - len Y := by
      rw [Cut.dist_eq]
      unfold d1
      rw [gap_of_le hYF, gap_of_ge hYF]
      ring
    rw [hlen] at hdiff
    have htri : dist X F ≤ dist X Y + dist Y F := dist_triangle X Y F
    have hXY' : dist X Y < ε / 2 := by simpa using hXY
    have hdiff' : len F - len Y < ε / 2 := by linarith
    linarith
  exact eq_of_dist_eq_zero (by simpa using hdist)

end CohAux

section CoreActionAPI

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} [Φ.Basic]

lemma core_orbit {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) :
    Φ.Orbit A (Φ.tr A X) :=
  (Classical.epsilon_spec h.hasOrbit).1

lemma core_tr_one {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) :
    Φ.tr A X 1 = X :=
  (Classical.epsilon_spec h.hasOrbit).2

lemma orbit_le_of_one_le {A : W.C.Ob} {x y : Z G → W.G.Cut}
    (hx : Φ.Orbit A x) (hy : Φ.Orbit A y) (h : x 1 ≤ y 1) (z : Z G) : x z ≤ y z := by
  have hinf : Φ.Orbit A (fun w => x w ⊓ y w) := CoreAction.Basic.inf hx hy
  have hw1 : (fun w => x w ⊓ y w) 1 = x 1 := by
    show x 1 ⊓ y 1 = x 1
    exact inf_eq_left.mpr h
  have hlen : len (x z ⊓ y z) = len (x z) := by
    have e1 := CoreAction.Basic.length hinf z
    have h1 : x 1 ⊓ y 1 = x 1 := inf_eq_left.mpr h
    rw [h1] at e1
    exact e1.trans (CoreAction.Basic.length hx z).symm
  exact inf_eq_left.mp (eq_of_len_eq inf_le_left hlen)

lemma orbit_ext {A : W.C.Ob} {x y : Z G → W.G.Cut}
    (hx : Φ.Orbit A x) (hy : Φ.Orbit A y) (h1 : x 1 = y 1) : x = y := by
  funext z
  exact le_antisymm
    (orbit_le_of_one_le hx hy (le_of_eq h1) z)
    (orbit_le_of_one_le hy hx (le_of_eq h1.symm) z)

lemma orbit_le_iff {A : W.C.Ob} {x y : Z G → W.G.Cut}
    (hx : Φ.Orbit A x) (hy : Φ.Orbit A y) (z : Z G) : x z ≤ y z ↔ x 1 ≤ y 1 := by
  constructor
  · intro hle
    have hxs : Φ.Orbit A (fun w => x (z * w)) := CoreAction.Basic.shift hx z
    have hys : Φ.Orbit A (fun w => y (z * w)) := CoreAction.Basic.shift hy z
    have h1 : (fun w => x (z * w)) 1 ≤ (fun w => y (z * w)) 1 := by simpa using hle
    have hall := orbit_le_of_one_le hxs hys h1 (z⁻¹)
    simpa only [mul_inv_cancel] using hall
  · intro hle
    exact orbit_le_of_one_le hx hy hle z

lemma core_tr_le_tr {A : W.C.Ob} {X Y : W.G.Cut}
    (hX : Φ.Core A X) (hY : Φ.Core A Y) (z : Z G) :
    Φ.tr A X z ≤ Φ.tr A Y z ↔ X ≤ Y := by
  rw [orbit_le_iff (core_orbit hX) (core_orbit hY) z, core_tr_one hX, core_tr_one hY]

lemma core_tr_tr {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) (z u : Z G) :
    Φ.tr A (Φ.tr A X z) u = Φ.tr A X (z * u) := by
  have hx := core_orbit h
  have hyO : Φ.Orbit A (fun w => Φ.tr A X (z * w)) := by
    simpa using CoreAction.Basic.shift hx z
  have hy1 : (fun w => Φ.tr A X (z * w)) 1 = Φ.tr A X z := by simp
  have hcore : Φ.Core A (Φ.tr A X z) := ⟨_, hyO, hy1⟩
  have htr := core_orbit hcore
  have heq : (fun w => Φ.tr A X (z * w)) = Φ.tr A (Φ.tr A X z) :=
    orbit_ext hyO htr (hy1.trans (core_tr_one hcore).symm)
  exact (congrFun heq u).symm

lemma core_tr_tr_inv {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) (z : Z G) :
    Φ.tr A (Φ.tr A X z) z⁻¹ = X := by
  rw [core_tr_tr h z z⁻¹, mul_inv_cancel, core_tr_one h]

lemma core_tr_inv_tr {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) (z : Z G) :
    Φ.tr A (Φ.tr A X z⁻¹) z = X := by
  rw [core_tr_tr h z⁻¹ z, inv_mul_cancel, core_tr_one h]

lemma core_len_tr {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) (z : Z G) :
    len (Φ.tr A X z) = len X := by
  have h1 := CoreAction.Basic.length (core_orbit h) z
  rw [core_tr_one h] at h1
  exact h1

lemma core_inf {A : W.C.Ob} {X Y : W.G.Cut} (hX : Φ.Core A X) (hY : Φ.Core A Y) :
    Φ.Core A (X ⊓ Y) := by
  refine ⟨⟨fun u => Φ.tr A X u ⊓ Φ.tr A Y u,
    CoreAction.Basic.inf (core_orbit hX) (core_orbit hY), ?_⟩⟩
  simp [core_tr_one hX, core_tr_one hY]

lemma core_sup {A : W.C.Ob} {X Y : W.G.Cut} (hX : Φ.Core A X) (hY : Φ.Core A Y) :
    Φ.Core A (X ⊔ Y) := by
  refine ⟨⟨fun u => Φ.tr A X u ⊔ Φ.tr A Y u,
    CoreAction.Basic.sup (core_orbit hX) (core_orbit hY), ?_⟩⟩
  simp [core_tr_one hX, core_tr_one hY]

lemma core_mul {A B : W.C.Ob} {X : W.G.Cut} {Y : W.G.Cut}
    (hX : Φ.Core A X) (hY : Φ.Core B Y) : Φ.Core (A * B) (X * Y) := by
  refine ⟨⟨fun u => Φ.tr A X u * Φ.tr B Y u,
    CoreAction.Basic.mul (core_orbit hX) (core_orbit hY), ?_⟩⟩
  simp [core_tr_one hX, core_tr_one hY]

lemma core_tr_mul {A B : W.C.Ob} {X : W.G.Cut} {Y : W.G.Cut}
    (hX : Φ.Core A X) (hY : Φ.Core B Y) (z : Z G) :
    Φ.tr (A * B) (X * Y) z = Φ.tr A X z * Φ.tr B Y z := by
  have hcore := core_mul hX hY
  have heq : Φ.tr (A * B) (X * Y) = fun u => Φ.tr A X u * Φ.tr B Y u :=
    orbit_ext (core_orbit hcore)
      (CoreAction.Basic.mul (core_orbit hX) (core_orbit hY)) (by
        simp [core_tr_one hcore, core_tr_one hX, core_tr_one hY])
  exact congrFun heq z

lemma core_tr_sup {A : W.C.Ob} {X Y : W.G.Cut} (hX : Φ.Core A X) (hY : Φ.Core A Y) (z : Z G) :
    Φ.tr A (X ⊔ Y) z = Φ.tr A X z ⊔ Φ.tr A Y z := by
  have hcore := core_sup hX hY
  have heq : Φ.tr A (X ⊔ Y) = fun u => Φ.tr A X u ⊔ Φ.tr A Y u :=
    orbit_ext (core_orbit hcore)
      (CoreAction.Basic.sup (core_orbit hX) (core_orbit hY)) (by
        simp [core_tr_one hcore, core_tr_one hX, core_tr_one hY])
  exact congrFun heq z

lemma core_tr_inf {A : W.C.Ob} {X Y : W.G.Cut} (hX : Φ.Core A X) (hY : Φ.Core A Y) (z : Z G) :
    Φ.tr A (X ⊓ Y) z = Φ.tr A X z ⊓ Φ.tr A Y z := by
  have hcore := core_inf hX hY
  have heq : Φ.tr A (X ⊓ Y) = fun u => Φ.tr A X u ⊓ Φ.tr A Y u :=
    orbit_ext (core_orbit hcore)
      (CoreAction.Basic.inf (core_orbit hX) (core_orbit hY)) (by
        simp [core_tr_one hcore, core_tr_one hX, core_tr_one hY])
  exact congrFun heq z

lemma core_visible {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) : W.Visible A X := by
  rw [← core_tr_one h]
  exact CoreAction.Basic.visible (core_orbit h) 1

variable [W.Metric]

lemma core_tr_full_of_core {A : W.C.Ob} (h : Φ.Core A (W.η.ob A).full) (z : Z G) :
    Φ.tr A (W.η.ob A).full z = (W.η.ob A).full := by
  have hv := CoreAction.Basic.visible (core_orbit h) z
  have hl : len (Φ.tr A (W.η.ob A).full z) = len (W.η.ob A).full := core_len_tr h z
  exact visible_eq_full_of_len hv hl

end CoreActionAPI

section ClosedInfAPI

lemma of_isClosed_inf_of_isGLB {L : Type*} [SemilatticeInf L] [TopologicalSpace L]
    [InfConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x) {a : L} (ha : IsGLB s a) : P a := by
  let t := {x | P x ∧ a ≤ x}
  have hst : s ⊆ t := fun x hx => ⟨hp x hx, ha.1 hx⟩
  have ht : IsGLB t a := ⟨fun _ hx => hx.2, fun _ h => ha.2 (fun _ hx => h (hst hx))⟩
  have : Nonempty t := (hs.mono hst).to_subtype
  have : IsCodirectedOrder t :=
    ⟨fun x y => ⟨⟨x.val ⊓ y.val, hi x.2.1 y.2.1, le_inf x.2.2 y.2.2⟩, inf_le_left, inf_le_right⟩⟩
  exact hc.mem_of_tendsto (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ ht)
    (Eventually.of_forall fun x => x.2.1)

variable {L : Type*} [ConditionallyCompleteLattice L] [TopologicalSpace L] [InfConvergenceClass L]
variable {ι : Sort*} [Nonempty ι] {f : ι → L} {P : L → Prop}

lemma closed_ciInf (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    (hb : BddBelow (range f)) (hp : ∀ i, P (f i)) : P (⨅ i, f i) :=
  of_isClosed_inf_of_isGLB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isGLB_ciInf hb)

end ClosedInfAPI

section CoreInfAPI

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} [Φ.Basic]
variable [W.Metric]
variable {ι : Sort*} [Nonempty ι]

lemma core_tr {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) (z : Z G) :
    Φ.Core A (Φ.tr A X z) := by
  refine ⟨⟨fun u => Φ.tr A X (z * u), ?_, ?_⟩⟩
  · simpa using CoreAction.Basic.shift (core_orbit h) z
  · simp

lemma core_iInf {A : W.C.Ob} {F : ι → W.G.Cut} (h : ∀ i, Φ.Core A (F i)) :
    Φ.Core A (⨅ i, F i) :=
  closed_ciInf (f := F) (P := fun X => Φ.Core A X)
    (CoreAction.Basic.closed A) (fun _ _ => core_inf)
    ⟨⊥, by rintro _ ⟨i, rfl⟩; exact bot_le⟩ h

lemma core_tr_iInf {A : W.C.Ob} {F : ι → W.G.Cut} (h : ∀ i, Φ.Core A (F i)) (z : Z G) :
    Φ.tr A (⨅ i, F i) z = ⨅ i, Φ.tr A (F i) z := by
  have hbdd : BddBelow (Set.range F) :=
    ⟨⊥, by rintro _ ⟨i, rfl⟩; exact bot_le⟩
  apply le_antisymm
  · refine le_ciInf fun i => ?_
    exact (core_tr_le_tr (core_iInf h) (h i) z).mpr (ciInf_le hbdd i)
  · have hc : Φ.Core A (⨅ i, Φ.tr A (F i) z) :=
      core_iInf (fun i => core_tr (h i) z)
    rw [← core_tr_inv_tr hc z]
    rw [core_tr_le_tr (core_tr hc z⁻¹) (core_iInf h) z]
    refine le_ciInf fun i => ?_
    rw [← core_tr_le_tr (core_tr hc z⁻¹) (h i) z]
    rw [core_tr_inv_tr hc z]
    exact ciInf_le (f := fun i => Φ.tr A (F i) z)
      ⟨⊥, by rintro _ ⟨j, rfl⟩; exact bot_le⟩ i

end CoreInfAPI

section KernelCoreAPI

variable {W : Coh} {G : QGroup}
variable [W.Strict] [W.Metric]

lemma kernel_ker_zero {T : Kernel W G} (hT : T.Basic) :
    T.ker 0 = (W.η.ob T.obj).full := by
  have hmass : (0 : Profile G).mass = 0 := by simp [Profile.mass]
  have hlen : len (T.ker 0) = len (W.η.ob T.obj).full := by
    rw [hT.len_ker 0, hmass, sub_zero, max_eq_left hT.width_nonneg, ← hT.rank]
    rfl
  exact eq_of_len_eq (hT.visible 0).le hlen

lemma profileBox_nonempty (P : Profile G) : Nonempty (KernelExt.ProfileBox P) := by
  refine ⟨⟨0, 0, ?_⟩⟩
  intro x y hx hy
  have hx' : (0 : ℝ) < 0 := hx
  exact (lt_irrefl (0 : ℝ) hx').elim

lemma core_full_of_input {R : Rotor W G} (hK : RotorExt.KernelRules R)
    {T : Kernel W G} (hT : T.Input R) : R.action.Core T.obj (W.η.ob T.obj).full := by
  have h0 := hK.core hT 0
  have hker : T.ker 0 = (W.η.ob T.obj).full := kernel_ker_zero hT.toBasic
  simpa [hker] using h0

lemma core_cyl_of_kernel {R : Rotor W G} (hB : R.action.Basic) (hK : RotorExt.KernelRules R)
    {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) {F H : Profile G} :
    R.action.Core (T.obj * S.obj) (KernelExt.rect T S F H) := by
  haveI : R.action.Basic := hB
  have hTF : R.action.Core T.obj (T.ker F) := hK.core hT F
  have hSH : R.action.Core S.obj (S.ker H) := hK.core hS H
  have hTfull : R.action.Core T.obj (W.η.ob T.obj).full := core_full_of_input hK hT
  have hSfull : R.action.Core S.obj (W.η.ob S.obj).full := core_full_of_input hK hS
  have hc := core_sup (core_mul hTF hSfull) (core_mul hTfull hSH)
  simpa [KernelExt.rect, cohCyl, obCross] using hc

lemma core_diag_of_kernel {R : Rotor W G} (hB : R.action.Basic) (hK : RotorExt.KernelRules R)
    {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    R.action.Core (T.obj * S.obj) (KernelExt.diag T S P) := by
  haveI : R.action.Basic := hB
  haveI : Nonempty (KernelExt.ProfileBox P) := profileBox_nonempty P
  have hc : ∀ b : KernelExt.ProfileBox P,
      R.action.Core (T.obj * S.obj) (KernelExt.rect T S b.left b.right) :=
    fun b => core_cyl_of_kernel hB hK hT hS
  exact core_iInf hc

end KernelCoreAPI

section CohRegAPI

variable {W : Coh} {A : W.C.Ob} {X Y : W.G.Cut}

lemma reg_bot_of_bundle (h : W.Bundle A) : W.Reg A ⊥ := by
  refine ⟨⟨h, bot_le⟩, ⊥, bot_le, ?_⟩
  exact Map.PP.bot (F := W.η)

lemma reg_full_of_bundle (h : W.Bundle A) : W.Reg A (W.η.ob A).full := by
  refine ⟨⟨h, le_rfl⟩, A.full, le_rfl, ?_⟩
  exact Map.PP.full (F := W.η) A (Map.Total.all A)

lemma reg_inf_of_reg (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) := by
  obtain ⟨U, hU, rfl⟩ := h.lift
  obtain ⟨V, hV, rfl⟩ := k.lift
  refine ⟨⟨h.bundle, inf_le_left.trans h.le⟩, U ⊓ V, inf_le_left.trans hU, ?_⟩
  exact Map.PP.inf (F := W.η) U V (Map.Total.all A) hU hV

end CohRegAPI

section CheapAPI

variable {W : Coh} [W.Metric] {A : W.C.Ob} {X Y : W.G.Cut}
variable {ι : Type*} {l : Filter ι} {x y : ι → W.G.Cut}

lemma neutral_le_chargeDist (a : W.Neutral A) {t : ℝ}
    (h : ∀ Y, W.Reg A Y → t ≤ dist X Y - W.deg A Y) : t ≤ W.chargeDist A X := by
  unfold Coh.chargeDist
  exact le_csInf ⟨_, ⊥, reg_bot_of_bundle a.bundle, rfl⟩
    (by rintro _ ⟨Y, hY, rfl⟩; exact h Y hY)

lemma neutral_chargeDist_nonneg (a : W.Neutral A) (X : W.G.Cut) :
    0 ≤ W.chargeDist A X :=
  neutral_le_chargeDist a fun _ h => sub_nonneg.mpr ((by simpa using a.le h : W.deg A _ ≤ 0).trans dist_nonneg)

lemma neutral_chargeDist_le (a : W.Neutral A) (X : W.G.Cut) (hy : W.Reg A Y) :
    W.chargeDist A X ≤ dist X Y - W.deg A Y := by
  unfold Coh.chargeDist
  have hbdd : BddBelow ((fun Z => dist X Z - W.deg A Z) '' {Z | W.Reg A Z}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    have hZ0 : W.deg A Z ≤ 0 := by simpa using a.le hZ
    exact sub_nonneg.mpr (hZ0.trans dist_nonneg)
  exact csInf_le hbdd ⟨Y, hy, rfl⟩

lemma neutral_exists_dist_sub_deg_lt (a : W.Neutral A) {t : ℝ}
    (ht : W.chargeDist A X < t) : ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y < t := by
  by_contra! h
  exact ht.not_ge (neutral_le_chargeDist a h)

lemma neutral_chargeDist_triangle (a : W.Neutral A) (X Y : W.G.Cut) :
    W.chargeDist A X ≤ dist X Y + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add']
  refine neutral_le_chargeDist (X := Y) a fun Z hz => ?_
  have hX := neutral_chargeDist_le a X hz
  have htri := dist_triangle X Y Z
  linarith

lemma neutral_chargeDist_eq_zero (a : W.Neutral A) :
    W.chargeDist A X = 0 ↔ W.Clear A X := by
  constructor
  · intro h
    have hc : (X, (0 : ℝ)) ∈ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
      refine (Coh.Metric.closed a.bundle).closure_subset (Metric.mem_closure_iff.mpr ?_)
      intro ε hε
      obtain ⟨Y, hY, hεY⟩ := neutral_exists_dist_sub_deg_lt a (h.trans_lt hε)
      refine ⟨(Y, W.deg A Y), ⟨hY, le_rfl⟩, ?_⟩
      have hn : W.deg A Y ≤ 0 := by simpa using a.le hY
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · linarith
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hn]
        have hdist : 0 ≤ dist X Y := dist_nonneg
        linarith
    exact ⟨hc.1, a, le_antisymm (by simpa using a.le hc.1) hc.2⟩
  · intro hc
    exact le_antisymm
      ((neutral_chargeDist_le a X hc.toReg).trans (by rw [hc.eq, dist_self, sub_zero]))
      (neutral_chargeDist_nonneg a X)

lemma cheap_clear [l.NeBot] (h : W.Cheap A l x) (a : W.Neutral A)
    (hx : Tendsto x l (𝓝 X)) : W.Clear A X := by
  apply (neutral_chargeDist_eq_zero a).mp
  by_contra hne
  have hpos : 0 < W.chargeDist A X :=
    lt_of_le_of_ne (neutral_chargeDist_nonneg a X) (Ne.symm hne)
  let ε := W.chargeDist A X / 2
  have hε : 0 < ε := half_pos hpos
  have hcheap : ∀ᶠ i in l, W.chargeDist A (x i) < ε := by
    have hh := (Metric.tendsto_nhds.mp h) ε hε
    filter_upwards [hh] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (neutral_chargeDist_nonneg a (x i))] at hi
    exact hi
  have hclose : ∀ᶠ i in l, dist (x i) X < ε := by
    have hh := (Metric.tendsto_nhds.mp hx) ε hε
    filter_upwards [hh] with i hi
    exact hi
  obtain ⟨i, hi1, hi2⟩ := (hcheap.and hclose).exists
  have htri := neutral_chargeDist_triangle a X (x i)
  have hd : dist X (x i) < ε := by rwa [dist_comm]
  dsimp [ε] at hε hi1 hd
  linarith

lemma zEarly_neBot (G : QGroup) : (Z.early : Filter (Z G)).NeBot :=
  Filter.NeBot.comap_of_surj (f := (atBot : Filter ℝ)) (m := Z.t)
    (by infer_instance) (fun r => ⟨⟨r, 1⟩, rfl⟩)

end CheapAPI

section CoreClearAPI

variable {W : Coh} [W.Metric] {G : QGroup} {Φ : CoreAction W G} [Φ.Basic]

lemma core_clear {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X)
    (e : ∀ z, Φ.tr A X z = X) : W.Clear A X := by
  haveI : (Z.early : Filter (Z G)).NeBot := zEarly_neBot G
  have hcheap : W.Cheap A Z.early (Φ.tr A X) :=
    CoreAction.Basic.cheap (core_orbit h)
  have hcont : Tendsto (Φ.tr A X) Z.early (𝓝 X) := by
    rw [show Φ.tr A X = fun _ => X from funext e]
    exact tendsto_const_nhds
  exact cheap_clear hcheap (CoreAction.Basic.neutral (core_orbit h)) hcont

lemma clear_tr {R : Rotor W G} (hB : R.action.Basic) {A : W.C.Ob} {X : W.G.Cut}
    (hc : W.Clear A X) (z : Z G) : R.action.tr A X z = X := by
  haveI : R.action.Basic := hB
  have ho : R.action.Orbit A (fun _ => X) := CoreAction.Basic.clear hc
  have hcore : R.action.Core A X := ⟨_, ho, rfl⟩
  have heq : R.action.tr A X = fun _ => X :=
    orbit_ext (core_orbit hcore) ho (by rw [core_tr_one hcore])
  exact congrFun heq z

end CoreClearAPI

section CutTensorAPI

variable {C : Sheet} [C.Tensor] [C.Rectangle]

lemma map_swap_mul {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) : (X.swap Y).map (U * V) = V * U :=
  Rectangle.map_swap (X := X) (Y := Y) (U := U) (V := V) hu hv

lemma cut_mul_le_mul {U V U' V' : C.Cut} (hU : U ≤ U') (hV : V ≤ V') : U * V ≤ U' * V' := by
  have hmul : ∀ {A B : C.Cut} (Z : C.Cut), A ≤ B → A * Z ≤ B * Z := by
    intro A B Z h
    exact sup_eq_right.mp ((Rectangle.sup_mul A B Z).symm.trans (by rw [sup_eq_right.mpr h]))
  have hmur : ∀ (Z : C.Cut) {A B : C.Cut}, A ≤ B → Z * A ≤ Z * B := by
    intro Z A B h
    exact sup_eq_right.mp ((Rectangle.mul_sup Z A B).symm.trans (by rw [sup_eq_right.mpr h]))
  exact (hmul V hU).trans (hmur U' hV)

lemma cut_mul_le_full {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) : U * V ≤ (X * Y).full := by
  rw [Rectangle.full_mul]
  exact cut_mul_le_mul hu hv

lemma arr_mono_map_inf {f : C.Arr} (hf : f.Mono) {U V : C.Cut}
    (hU : U ≤ f.src.full) (hV : V ≤ f.src.full) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro y ⟨⟨u, hu, rfl⟩, ⟨v, hv, hfv⟩⟩
    have huv : u - v ∈ f.ker := by
      change u - v ∈ f.comap ⊥
      refine ⟨?_, ?_⟩
      · exact f.src.full.sg.sub_mem (hU hu) (hV hv)
      · change f (u - v) = 0
        rw [map_sub]
        change f u - f v = 0
        rw [hfv, sub_self]
    rw [hf] at huv
    have hzero : u - v = 0 := huv
    have huv_eq : u = v := sub_eq_zero.mp hzero
    exact ⟨u, ⟨hu, huv_eq.symm ▸ hv⟩, rfl⟩

lemma swap_mono (X Y : C.Ob) : (X.swap Y).Mono := by
  rw [Arr.Mono]
  apply le_antisymm _ bot_le
  intro x hx
  rw [Arr.ker] at hx
  have hxfull : x ∈ (X.swap Y).src.full := hx.1
  have hxsrc : (X.swap Y).src = X * Y := (Tensor.braid_on X Y).src
  have hxmap : (X.swap Y) x = 0 := hx.2
  have hid : Arr.comp (Y.swap X) (X.swap Y) = (X * Y).id := Tensor.braid_braid Y X
  have hxid : (Arr.comp (Y.swap X) (X.swap Y)) x = x := by
    rw [hid]
    change C.pr (X * Y) x = x
    rw [← hxsrc]
    exact C.pr_self (X.swap Y).src hxfull
  change (Y.swap X) ((X.swap Y) x) = x at hxid
  rw [hxmap, map_zero] at hxid
  change x ∈ ((⊥ : C.Cut).sg : AddSubgroup C.El)
  rw [show (⊥ : C.Cut).sg = ⊥ from rfl]
  exact AddSubgroup.mem_bot.mpr hxid.symm

lemma cut_inf_mul [C.PureRects] {X Y : C.Ob} {U V W : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    (U ⊓ V) * W = U * W ⊓ V * W :=
  FlatRects.inf_mul hu hv hw

lemma cut_mul_inf [C.PureRects] {X Y : C.Ob} {U V W : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    U * (V ⊓ W) = U * V ⊓ U * W := by
  rw [← map_swap_mul (inf_le_left.trans hv) hu]
  rw [cut_inf_mul hv hw hu]
  rw [arr_mono_map_inf (swap_mono Y X)]
  · rw [map_swap_mul hv hu, map_swap_mul hw hu]
  · have hsrc : (Y.swap X).src = Y * X := (Tensor.braid_on Y X).src
    rw [hsrc]
    exact cut_mul_le_full hv hu
  · have hsrc : (Y.swap X).src = Y * X := (Tensor.braid_on Y X).src
    rw [hsrc]
    exact cut_mul_le_full hw hu

lemma cut_exchange [C.PureRects] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) : U * Y.full ⊓ X.full * V = U * V :=
  PureRects.exchange hu hv

lemma cut_mul_inf_mul [C.PureRects] {X Y : C.Ob} {U V U' V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U * V ⊓ U' * V' = (U ⊓ U') * (V ⊓ V') := by
  rw [← cut_exchange hu hv, ← cut_exchange hu' hv',
    ← cut_exchange (inf_le_left.trans hu) (inf_le_left.trans hv),
    cut_inf_mul hu hu' le_rfl, cut_mul_inf le_rfl hv hv', inf_inf_inf_comm]

variable [C.Length] [C.Ranked]

private lemma modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h,
        sup_comm e, ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
      ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]

lemma inf_sup_rect_left [C.PureRects] {X Y : C.Ob} {P Q U U' V : C.Cut}
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U * Q ⊓ (U' * Q ⊔ P * V) = (U ⊓ U') * Q ⊔ U * V := by
  rw [cut_inf_mul (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (cut_mul_le_mul le_rfl hv) (cut_mul_le_mul le_rfl hv)
  rw [← Rectangle.sup_mul,
      cut_mul_inf_mul ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
      inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, Rectangle.sup_mul]

lemma inf_sup_rect_right [C.PureRects] {X Y : C.Ob} {P Q U V V' : C.Cut}
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q) (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P * V ⊓ (P * V' ⊔ U * Q) = P * (V ⊓ V') ⊔ U * V := by
  rw [cut_mul_inf hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (cut_mul_le_mul hu le_rfl) (cut_mul_le_mul hu le_rfl)
  rw [← Rectangle.mul_sup,
      cut_mul_inf_mul hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
      inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), Rectangle.mul_sup]

lemma inf_sup_rect [C.PureRects] {X Y : C.Ob} {P Q U U' V V' : C.Cut}
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U * V ⊓ (U' * Q ⊔ P * V') = (U ⊓ U') * V ⊔ U * (V ⊓ V') := by
  have h1 : U * V = U * V ⊓ U * Q :=
    (inf_of_le_left (cut_mul_le_mul le_rfl hv)).symm
  rw [h1, inf_assoc, inf_sup_rect_left hu hu' hv' hp hq,
      sup_comm _ (U * V'), inf_sup_rect_right inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

lemma cut_mul_inf_cross [C.PureRects] {X Y : C.Ob} {U V U' V' : C.Cut}
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U * V ⊓ (U' * Y.full ⊔ X.full * V') = (U ⊓ U') * V ⊔ U * (V ⊓ V') :=
  inf_sup_rect hu hu' hv hv' le_rfl le_rfl

end CutTensorAPI

section ZMetricAPI

variable {G : QGroup}

lemma qgroup_dist_mul_left (b x y : G) : dist (b * x) (b * y) = dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  rw [show ((b * x : G) : ℍ) = (b : ℍ) * (x : ℍ) from rfl,
      show ((b * y : G) : ℍ) = (b : ℍ) * (y : ℍ) from rfl,
      ← mul_sub, norm_mul, QGroup.norm_coe, one_mul]

lemma qgroup_dist_inv (a : G) : dist a⁻¹ 1 = dist a 1 := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  rw [show ((a⁻¹ : G) : ℍ) = (a : ℍ)⁻¹ from rfl,
      show ((1 : G) : ℍ) = (1 : ℍ) from rfl]
  have ha : (a : ℍ) ≠ 0 := QGroup.coe_ne_zero a
  have hn : ‖(a : ℍ)‖ = 1 := QGroup.norm_coe a
  have hsub : (a : ℍ)⁻¹ - 1 = (a : ℍ)⁻¹ * (1 - (a : ℍ)) := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ ha]
  rw [hsub, norm_mul, norm_inv, hn, inv_one, one_mul]
  rw [show (1 : ℍ) - (a : ℍ) = -((a : ℍ) - 1) from (neg_sub (a : ℍ) 1).symm, norm_neg]

lemma z_dist_mul_inv (b a : Z G) : dist (b * a⁻¹) b = dist a 1 := by
  have hb := (Z.equivProd (G := G)).isometry.dist_eq (b * a⁻¹) b
  have ha := (Z.equivProd (G := G)).isometry.dist_eq a 1
  rw [← hb, ← ha]
  change max (dist (b * a⁻¹).t b.t) (dist (b * a⁻¹).g b.g) =
    max (dist a.t (1 : Z G).t) (dist a.g (1 : Z G).g)
  have ht : (b * a⁻¹).t = b.t + (a⁻¹).t := rfl
  have hinvt : (a⁻¹).t = -a.t := by
    have h := congrArg Z.t (inv_mul_cancel a)
    simp only [Z.t_mul, Z.t_one] at h
    linarith
  have hg : (b * a⁻¹).g = b.g * (a⁻¹).g := rfl
  have hinvg : (a⁻¹).g = a.g⁻¹ := rfl
  have htd : dist (b * a⁻¹).t b.t = dist a.t (1 : Z G).t := by
    rw [ht, hinvt, Z.t_one, Real.dist_eq, Real.dist_eq]
    rw [show b.t + -a.t - b.t = -a.t by ring, show a.t - 0 = a.t by ring]
    exact abs_neg _
  have hgd : dist (b * a⁻¹).g b.g = dist a.g (1 : Z G).g := by
    rw [hg, hinvg, Z.g_one]
    rw [show b.g * a.g⁻¹ = b.g * a.g⁻¹ from rfl]
    have h1 : dist (b.g * a.g⁻¹) b.g = dist (b.g * a.g⁻¹) (b.g * (1 : G)) := by rw [mul_one]
    rw [h1, qgroup_dist_mul_left b.g a.g⁻¹ 1, qgroup_dist_inv a.g]
  rw [htd, hgd]

end ZMetricAPI

section GainDiagAPI

variable {W : Coh} {G : QGroup} [W.Strict] [W.Metric]

lemma gain_diag {R : Rotor W G} (hGain : RotorExt.GainRules R) (hK : RotorExt.KernelRules R)
    {P Q : Profile G} (hP : P.Lsc) (h : Q.CompactlyBelow P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {T S : Kernel W G}, KernelExt.Normal T R → S.Input R →
        ∀ {E : Profile G}, E.Lsc → E.ThinAt 1 δ →
          RotorExt.Gain R T S.obj E (S.ker P) (KernelExt.diag T S Q) 0 := by
  obtain ⟨δ, hδ, hs⟩ := compactlyBelow_freq_slack h hP
  refine ⟨δ, hδ, fun {T S} hT hS {E} hE he => ?_⟩
  haveI : Nonempty (KernelExt.ProfileBox Q) := profileBox_nonempty Q
  have hrect : ∀ {F H : Profile G}, Q.Rect F H →
      RotorExt.Gain R T S.obj E (S.ker P) (KernelExt.rect T S F H) 0 := by
    intro F H r
    suffices hA : RotorExt.Agree R S.obj E F (S.ker P) (S.ker H) 0 by
      have hg := hGain.gain hA hT hE
      simpa only [zero_mul, KernelExt.rect] using hg
    refine hK.agree_zero (T := S) hS (F := E) (P := F) (D := P) (Q := H) ?_
    intro θ x y hx he' hy
    let a := x * θ
    let b := y * θ
    have ea : F.rt θ a = F x := by simp [a, Profile.rt_apply]
    have eb : H.rt θ b = H y := by simp [b, Profile.rt_apply]
    have hfa : 0 < F.rt θ a := by rw [ea]; exact hx
    have hhb : 0 < H.rt θ b := by rw [eb]; exact hy
    have k := profile_rect_rt r θ hfa hhb
    rw [ea, eb] at k
    have kp : 0 < Q (b * a⁻¹) :=
      pos_of_mul_pos_right ((add_pos (mul_pos (Z.R_pos a) hx) (mul_pos (Z.R_pos b) hy)).trans_le k)
        (Z.R_pos b).le
    have kd : dist (b * a⁻¹) b ≤ δ := by
      rw [z_dist_mul_inv b a]
      exact he.dist_le he'
    have hgap := mul_le_mul_of_nonneg_left (hs kp kd).1 (Z.R_pos a).le
    have eq : a.R * (b * a⁻¹).R = b.R := by
      rw [zR_mul b a⁻¹, zR_inv, mul_left_comm, mul_inv_cancel₀ (Z.R_ne_zero a), mul_one]
    rw [mul_add, ← mul_assoc, eq, ← mul_assoc, eq] at hgap
    calc
      _ = (a.R * F x + b.R * H y) + a.R * E a := by dsimp [a, b]; ring
      _ ≤ b.R * Q (b * a⁻¹) + a.R * δ := by
        exact add_le_add k (mul_le_mul_of_nonneg_left (he.le _) (Z.R_pos a).le)
      _ ≤ _ := hgap
  have hbdd : BddBelow (Set.range
      (fun b : KernelExt.ProfileBox Q => KernelExt.rect T S b.left b.right)) :=
    ⟨⊥, by rintro _ ⟨b, rfl⟩; exact bot_le⟩
  have hclosed : IsClosed {U : W.G.Cut |
      RotorExt.Gain R T S.obj E (S.ker P) U 0} :=
    hGain.gain_closed T S.obj E (S.ker P) 0
  have hi : ∀ ⦃U V : W.G.Cut⦄,
      RotorExt.Gain R T S.obj E (S.ker P) U 0 →
      RotorExt.Gain R T S.obj E (S.ker P) V 0 →
      RotorExt.Gain R T S.obj E (S.ker P) (U ⊓ V) 0 := by
    intro U V hU hV
    simpa using hGain.inf hU hV
  have hdiag : RotorExt.Gain R T S.obj E (S.ker P) (KernelExt.diag T S Q) 0 := by
    have hglb : IsGLB (Set.range
        (fun b : KernelExt.ProfileBox Q => KernelExt.rect T S b.left b.right))
        (KernelExt.diag T S Q) := by
      simpa only [KernelExt.diag] using
        isGLB_ciInf (f := fun b : KernelExt.ProfileBox Q => KernelExt.rect T S b.left b.right) hbdd
    exact of_isClosed_inf_of_isGLB hclosed hi (range_nonempty _)
      (by rintro _ ⟨b, rfl⟩; exact hrect b.rect) hglb
  exact hdiag

end GainDiagAPI

section RectangleSpecFields

variable {W : Coh} {G : QGroup} [W.Strict] [W.Metric]

lemma cohCap_eq_sSup {A : W.C.Ob} {X : W.G.Cut} {q : ℝ} :
    cohCap W A X q =
      sSup ((fun Z => W.deg A Z + q * len Z) '' {Z | W.Reg A Z ∧ Z ≤ X}) := by
  unfold cohCap degCap Deg.H
  congr 1
  ext r
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨Z, hZ, by simp [Deg.restrict, Deg.score]⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨Z, hZ, by simp [Deg.restrict, Deg.score]⟩

lemma gain_cap {R : Rotor W G} (hGain : RotorExt.GainRules R)
    {T : Kernel W G} {A : W.C.Ob} {F : Profile G} {X U : W.G.Cut}
    (h : RotorExt.Gain R T A F X U 0) (hc : W.Clear (T.obj * A) U) :
    let Y := cohCyl W T.obj A (T.ker F) X
    cohCap W (T.obj * A) (Y ⊓ U) F.comass = cohCap W (T.obj * A) Y F.comass := by
  intro Y
  rw [cohCap_eq_sSup, cohCap_eq_sSup]
  set S1 : Set ℝ := (fun Z => W.deg (T.obj * A) Z + F.comass * len Z) ''
    {Z | W.Reg (T.obj * A) Z ∧ Z ≤ Y ⊓ U} with hS1
  set S2 : Set ℝ := (fun Z => W.deg (T.obj * A) Z + F.comass * len Z) ''
    {Z | W.Reg (T.obj * A) Z ∧ Z ≤ Y} with hS2
  obtain ⟨C, hC⟩ := Coh.Metric.bdd (A := T.obj * A) hc.neutral.bundle
  have hcomass : 0 ≤ F.comass := Profile.comass_nonneg F
  have hsub : S1 ⊆ S2 := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨Z, ⟨hZ.1, hZ.2.trans inf_le_left⟩, rfl⟩
  have hbdd2 : BddAbove S2 := by
    refine ⟨C + F.comass * len Y, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    have hdeg := hC hZ.1
    have hl := len_mono hZ.2
    nlinarith
  have hbdd1 : BddAbove S1 := hbdd2.mono hsub
  have hne1 : S1.Nonempty := by
    refine ⟨_, ⟨⊥, ⟨reg_bot_of_bundle hc.neutral.bundle, bot_le⟩, rfl⟩⟩
  have hne2 : S2.Nonempty := hne1.mono hsub
  apply le_antisymm
  · refine csSup_le hne1 ?_
    intro s hs
    exact le_csSup hbdd2 (hsub hs)
  · refine csSup_le hne2 ?_
    intro s hs
    obtain ⟨Z, hZ, rfl⟩ := hs
    have hZ'reg : W.Reg (T.obj * A) (Z ⊓ U) := reg_inf_of_reg hZ.1 hc.toReg
    have hZ'le : Z ⊓ U ≤ Y ⊓ U :=
      le_inf (inf_le_left.trans hZ.2) inf_le_right
    have hclip := hGain.clip h hZ.1 hZ.2 hc
    have hle : W.deg (T.obj * A) Z + F.comass * len Z ≤
        W.deg (T.obj * A) (Z ⊓ U) + F.comass * len (Z ⊓ U) := by
      simpa only [add_zero] using hclip
    exact hle.trans (le_csSup hbdd1 ⟨Z ⊓ U, ⟨hZ'reg, hZ'le⟩, rfl⟩)

lemma diag_le_rect {T S : Kernel W G} {P F H : Profile G} (h : P.Rect F H) :
    KernelExt.diag T S P ≤ KernelExt.rect T S F H := by
  unfold KernelExt.diag
  exact ciInf_le (f := fun b : KernelExt.ProfileBox P => KernelExt.rect T S b.left b.right)
    ⟨⊥, by rintro _ ⟨b, rfl⟩; exact bot_le⟩ ⟨F, H, h⟩

end RectangleSpecFields

section RectangleProofAPI

variable {W : Coh} {G : QGroup} [W.Strict] [W.Metric]

lemma core_tr_cyl {Φ : CoreAction W G} [Φ.Basic] {A B : W.C.Ob} {X Y : W.G.Cut}
    (hX : Φ.Core A X) (hY : Φ.Core B Y)
    (hAf : Φ.Core A (W.η.ob A).full) (hBf : Φ.Core B (W.η.ob B).full) (z : Z G) :
    Φ.tr (A * B) (cohCyl W A B X Y) z = cohCyl W A B (Φ.tr A X z) (Φ.tr B Y z) := by
  unfold cohCyl obCross
  rw [core_tr_sup (core_mul hX hBf) (core_mul hAf hY) z,
      core_tr_mul hX hBf z, core_tr_mul hAf hY z,
      core_tr_full_of_core hAf z, core_tr_full_of_core hBf z]

lemma tr_rect_of_kernel {R : Rotor W G} (hB : R.action.Basic) (hK : RotorExt.KernelRules R)
    {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) (F H : Profile G) (z : Z G) :
    R.action.tr (T.obj * S.obj) (KernelExt.rect T S F H) z =
      KernelExt.rect T S (F.rt z) (H.rt z) := by
  haveI : R.action.Basic := hB
  unfold KernelExt.rect
  rw [core_tr_cyl (hK.core hT F) (hK.core hS H) (core_full_of_input hK hT)
      (core_full_of_input hK hS) z]
  rw [hK.tr_ker hT F z, hK.tr_ker hS H z]

lemma clear_diag_of_kernel {R : Rotor W G} (hB : R.action.Basic) (hK : RotorExt.KernelRules R)
    {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj * S.obj) (KernelExt.diag T S P) := by
  haveI : R.action.Basic := hB
  haveI : Nonempty (KernelExt.ProfileBox P) := profileBox_nonempty P
  have hdiag := core_diag_of_kernel hB hK hT hS P
  refine core_clear hdiag ?_
  intro z
  have hle : KernelExt.diag T S P ≤ R.action.tr (T.obj * S.obj) (KernelExt.diag T S P) z := by
    have hF : KernelExt.diag T S P =
        ⨅ b : KernelExt.ProfileBox P, KernelExt.rect T S b.left b.right := rfl
    rw [hF, core_tr_iInf (F := fun b : KernelExt.ProfileBox P =>
        KernelExt.rect T S b.left b.right) (fun b => core_cyl_of_kernel hB hK hT hS) z]
    refine le_ciInf fun b => ?_
    rw [tr_rect_of_kernel hB hK hT hS b.left b.right z]
    exact diag_le_rect (P := P) (profile_rect_rt b.rect z)
  exact (eq_of_len_eq hle (core_len_tr hdiag z).symm).symm

lemma clear_core_of_clear {R : Rotor W G} (hB : R.action.Basic) {A : W.C.Ob} {X : W.G.Cut}
    (hc : W.Clear A X) : R.action.Core A X := by
  haveI : R.action.Basic := hB
  exact ⟨⟨fun _ => X, CoreAction.Basic.clear hc, rfl⟩⟩

lemma rect_increment {R : Rotor W G} (hAct : RotorExt.ActionRules R) (hK : RotorExt.KernelRules R)
    {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
    {P F H : Profile G} (h : P.Rect F H) (M N : Profile G) :
    KernelExt.diag T S P ⊓ (T.ker M * S.ker N) ≤
      KernelExt.rect T S (M + F) (N + H) := by
  have hB := hAct.basic
  haveI : R.action.Basic := hB
  haveI : W.G.PureRects := pureRects
  apply le_of_gap
  have hcolT := hK.collapse hT M F
  have hcolS := hK.collapse hS N H
  have hvis : W.Visible (T.obj * S.obj)
      (KernelExt.diag T S P ⊓ (T.ker M * S.ker N)) :=
    core_visible (core_inf (core_diag_of_kernel hB hK hT hS P)
      (core_mul (hK.core hT M) (hK.core hS N)))
  have hev : ∀ᶠ n in atTop, gap (KernelExt.diag T S P ⊓ (T.ker M * S.ker N))
      (cohCyl W T.obj S.obj
        (T.ker M ⊓ T.ker (F.rt (Z.tau (-n))))
        (S.ker N ⊓ S.ker (H.rt (Z.tau (-n))))) ≤ 0 := by
    filter_upwards with n
    set τ := Z.tau (-n) with hτ
    have hdiag : KernelExt.diag T S P ≤ KernelExt.rect T S (F.rt τ) (H.rt τ) :=
      diag_le_rect (profile_rect_rt h τ)
    have hd1 : KernelExt.diag T S P ⊓ (T.ker M * S.ker N) ≤
        (T.ker M * S.ker N) ⊓ KernelExt.rect T S (F.rt τ) (H.rt τ) :=
      le_inf inf_le_right (inf_le_left.trans hdiag)
    have hcross := cut_mul_inf_cross (C := W.G) (X := W.η.ob T.obj) (Y := W.η.ob S.obj)
      (U := T.ker M) (V := S.ker N) (U' := T.ker (F.rt τ)) (V' := S.ker (H.rt τ))
      (hT.toBasic.visible M).le (hT.toBasic.visible (F.rt τ)).le
      (hS.toBasic.visible N).le (hS.toBasic.visible (H.rt τ)).le
    have hstep : (T.ker M * S.ker N) ⊓ KernelExt.rect T S (F.rt τ) (H.rt τ)
        ≤ (T.ker M ⊓ T.ker (F.rt τ)) * S.ker N ⊔ T.ker M * (S.ker N ⊓ S.ker (H.rt τ)) := by
      simpa only [KernelExt.rect, cohCyl, obCross] using le_of_eq hcross
    have hstep2 : (T.ker M ⊓ T.ker (F.rt τ)) * S.ker N ⊔ T.ker M * (S.ker N ⊓ S.ker (H.rt τ))
        ≤ (T.ker M ⊓ T.ker (F.rt τ)) * (W.η.ob S.obj).full ⊔
          (W.η.ob T.obj).full * (S.ker N ⊓ S.ker (H.rt τ)) :=
      sup_le_sup (cut_mul_le_mul le_rfl (hS.toBasic.visible N).le)
        (cut_mul_le_mul (hT.toBasic.visible M).le le_rfl)
    have hle : KernelExt.diag T S P ⊓ (T.ker M * S.ker N) ≤
        cohCyl W T.obj S.obj (T.ker M ⊓ T.ker (F.rt τ))
          (S.ker N ⊓ S.ker (H.rt τ)) := by
      dsimp only [cohCyl, obCross]
      exact (hd1.trans hstep).trans hstep2
    exact le_of_eq (gap_of_le hle)
  have hgap := hAct.gap_le (hAct.cyl hcolT hcolS) hvis hev
  simpa only [KernelExt.rect] using hgap

lemma rect_cutter {R : Rotor W G} (hAct : RotorExt.ActionRules R) (hK : RotorExt.KernelRules R)
    (hGain : RotorExt.GainRules R) (hCap : CoreActionExt.CapScaling R.action)
    {P Q : Profile G} (hP : P.Lsc) (hQ : Q.Lsc) (h : Q.CompactlyBelow P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {T S : Kernel W G}, KernelExt.Normal T R → S.Input R →
        ∀ {E : Profile G}, E.Lsc → E.ThinAt 1 δ → ∀ z : Z G,
          let U := KernelExt.rect T S (E.rt z) (P.rt z)
          cohCapAt W z.R (T.obj * S.obj) (U ⊓ KernelExt.diag T S Q) E.comass =
            cohCapAt W z.R (T.obj * S.obj) U E.comass := by
  obtain ⟨δ, hδ, hd⟩ := gain_diag (R := R) hGain hK hP h
  refine ⟨δ, hδ, fun {T S} hT hS {E} hE he z => ?_⟩
  dsimp only
  have hB := hAct.basic
  haveI : R.action.Basic := hB
  have hu : R.action.Core (T.obj * S.obj) (KernelExt.rect T S E P) :=
    core_cyl_of_kernel hB hK hT.toInput hS (F := E) (H := P)
  have hc : W.Clear (T.obj * S.obj) (KernelExt.diag T S Q) :=
    clear_diag_of_kernel hB hK hT.toInput hS Q
  rw [← tr_rect_of_kernel hB hK hT.toInput hS E P z]
  have hcCore : R.action.Core (T.obj * S.obj) (KernelExt.diag T S Q) :=
    clear_core_of_clear hB hc
  have hk := hCap.cap_tr (core_inf hu hcCore) z E.comass
  rw [core_tr_inf hu hcCore z, clear_tr hB hc z] at hk
  change cohCap W (T.obj * S.obj)
      (R.action.tr (T.obj * S.obj) (KernelExt.rect T S E P) z ⊓ KernelExt.diag T S Q)
      (z.R * E.comass) / z.R =
    cohCap W (T.obj * S.obj)
      (R.action.tr (T.obj * S.obj) (KernelExt.rect T S E P) z)
      (z.R * E.comass) / z.R
  rw [hk, hCap.cap_tr hu z E.comass]
  have hgc := gain_cap (R := R) hGain (hd hT hS hE he) hc
  simp only [KernelExt.rect] at hgc ⊢
  rw [hgc]

end RectangleProofAPI

end C08RectAux

namespace Conjectures.Bsd

theorem ClosureC08RectangleTheory : (∀ [Conjectures.Bsd.RadcomMegaC07C08.CoreTheory] [Conjectures.Bsd.RadcomMegaC07C08.SectionTheory], Conjectures.Bsd.RadcomMegaC07C08.RectangleTheory) := by
  intro core sec
  haveI : Conjectures.Bsd.RadcomMegaC07C08.CoreTheory := core
  haveI : Conjectures.Bsd.RadcomMegaC07C08.SectionTheory := sec
  refine ⟨?spec⟩
  intro W _ _ G R _ _
  refine ⟨?_, ?_, ?_⟩
  · intro T S hT hS P
    exact C08RectAux.clear_diag_of_kernel (R := R)
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.action R).basic
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.kernel R) hT hS P
  · intro T S hT hS P F H h M N
    exact C08RectAux.rect_increment
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.action R)
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.kernel R) hT hS h M N
  · intro P Q hP hQ h
    exact C08RectAux.rect_cutter (R := R)
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.action R)
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.kernel R)
      (Conjectures.Bsd.RadcomMegaC07C08.CoreTheory.gain R)
      (Conjectures.Bsd.RadcomMegaC07C08.SectionTheory.capScaling R)
      hP hQ h

end Conjectures.Bsd
