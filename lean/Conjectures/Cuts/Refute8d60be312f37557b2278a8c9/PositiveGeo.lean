import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Horizon2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Transverse
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.RareEvents

/- Finite-alphabet realization using openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
Adapted to the verified BSD exports under Apache-2.0. -/

noncomputable section FromPositiveGeo

section

noncomputable section

namespace Conjectures.Bsd.BookModel.PositiveGeo

open Conjectures.Bsd.SeedC03.HeckeWeil AR G Ent

structure Source where
  W : Web (Ent.frame .single)
  [lat : Lat W]
  [cone : Conic W]
  [tight : AllTight W]
  [trivialCenter : TrivialCenter W]
  d (A : Reg .single) : W A
  neutral (A) : len (d A) = 0
  speed (A) : size (d A) = Real.sqrt A.rate
  act {A B : Reg .single} (g : Gate A B) : (Web.act _ g.up (d A)) = d B
  ten (A B) : (Web.ten _ (d A) (d B)) = d ((Reg.prod A B))
  ctrl {A B : Reg .single} (f : ∀ i, A i → (B i ≃ B i)) :
    (Web.act _ ((Gate.ctrl (A := A) (B := B) (C := B) f).up) (((Web.ten _ (d A) (W.o B))))) = (Web.ten _ (d A) (W.o B))

instance sourceLat (S : Source) : Lat S.W := S.lat
instance sourceCone (S : Source) : Conic S.W := S.cone
instance sourceTight (S : Source) : AllTight S.W := S.tight
instance sourceCenter (S : Source) : TrivialCenter S.W := S.trivialCenter

namespace Source

variable (S : Source) {A B : Reg .single}

abbrev horizon : Horizon S.W where
  D A := rad (S.d A)
  D_act g t := by
    change (Web.act _ g (dil t _)) = dil t _
    rw [G.act_dil]
    exact congrArg (dil t) (S.act g.down)
  D_ten A B t := by
    change (Web.ten _ (dil t _) (dil t _)) = dil t _
    rw [G.ten_dil, S.ten]
  D_center A t := (TrivialCenter.center (S.d A) (S.neutral A)).dil t

abbrev V : Web (Ent.frame .single) := S.horizon.web

abbrev line (A : Reg .single) (t : ℝ) : S.V A :=
  S.horizon.glide (S.V.o A) t

lemma line_dist (A : Reg .single) (t u : ℝ) :
    dist (S.line A t) (S.line A u) = |t - u| * Real.sqrt A.rate := by
  have h := Tra.dist_slide_self (D := S.horizon.D A) 0 t u
  change _ = |t - u| * size (dil 1 (S.d A)) at h
  rw [dil_one, S.speed] at h
  exact h

lemma line_project (A : Reg .single) {t : ℝ} (ht : 0 ≤ t) :
    S.horizon.project (dil t (S.d A)) = S.line A t := by
  have h := Tra.proj_flow (S.horizon.D A) 0 ht
  rw [flow_zero, Tra.proj_zero] at h
  exact h

lemma project_record (A : Reg .single) :
    S.horizon.project (S.d A) = S.line A 1 := by
  simpa only [dil_one] using S.line_project A zero_le_one

lemma glide_line (A : Reg .single) (t u : ℝ) :
    S.horizon.glide (S.line A t) u = S.line A (t + u) :=
  Tra.slide_slide _ _ _

lemma line_act (g : Gate A B) (t : ℝ) : (Web.act _ g.up (S.line A t)) = S.line B t := by
  unfold line
  rw [← S.horizon.glide_act, Web.act_zero]

lemma line_ten (A B : Reg .single) (t : ℝ) :
    (Web.ten _ (S.line A t) (S.line B t)) = S.line ((Reg.prod A B)) t := by
  unfold line
  rw [← S.horizon.glide_ten, Web.ten_zero]

lemma control_zero (f : ∀ i, A i → (B i ≃ B i)) {s : ℝ} (hs : 0 ≤ s) :
    (Web.act _ ((Gate.ctrl (A := A) (B := B) (C := B) f).up) (((Web.ten _ (S.line A s) (S.V.o B))))) =
      (Web.ten _ (S.line A s) (S.V.o B)) := by
  let g := (Gate.ctrl (A := A) (B := B) (C := B) f).up
  have h : (Web.act _ g (dil s ((Web.ten _ (S.d A) (S.W.o B))))) = dil s ((Web.ten _ (S.d A) (S.W.o B))) :=
    (G.act_dil g _ s).trans (congrArg (dil s) (S.ctrl (A := A) (B := B) f))
  rw [← G.ten_dil, dil_zero] at h
  have hp := congrArg (fun x : S.W ((Reg.prod A B)) => S.horizon.project x) h
  change S.horizon.project ((Web.act _ g (((Web.ten _ (dil s (S.d A)) (S.W.o B)))))) =
    S.horizon.project ((Web.ten _ (dil s (S.d A)) (S.W.o B))) at hp
  rw [S.horizon.project_act, S.horizon.project_ten, S.line_project A hs,
    S.horizon.project_zero] at hp
  exact hp

lemma control (f : ∀ i, A i → (B i ≃ B i)) {t u : ℝ} (h : u ≤ t) :
    (Web.act _ ((Gate.ctrl (A := A) (B := B) (C := B) f).up) (((Web.ten _ (S.line A t) (S.line B u))))) =
      (Web.ten _ (S.line A t) (S.line B u)) := by
  let g := (Gate.ctrl (A := A) (B := B) (C := B) f).up
  have he := S.control_zero (A := A) (B := B) f (sub_nonneg.mpr h)
  have e : S.horizon.glide ((Web.act _ g (((Web.ten _ (S.line A (t-u)) (S.V.o B)))))) u =
      S.horizon.glide ((Web.ten _ (S.line A (t-u)) (S.V.o B))) u :=
    congrArg (fun x : S.V ((Reg.prod A B)) => S.horizon.glide x u) he
  rw [S.horizon.glide_act, S.horizon.glide_ten, S.glide_line, sub_add_cancel] at e
  exact e

private def withIdentity (W : Web (Ent.frame .single)) (l : ∀ A, ℝ → W A)
    (zero : ∀ A, l A 0 = 0)
    (center : ∀ A t, Center (l A t))
    (speed : ∀ A t u, dist (l A t) (l A u) = |t - u| * Real.sqrt A.rate)
    (act : ∀ {A B : Reg .single} (g : Gate A B) t, W.act g.up (l A t) = l B t)
    (ten : ∀ A B t, W.ten (l A t) (l B t) = l (Reg.prod A B) t)
    (ctrl : ∀ {A B : Reg .single} (f : ∀ i, A i → (B i ≃ B i)) {t u}, u ≤ t →
      W.act (Gate.ctrl (A := A) (B := B) (C := B) f).up (W.ten (l A t) (l B u)) =
        W.ten (l A t) (l B u)) :
    Anchors W (Recode.refl (Ent.frame .single)) 1 where
  line := l
  zero := zero
  center := center
  speed A t u := (speed A t u).trans (one_mul _).symm
  act := act
  ten A B t := (W.act_id _).trans (ten A B t)
  control {A B} f {t u} h := by
    let z := W.ten (l A t) (l B u)
    change W.act (Gate.ctrl (A := A) (B := B) (C := B) f).up
      (W.act ((Ent.frame .single).id _) z) = W.act ((Ent.frame .single).id _) z
    rw [W.act_id]
    exact ctrl f h

lemma line_center (A : Reg .single) (t : ℝ) : Center (S.line A t) := by
  apply TrivialCenter.center
  exact (S.horizon.len_glide (S.V.o A) t).trans len_zero

def anchors : Anchors S.V (Recode.refl (Ent.frame .single)) 1 :=
  withIdentity S.V S.line (fun A => Tra.slide_zero (D := S.horizon.D A) 0)
    S.line_center S.line_dist S.line_act S.line_ten S.control

private lemma slide_defect {X : Type 1} [Cat X] {D : Tits X} (x : Tra D) (t : ℝ) :
    pair x (Tra.slide 0 t) + pair x (Tra.slide 0 (-t)) = 0 := by
  letI : Tra.LongitudeTheory D := Tra.longitudeTheory D
  rw [pair_comm x, pair_comm x, Tra.pair_slide, Tra.pair_slide,
    pair_zero_left, zero_add, zero_add, neg_mul, add_neg_cancel]

lemma fits_iff (x : S.V A) : S.anchors.Fits (A := A) x ↔ len x = 0 :=
  ⟨fun h => h.center.len_zero,
    fun h => ⟨TrivialCenter.center x h, slide_defect (D := S.horizon.D A) x⟩⟩

abbrev pith : Ent.Extract.Pith S.anchors := Ent.Extract.full S.anchors

abbrev geo : Geo .single := S.pith.geo

instance : Conical S.geo where
  scale {A} t x := S.pith.pack (A := A) (dil t (S.pith.val x))
    ((S.fits_iff (A := A) _).mpr (((S.pith.fits (S.pith.mem x)).center.dil t).len_zero))
  nonpos ht _ := S.pith.ext (dil_nonpos ht _)
  one _ := S.pith.ext (dil_one _)
  mul ht hr _ := S.pith.ext (dil_mul ht hr _)
  dist_scale ht x y := dist_dil ht (S.pith.val x) (S.pith.val y)
  radial ht hr x := dist_dil_self ht hr (S.pith.val x)

def site : Site S.geo S.V (Recode.refl (Ent.frame .single)) where
  apply x := S.pith.val x
  dist x y := S.pith.dist_val x y
  zero {A} := S.pith.val_zero (A := A)
  act g x := S.pith.val_act g x
  tensor x y := S.pith.val_ten x y

def embed (x : S.geo A) : S.V A := S.pith.val x

lemma site_apply (x : S.geo A) : S.site x = S.embed x := rfl

lemma isometry (A : Reg .single) : Isometry (S.embed (A := A)) := S.pith.iso

@[simp] lemma embed_zero : S.embed (0 : S.geo A) = 0 := rfl

@[simp] lemma embed_dist (x y : S.geo A) : dist (S.embed x) (S.embed y) = dist x y := rfl

lemma embed_len (x : S.geo A) : len (S.embed x) = 0 :=
  (S.pith.fits (S.pith.mem x)).center.len_zero

lemma range_embed (A : Reg .single) :
    Set.range (S.embed (A := A)) = {x : S.V A | len x = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact S.embed_len y
  · intro hx
    exact ⟨S.pith.pack (A := A) x ((S.fits_iff x).mpr hx), rfl⟩

lemma embed_anchor (A : Reg .single) (t : ℝ) :
    S.embed (anch S.geo A t) = S.line A t := S.pith.val_anchor t

lemma site_record (A : Reg .single) :
    S.site (anch S.geo A 1) = S.horizon.project (S.d A) :=
  (S.embed_anchor A 1).trans (S.project_record A).symm

lemma embed_act (g : Gate A B) (x : S.geo A) :
    S.embed (g.act x) = (Web.act _ g.up (S.embed x)) := S.site.act g x

lemma embed_ten (x : S.geo A) (y : S.geo B) :
    S.embed ((tensor x y)) = (Web.ten _ (S.embed x) (S.embed y)) :=
  (S.site.tensor x y).trans (S.V.act_id _)

lemma embed_dil (t : ℝ) (x : S.geo A) :
    S.embed (dil t x) = dil t (S.embed x) := rfl

lemma embed_cadd (x y : S.geo A) :
    S.embed (cadd x y) = cadd (S.embed x) (S.embed y) :=
  similarity_cadd (f := S.embed (A := A)) (c := 1) S.embed_zero
    (fun a b => by rw [S.embed_dist, one_mul]) x y

lemma embed_shift (x : S.geo A) (t : ℝ) :
    S.embed (shift x t) = S.horizon.glide (S.embed x) t := by
  rw [← cadd_anchor, S.embed_cadd]
  change cadd (S.embed x) (S.embed (anch S.geo A t)) = _
  rw [S.embed_anchor]
  exact (Tra.slide_cone (D := S.horizon.D A) (S.embed x) t).symm

theorem realization (A : Reg .single) :
    ∃ (X : Type 1) (_ : BTCone X) (j : S.geo A → X), j 0 = 0 ∧ Isometry j :=
  ⟨S.V A, inferInstance, S.embed, S.embed_zero, S.isometry A⟩

end Source

structure Rays (W : Web (Ent.frame .single)) [Lat W] where
  v (A : Reg .single) : ℝ → W A
  zero (A) : v A 0 = 0
  neutral (A) {t : ℝ} : 0 ≤ t → len (v A t) = 0
  speed (A) {s t : ℝ} : 0 ≤ s → 0 ≤ t →
    dist (v A s) (v A t) = |t - s| * Real.sqrt A.rate
  act {A B : Reg .single} (g : Gate A B) {t : ℝ} :
    0 ≤ t → (Web.act _ g.up (v A t)) = v B t
  ten (A B) {t : ℝ} : 0 ≤ t → v ((Reg.prod A B)) t = (Web.ten _ (v A t) (v B t))
  ctrl {A B : Reg .single} (f : ∀ i, A i → (B i ≃ B i)) {t : ℝ} :
    0 ≤ t → (Web.act _ ((Gate.ctrl (A := A) (B := B) (C := B) f).up) (((Web.ten _ (v A t) (W.o B))))) =
      (Web.ten _ (v A t) (W.o B))

namespace Rays

variable {W : Web (Ent.frame .single)} [Lat W] (R : Rays W)

lemma size_one (A : Reg .single) : size (R.v A 1) = Real.sqrt A.rate := by
  rw [size, ← R.zero A, R.speed A zero_le_one le_rfl]
  simp

def dir (A : Reg .single) : Tits (W A) where
  path t := R.v A (max t 0)
  isRay := by
    refine isRay_of_dist (v := Real.sqrt A.rate) ?_
    intro s t hs ht
    change dist (R.v A (max s 0)) (R.v A (max t 0)) = |s - t| * Real.sqrt A.rate
    rw [max_eq_left hs, max_eq_left ht, R.speed A hs ht, abs_sub_comm t s]
  nonpos t ht := by rw [max_eq_right ht, R.zero]

lemma dir_apply (A : Reg .single) {t : ℝ} (ht : 0 ≤ t) : R.dir A t = R.v A t :=
  congrArg (R.v A) (max_eq_left ht)

lemma v_eq_dil [Conic W] (A : Reg .single) {t : ℝ} (ht : 0 ≤ t) :
    R.v A t = dil t (R.v A 1) := by
  rw [← R.dir_apply A ht, (R.dir A).as_dil t, R.dir_apply A zero_le_one]

variable [AllTight W] [TrivialCenter W]

abbrev direct [Conic W] : Source where
  W := W
  d A := R.v A 1
  neutral A := R.neutral A zero_le_one
  speed := R.size_one
  act g := R.act g zero_le_one
  ten A B := (R.ten A B zero_le_one).symm
  ctrl {A B} f := R.ctrl (A := A) (B := B) f zero_le_one

lemma direct_project [Conic W] (A : Reg .single) {t : ℝ} (ht : 0 ≤ t) :
    R.direct.horizon.project (R.v A t) = R.direct.line A t := by
  rw [R.v_eq_dil A ht]
  exact R.direct.line_project A ht

open C02.Sync

set_option maxHeartbeats 1000000 in
abbrev viaSky : Source where
  W := sky W
  tight := { tight := fun {A} x => AR.bt_tight (X := Tits (W A)) x }
  trivialCenter := sky_trivial (W := W) inferInstance
  d := R.dir
  neutral A := (sky_len (W := W) (A := A) (R.dir A)).trans (by
    change len (R.dir A 1) = 0
    rw [R.dir_apply A zero_le_one, R.neutral A zero_le_one])
  speed A := (sky_size (W := W) (A := A) (R.dir A)).trans (by
    change size (R.dir A 1) = _
    rw [R.dir_apply A zero_le_one, R.size_one])
  act {A B} g := by
    apply sky_ext (W := W) (A := B)
    intro t
    rw [atTime_act]
    exact R.act g (le_max_right t 0)
  ten A B := by
    apply sky_ext (W := W) (A := (Reg.prod A B))
    intro t
    rw [atTime_ten]
    exact (R.ten A B (le_max_right t 0)).symm
  ctrl {A B} f := by
    apply sky_ext (W := W) (A := (Reg.prod A B))
    intro t
    rw [atTime_act, atTime_ten, atTime_zero]
    exact R.ctrl (A := A) (B := B) f (le_max_right t 0)

lemma sky_time_one (A : Reg .single) {t : ℝ} (ht : 0 ≤ t) :
    atTime (W := W) (A := A) 1 (dil t (R.viaSky.d A)) = R.v A t := by
  change atTime (W := W) (A := A) 1 (dil t (R.dir A : sky W A)) = R.v A t
  rw [atTime_dil ht, mul_one]
  exact R.dir_apply A ht

end Rays
end Conjectures.Bsd.BookModel.PositiveGeo

end
end
end FromPositiveGeo
