import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.SP01Portal
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.SP02Portal
import Mathlib.Analysis.SpecificLimits.Basic


section











section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

abbrev Index (s : ScoreScale I) (C : I → Stage) :=
  {X : ObFam C // s.Fits X}

variable (F : Forest s C) {X Y : ObFam C}

def adm (U : AddSubgroup (F.Point X)) : Prop :=
  ∃ V, F.cut V = U

def wt (U : AddSubgroup (F.Point X)) : ℝ :=
  s.score fun i => len (Function.invFun F.cut U i)

theorem bound_len (h : s.Fits X) (U : X.Cuts) : s.Bound (fun i => len (U i)) :=
  h.mono (fun _ => Cut.len_nonneg _) (fun _ => Cut.len_le_vol _)

theorem score_le (h : s.Fits X) {U V : X.Cuts} (e : F.cut U ≤ F.cut V) :
    s.score (fun i => len (U i)) ≤ s.score (fun i => len (V i)) :=
  sub_nonpos.mp <| ((bound_len h U).reads.sub (bound_len h V).reads).le
    ((F.cut_le_iff ..).mp e) (fun _ => sub_le_gap ..)

theorem wt_cut (h : s.Fits X) (U : X.Cuts) :
    F.wt (F.cut U) = s.score (fun i => len (U i)) := by
  have e : F.cut (Function.invFun F.cut (F.cut U)) = F.cut U :=
    Function.invFun_eq ⟨_, rfl⟩
  exact le_antisymm (F.score_le h e.le) (F.score_le h e.ge)

theorem reads (h : s.Fits X) (U : X.Cuts) :
    s.Reads (fun i => len (U i)) (F.wt (F.cut U)) := by
  rw [F.wt_cut h]; exact (bound_len h U).reads

def wire (X Y : ObFam C) : AddSubgroup (F.Point X →+ F.Point Y) :=
  { carrier := Set.range F.map, zero_mem' := ⟨_, F.map_zero_map ..⟩, add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_, F.map_add_map f g⟩, neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨_, F.map_neg_map f⟩ }

theorem map_ker (f : X.Arrow Y) :
    (F.map f).ker = F.cut (fun i => (f i).ker) := by
  simp only [← Hom.comap_bot, cut_comap, cut_bot]; rfl

theorem map_range (f : X.Arrow Y) :
    (F.map f).range = F.cut (fun i => (f i).range) := by
  simp only [← Hom.map_top, cut_map, cut_top]
  ext; simp [AddSubgroup.mem_map]

theorem map_injective {f : X.Arrow Y} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (F.map f) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, map_ker]
  simp [Hom.ker_eq_bot.mpr (hf _), cut_bot]

theorem map_surjective {f : X.Arrow Y} (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (F.map f) := by
  rw [← AddMonoidHom.range_eq_top, map_range]
  simp [Hom.range_eq_top.mpr (hf _), cut_top]

abbrev Model (i : Index s C) := F.Point i.val

theorem has_prod (i j : Index s C) :
    ∃ k : Index s C,
      ∃ p ∈ F.wire k.val i.val, ∃ q ∈ F.wire k.val j.val,
      ∃ l ∈ F.wire i.val k.val, ∃ r ∈ F.wire j.val k.val,
      (∀ x y, p (l x + r y) = x ∧ q (l x + r y) = y) ∧ ∀ z, l (p z) + r (q z) = z := by
  rcases i with ⟨X,h⟩; rcases j with ⟨Y,h'⟩
  let Z : ObFam C := fun i => Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod (X i) (Y i)
  let p : Z.Arrow X := fun _ => fst ..
  let q : Z.Arrow Y := fun _ => snd ..
  let l : X.Arrow Z := fun _ => inl ..
  let r : Y.Arrow Z := fun _ => inr ..
  refine ⟨⟨Z, (h.add h').congr fun _ => (vol_prod ..).symm⟩, F.map p, ⟨_, rfl⟩,
    F.map q, ⟨_, rfl⟩, F.map l, ⟨_, rfl⟩, F.map r, ⟨_, rfl⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := F.classOf_surj x
    obtain ⟨y,rfl⟩ := F.classOf_surj y
    simp only [map, act_class, ← map_add F.classOf, classOf_eq]
    constructor <;> intro t <;> refine Eventually.of_forall fun a i w => ?_
    · simp only [actRep_apply, AddSubgroup.coe_add, Pi.add_apply, sub_zero]
      exact add_zero _
    · simp only [actRep_apply, AddSubgroup.coe_add, Pi.add_apply, sub_zero]
      exact zero_add _
  · intro z
    obtain ⟨z,rfl⟩ := F.classOf_surj z
    simp only [map, act_class, ← map_add F.classOf, classOf_eq]
    intro t; refine Eventually.of_forall fun a i w => ?_
    simp only [AddSubgroup.coe_add, Pi.add_apply, actRep_apply, sub_zero]
    exact Prod.ext (add_zero _) (zero_add _)

def present : Presentation F.Model where
  adm _ := F.adm
  wt _ := F.wt
  wire _ _ := F.wire _ _
  id _ := ⟨_, F.map_id _⟩
  comp := by rintro _ _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.map_comp ..⟩
  adm_bot _ := ⟨_, F.cut_bot _⟩
  adm_top _ := ⟨_, F.cut_top _⟩
  adm_inf := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_inf ..⟩
  adm_sup := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_sup ..⟩
  wt_bot i := by
    rw [← F.cut_bot, F.wt_cut i.property]
    have h0 : (fun j => len (⊥ : (i.val j).Cut)) = fun _ => 0 := funext fun _ => Cut.len_bot
    exact (congrArg s.score h0).trans s.reads_zero.score
  wt_mono := by
    rintro ⟨X,h⟩ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩ e
    rw [F.wt_cut h, F.wt_cut h]
    exact F.score_le h e
  wt_val := by
    rintro ⟨X,h⟩ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    rw [← cut_inf, ← cut_sup]
    exact (((F.reads h _).add (F.reads h _)).congr fun i => len_val (U i) (V i)).unique
      ((F.reads h U).add (F.reads h V))
  adm_map := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_map ..⟩
  adm_comap := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, F.cut_comap ..⟩
  wt_map := by
    rintro ⟨X,h⟩ ⟨Y,k⟩ _ _ ⟨f,rfl⟩ ⟨U,rfl⟩
    rw [← cut_map, map_ker, ← cut_inf]
    exact (((F.reads k _).add (F.reads h _)).congr fun i => (f i).rank (U i)).unique
      (F.reads h U)
  has := ⟨⟨fun i => (C i).pi (fun x : Empty => x.elim),
    s.bound_zero.congr fun _ => by simp [vol_pi]⟩⟩
  sub := by
    rintro ⟨X,h⟩ _ ⟨U,rfl⟩
    let f : (ObFam.Arrow (fun i => (U i).sub) X) := fun i => (U i).incl
    refine ⟨⟨_, (bound_len h U).congr (fun i => (U i).vol_sub.symm)⟩, F.map f, ⟨_, rfl⟩,
      F.map_injective (fun i => (U i).incl_injective), ?_⟩
    simp [map_range, f, Cut.range_incl]
  quo := by
    rintro ⟨X,h⟩ _ ⟨U,rfl⟩
    let f : X.Arrow (fun i => (U i).quot) := fun i => (U i).proj
    refine ⟨⟨_, (h.sub (bound_len h U)).congr (fun i => (U i).vol_quot.symm)⟩, F.map f, ⟨_, rfl⟩,
      F.map_surjective (fun i => (U i).proj_surjective), ?_⟩
    simp [map_ker, f, Cut.ker_proj]
  prod := F.has_prod

abbrev D := F.present.stage

def obj (h : s.Fits X) : F.D.Obj := F.present.obj ⟨X,h⟩

def transMap (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) :
    Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (F.obj h) (F.obj k) :=
  ⟨_, F.present.hom (i := ⟨_,h⟩) (j := ⟨_,k⟩) (f := F.map f) ⟨_, rfl⟩⟩

def portal : StagePortal s C F.D where
  base _ := F.obj
  transCut h U := ⟨F.cut U, ⟨U, rfl⟩⟩
  transMap := F.transMap
  transCut_top _ := Cut.sg_injective (F.cut_top _)
  transCut_bot _ := Cut.sg_injective (F.cut_bot _)
  transCut_inf _ U V := Cut.sg_injective (F.cut_inf U V)
  transCut_sup _ U V := Cut.sg_injective (F.cut_sup U V)
  transCut_len := F.reads
  transMap_id {X} _ := Hom.ext (without_expected_type DFunLike.congr_fun (F.map_id X))
  transMap_add _ _ f g := Hom.ext (without_expected_type DFunLike.congr_fun (F.map_add_map f g))
  transMap_comp _ _ _ g f := Hom.ext (without_expected_type DFunLike.congr_fun (F.map_comp g f))
  transCut_map _ _ f U := Cut.sg_injective (F.cut_map f U)
  transCut_comap _ _ f U := Cut.sg_injective (F.cut_comap f U)
  transCut_surj _ V := by
    obtain ⟨U,hU⟩ := V.adm
    exact ⟨U, Cut.sg_injective hU⟩
  covers x := ⟨_, _, ⟨F.present.iso x⟩⟩

end Forest
end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end


section









section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

variable (F : Forest s C)
variable {X Y Z : ObFam C}

def source (x : F.D.Obj) : ObFam C := (F.present.tag x).index.val
theorem fits_source (x : F.D.Obj) : s.Fits (F.source x) := (F.present.tag x).index.property
def chart (x : F.D.Obj) : F.Point (F.source x) ≃+ x := (F.present.tag x).e

def Seed (t : ℝ) (x y : F.D.Obj) (m : x → y) : Prop :=
  ∃ (f : Maps (F.source x) (F.source y)) (hf : F.Semi t f),
    ∀ a, m (F.chart x a) = F.chart y (F.act t f hf a)

theorem seed_zero {x y} {m} (h : F.Seed 0 x y m) : IsHom x y m := by
  obtain ⟨f,hf,h⟩ := h
  let g : (F.source x).Arrow (F.source y) :=
    fun i => ⟨_, (F.M i).zero.mp (hf i)⟩
  let ix : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (F.obj (F.fits_source x)) x := F.present.iso x
  let iy : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (F.obj (F.fits_source y)) y := F.present.iso y
  let j := iy.hom.comp (F.transMap (F.fits_source x) (F.fits_source y) g)
  have e : (fun a => m (ix.hom a)) = j := funext h
  exact IsHom.of_comp_surjective ix.hom ix.surjective (e.symm ▸ j.isHom)

theorem seed_wire {x y : F.D.Obj} {m} (h : m ∈ F.D.wire x.mark y.mark) :
    F.Seed 0 x y m := by
  change ∃ f : (F.source x).Arrow (F.source y),
    F.map f = (F.present.tag x).unwrap (F.present.tag y) m at h
  obtain ⟨f,h⟩ := h
  refine ⟨_, F.semi_arrow f, fun a => ?_⟩
  have e : F.map f a = (F.chart y).symm (m (F.chart x a)) :=
    DFunLike.congr_fun h a
  exact ((F.chart y).eq_symm_apply.mp e).symm

theorem seed_comp {x y z : F.D.Obj} {t u m n}
    (h : F.Seed t x y m) (k : F.Seed u y z n) :
    F.Seed (t+u) x z (fun a => n (m a)) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  refine ⟨fun i a => g i (f i a), fun i => (F.M i).comp (hf i) (hg i), fun a => ?_⟩
  dsimp only
  rw [h, k, ← F.act_comp t u f hf g hg]
  rfl

def moved (t : ℝ) (X : ObFam C) : ObFam C :=
  fun i => (F.M i).twist t (X i)

theorem fits_moved (t) (h : s.Fits X) : s.Fits (F.moved t X) :=
  h.congr fun i => ((F.M i).tw_wt t (X i)).symm

def up (t) (X : ObFam C) : F.Point X →+ F.Point (F.moved t X) :=
  F.act t (fun _ a => a) (fun i => (F.M i).push t (X i))

def down (t) (X : ObFam C) : F.Point (F.moved t X) →+ F.Point X :=
  F.act (-t) (fun _ a => a) (fun i => (F.M i).pull t (X i))

theorem down_up (t) (a : F.Point X) : F.down t X (F.up t X a) = a := by
  have e : (F.down t X).comp (F.up t X) = AddMonoidHom.id _ := by
    erw [down, up, act_comp, ← F.map_id X, map]
    exact F.act_congr (add_neg_cancel _) rfl
  exact DFunLike.congr_fun e a

theorem up_down (t) (a : F.Point (F.moved t X)) : F.up t X (F.down t X a) = a := by
  have e : (F.up t X).comp (F.down t X) = AddMonoidHom.id _ := by
    erw [down, up, act_comp, ← F.map_id (F.moved t X), map]
    exact F.act_congr (neg_add_cancel _) rfl
  exact DFunLike.congr_fun e a

def descend (t) (X : ObFam C) : F.Point (F.moved t X) ≃+ F.Point X where
  __ := F.down t X
  invFun := F.up t X
  left_inv := F.up_down t
  right_inv := F.down_up t

def twistMark (t : ℝ) (x : F.D.Obj) : F.D.Mark x :=
  ⟨⟨_, F.fits_moved t (F.fits_source x)⟩, (F.descend t (F.source x)).trans (F.chart x)⟩

theorem adm_twistMark (t : ℝ) (x : F.D.Obj) (U) :
    F.D.adm (F.twistMark t x) U ↔ F.D.adm x.mark U := by
  let A := F.source x
  let B := F.moved t A
  let c := F.chart x
  let d := (F.descend t A).trans c
  change (∃ V : B.Cuts, F.cut V = U.comap d) ↔ ∃ V : A.Cuts, F.cut V = U.comap c
  constructor
  · rintro ⟨V,hV⟩
    let W : A.Cuts := fun i => ⟨(V i).sg, ((F.M i).tw_adm t (A i) _).mp (V i).adm⟩
    refine ⟨W, ?_⟩
    ext a
    have e : F.up t A a ∈ F.cut V ↔ a ∈ F.cut W :=
      F.mem_cut_act (X := A) (Y := B) (U := W) (V := V) t (fun _ a => a)
        (fun i => (F.M i).push t (A i)) (fun _ _ => Iff.rfl) a
    rw [← e, hV]
    change c (F.down t A (F.up t A a)) ∈ U ↔ c a ∈ U
    rw [down_up]
  · rintro ⟨V,hV⟩
    let W : B.Cuts := fun i => twistCut (F.M i) t (V i)
    refine ⟨W, ?_⟩
    ext a
    have e : F.down t A a ∈ F.cut V ↔ a ∈ F.cut W :=
      F.mem_cut_act (X := B) (Y := A) (U := W) (V := V) (-t) (fun _ a => a)
        (fun i => (F.M i).pull t (A i)) (fun _ _ => Iff.rfl) a
    rw [← e, hV]; rfl

theorem vol_twistMark (t : ℝ) (x : F.D.Obj) :
    F.D.wt (F.twistMark t x) ⊤ = x.vol := by
  let A := F.source x
  let B := F.moved t A
  have h : s.Fits A := F.fits_source x
  have k : s.Fits B := F.fits_moved t h
  change F.wt (X := B) ⊤ = F.wt (X := A) ⊤
  rw [← F.cut_top A, ← F.cut_top B, F.wt_cut h, F.wt_cut k]
  exact congrArg s.score (funext fun i => (F.M i).tw_wt t (A i))

def seed : F.D.MotionSeed where
  Seed := F.Seed
  zero := F.seed_zero
  wire := F.seed_wire
  comp := F.seed_comp
  tw := F.twistMark
  push t x := ⟨fun _ a => a, fun i => (F.M i).push t (F.source x i),
    fun a => congrArg (F.chart x) (F.down_up t a).symm⟩
  pull t x := ⟨fun _ a => a, fun i => (F.M i).pull t (F.source x i), fun _ => rfl⟩
  adm := F.adm_twistMark
  vol := F.vol_twistMark

abbrev motion (u : ℝ) (hu : 0 < u) := F.seed.motion u hu

variable {x y z : F.D.Obj}

theorem act_semi (u hu) (h : s.Fits X) (k : s.Fits Y) (t) (f : Maps X Y) (hf : F.Semi t f) :
    (F.motion u hu).Semi t (F.obj h) (F.obj k) (F.act t f hf) :=
  F.seed.semi u hu ⟨f, hf, fun _ => rfl⟩

def pre (l : F.portal.Link X x) : x →+ F.Point X := l.iso.symm.hom.toAdd
def post (l : F.portal.Link X x) : F.Point X →+ x := l.iso.hom.toAdd

theorem pre_post (l : F.portal.Link X x) (a) : F.pre l (F.post l a) = a :=
  l.iso.symm_apply_apply a

def mapSemi (l : F.portal.Link X x) (m : F.portal.Link Y y) (t)
    (f : Maps X Y) (hf : F.Semi t f) : x →+ y :=
  (F.post m).comp ((F.act t f hf).comp (F.pre l))

def swing (u hu) : F.portal.Swing F.M (F.motion u hu) where
  mapSemi := F.mapSemi
  semi l m t f hf := by
    have h := F.act_semi u hu l.bound m.bound t f hf
    exact without_expected_type (h.pre l.iso.symm.hom.isHom).post m.iso.hom.isHom
  mapSemi_zero _ _ _ := rfl
  mapSemi_comp l m n t t' f hf g hg := by
    ext a
    simp only [mapSemi, AddMonoidHom.comp_apply, pre_post]
    rw [← F.act_comp t t' f hf g hg]
    rfl

end Forest
end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end


section


section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.CAT

open Set Metric Real Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {x y z : ∀ i, X i}

namespace UL


def Near (U : Ultrafilter ι) (x y : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ C

theorem Near.refl (x : ∀ i, X i) : Near U x x :=
  ⟨0, Eventually.of_forall fun _ => (dist_self _).le⟩

theorem Near.symm : Near U x y → Near U y x := fun ⟨C, h⟩ =>
  ⟨C, h.mono fun _ h => (dist_comm ..).le.trans h⟩

theorem Near.trans : Near U x y → Near U y z → Near U x z :=
  fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, (h.and h').mono fun i hi =>
    (dist_triangle _ (y i) _).trans (add_le_add hi.1 hi.2)⟩

theorem Near.of_le_tendsto {f : ι → ℝ} {a : ℝ} (hf : Tendsto f U (𝓝 a))
    (h : ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ f i) : Near U x y :=
  ⟨a + 1, (h.and (hf.eventually_lt_const (lt_add_one a))).mono fun _ hi =>
    hi.1.trans hi.2.le⟩

theorem Near.of_tendsto {a : ℝ}
    (h : Tendsto (fun i => dist (x i) (y i)) U (𝓝 a)) : Near U x y :=
  .of_le_tendsto h <| Eventually.of_forall fun _ => le_rfl

theorem Near.tendsto (h : Near U x y) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (limUnder (U : Filter ι)
      (fun i => dist (x i) (y i)))) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    (U.map fun i => dist (x i) (y i)) (hC.mono fun _ hi => ⟨dist_nonneg, hi⟩)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

structure Pre (U : Ultrafilter ι) (o : ∀ i, X i) where
  val : ∀ i, X i
  bound : Near U val o

def preDist (x y : Pre U o) : ℝ :=
  limUnder (U : Filter ι) (fun i => dist (x.val i) (y.val i))

lemma tendsto_preDist (x y : Pre U o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter ι) (𝓝 (preDist x y)) :=
  (x.bound.trans y.bound.symm).tendsto

instance : PseudoMetricSpace (Pre U o) where
  dist := preDist
  dist_self x :=
    tendsto_nhds_unique (tendsto_preDist x x) (by simp)
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_preDist x z)
    ((tendsto_preDist x y).add (tendsto_preDist y z))
    (Eventually.of_forall fun i => dist_triangle (x.val i) (y.val i) (z.val i))

end UL


def UL (U : Ultrafilter ι) (o : ∀ i, X i) := SeparationQuotient (UL.Pre U o)

namespace UL

instance : MetricSpace (UL U o) := inferInstanceAs (MetricSpace (SeparationQuotient _))

def Near.pt (h : Near U x o) : UL U o := SeparationQuotient.mk (Pre.mk x h)

variable {a b : UL U o}


def Lim (x : ∀ i, X i) (a : UL U o) : Prop :=
  ∃ h : Near U x o, h.pt = a

theorem Near.lim_pt (h : Near U x o) : Lim x h.pt := ⟨h, rfl⟩

theorem Near.lim (h : Near U x o) : ∃ a : UL U o, Lim x a := ⟨_, h.lim_pt⟩

theorem Lim.bounded : Lim x a → Near U x o := fun ⟨h, _⟩ => h

theorem Lim.unique : Lim x a → Lim x b → a = b :=
  fun ⟨_, h⟩ ⟨_, h'⟩ => h.symm.trans h'

theorem Lim.dist : Lim x a → Lim y b → Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  rintro ⟨hx, rfl⟩ ⟨hy, rfl⟩
  exact tendsto_preDist (Pre.mk x hx) (Pre.mk y hy)

theorem exists_lim (a : UL U o) : ∃ x, Lim x a := by
  obtain ⟨z, hz⟩ := SeparationQuotient.surjective_mk a
  exact ⟨z.val, z.bound, hz⟩

def rep (a : UL U o) := (exists_lim a).choose

theorem lim_rep (a : UL U o) : Lim a.rep a := (exists_lim a).choose_spec

theorem Lim.eq_iff (hx : Lim x a) (hy : Lim y b) :
    a = b ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ hx.dist hy, tendsto_nhds_unique (hx.dist hy)⟩

theorem Lim.congr_dist (hx : Lim x a)
    (h : Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0)) : Lim y a := by
  obtain ⟨c, hc⟩ := ((Near.of_tendsto h).symm.trans hx.bounded).lim
  rwa [(hx.eq_iff hc).mpr h]

theorem Lim.congr (hx : Lim x a)
    (h : ∀ᶠ i in (U : Filter ι), x i = y i) : Lim y a :=
  hx.congr_dist <| tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm)

def base (U : Ultrafilter ι) (o : ∀ i, X i) : UL U o := (Near.refl _).pt

theorem lim_base : Lim o (base U o) := (Near.refl _).lim_pt

instance : Nonempty (UL U o) := ⟨base U o⟩


class Free (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop

lemma diagonal [Free U] {P : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ᶠ i in (U : Filter ι), P (d i) i := by
  classical
  obtain ⟨n, hn⟩ := Free.exists_tendsto (U := U)
  refine ⟨fun i => Nat.findGreatest (fun k => P k i) (n i), tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop j), h j] with _ hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le (n i)) hi

lemma Free.of_nat {U : Ultrafilter ℕ} (h : (U : Filter ℕ) ≤ atTop) : Free U :=
  ⟨id, tendsto_id.mono_left h⟩

instance : Free (hyperfilter ℕ) := Free.of_nat Nat.hyperfilter_le_atTop

instance [Free U] : CompleteSpace (UL U o) := by
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  apply Metric.complete_of_convergent_controlled_sequences b (fun j => by dsimp [b]; positivity)
  intro q hq
  obtain ⟨d, hd, hg⟩ := diagonal (U := U) (P := fun k i =>
    ∀ j ∈ Finset.Iic k, dist ((q j).rep i) ((q k).rep i) < b j) fun k =>
      (Finset.eventually_all _).mpr fun j hj =>
        ((q j).lim_rep.dist (q k).lim_rep).eventually_lt_const
          (hq j j k le_rfl (Finset.mem_Iic.mp hj))
  let x := fun i => (q (d i)).rep i
  have hx (j : ℕ) : ∀ᶠ i in (U : Filter ι), dist ((q j).rep i) (x i) ≤ b j := by
    filter_upwards [hg, hd.eventually (eventually_ge_atTop j)] with _ hg' hj
    exact (hg' _ (Finset.mem_Iic.mpr hj)).le
  obtain ⟨a, ha⟩ := ((show Near U _ x from ⟨_, hx 0⟩).symm.trans (q 0).lim_rep.bounded).lim
  exact ⟨a, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg)
      (fun j => le_of_tendsto ((q j).lim_rep.dist ha) (hx j))
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

end UL

end Conjectures.Bsd.ShaAvTensorV1.CAT
end
end
end


section






section

noncomputable section

open Filter Topology

namespace Conjectures.Bsd.ShaAvStagePortalV1.SF

namespace ScoreScale

variable {I : Type} (s : ScoreScale I)

open Conjectures.Bsd.ShaAvTensorV1.CAT in


theorem diagonal (hs : s.Free)
    {X : I → Type*} {K : Type*} [Countable K]
    (f : K → ∀ i, X i → ℝ) (t : K → ℝ) (p : ∀ i, X i → Prop)
    (h : ∀ (F : Finset K) ε, 0 < ε → ∃ x : ∀ i, X i,
      (∀ᶠ i in s.filter, p i (x i)) ∧
      ∀ k ∈ F, ∀ᶠ n in s.ultra, dist (s.total (fun i => f k i (x i)) n) (t k) < ε) :
    ∃ x : ∀ i, X i, (∀ᶠ i in s.filter, p i (x i)) ∧
      ∀ k, s.Reads (fun i => f k i (x i)) (t k) := by
  have : UL.Free s.ultra := UL.Free.of_nat hs
  obtain ⟨F,hF⟩ : ∃ F : ℕ → Finset K, Tendsto F atTop atTop := by
    exact exists_seq_tendsto _
  let e (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  choose x xp xk using fun m => h (F m) (e m) (by unfold e; positivity)
  obtain ⟨d,hd,ed⟩ := UL.diagonal fun m =>
    (s.eventually.mp (xp m)).and ((F m).eventually_all.mpr (xk m))
  refine ⟨fun i => x (d (s.round i)) i, s.eventually.mpr ?_, fun k => Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [ed] with n hn i hi
    rw [s.mem_row.mp hi]; exact hn.1 i hi
  · intro ε hε
    have he : Tendsto (fun n => e (d n)) s.ultra (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
    filter_upwards [ed, (hF.comp hd).eventually (eventually_ge_atTop {k}),
      he.eventually_lt_const hε] with n hn hk hε'
    have hk' : k ∈ F (d n) := hk (Finset.mem_singleton_self _)
    have eq : s.total (fun i => f k i (x (d (s.round i)) i)) n =
        s.total (fun i => f k i (x (d n) i)) n :=
      Finset.sum_congr rfl fun i hi => by beta_reduce; rw [s.mem_row.mp hi]
    rw [eq]
    exact (hn.2 k hk').trans hε'

end ScoreScale

end Conjectures.Bsd.ShaAvStagePortalV1.SF
end
end
end


section




















































section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

open Topology

variable {D : Stage}

theorem full_of_free (P : StagePortal s C D) [D.Strict] (hs : s.Free) : D.Full where
  complete x := by
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    choose U hU using fun k => l.cut_surj (u k)
    let f (k : ℕ) (i : I) (V : (X i).Cut) := d1 (U k i) V
    have read k (V : X.Cuts) :
        s.Reads (fun i => f k i (V i)) (dist (u k) (l.cut V)) := by
      rw [← hU k]
      exact (l.reads_gap (U k) V).add (l.reads_gap V (U k))
    have c k : CauchySeq (fun n => dist (u k) (u n)) :=
      ((uniformContinuous_const (b := u k)).dist uniformContinuous_id).comp_cauchySeq hu
    choose t ht using fun k => cauchySeq_tendsto_of_complete (c k)
    obtain ⟨V,-,hV⟩ := s.diagonal hs f t (fun _ _ => True) (by
      intro F ε hε
      obtain ⟨n,hn⟩ := (F.eventually_all.mpr fun k _ => Metric.tendsto_nhds.mp (ht k) ε hε).exists
      refine ⟨U n, Eventually.of_forall fun _ => trivial, fun k hk => ?_⟩
      have r := read k (U n)
      rw [hU] at r
      exact r.tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (hn k hk))))
    refine ⟨l.cut V, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [(read k V).unique (hV k)]
    refine lt_of_le_of_lt (le_of_tendsto (ht k) ?_) (half_lt_self hε)
    exact (eventually_ge_atTop N).mono fun n hn => (hN k hk n hn).le

namespace Forest
variable (F : Forest s C)

theorem strict : F.D.Strict := by
  refine ⟨fun x => ⟨?_⟩⟩
  intro A B h
  obtain ⟨X,⟨l⟩⟩ := F.portal.lift x
  obtain ⟨U,rfl⟩ := l.cut_surj A
  obtain ⟨V,rfl⟩ := l.cut_surj B
  refine lt_of_le_of_ne (len_mono h.le) fun e => h.not_ge ?_
  have hv := l.reads_gap V U
  rw [gap_of_ge h.le, e, sub_self] at hv
  exact l.iso.symm.hom.comap_mono (F.cut_le hv)

theorem bounded : F.D.Bounded := by
  refine ⟨{j // s.Fits (F.S j)}, fun j => F.portal.base _ j.property, fun x => ?_⟩
  obtain ⟨X,⟨l⟩⟩ := F.portal.lift x
  obtain ⟨j,⟨e⟩⟩ := F.cover X
  have h : s.Fits (F.S j) := l.bound.congr fun i => (e i).vol_eq.symm
  exact ⟨⟨j, h⟩, ⟨((F.portal.root h).mapIso l e).symm⟩⟩

end Forest

instance theory : StagePortalTheory where
  motion s _ _ M u hu := by
    obtain ⟨F,rfl⟩ := Forest.exists_of_bounded s M
    have := F.strict
    exact ⟨F.D, F.portal, F.motion u hu, F.bounded, F.strict, F.portal.full_of_free,
      rfl, ⟨F.swing u hu⟩⟩

end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end
