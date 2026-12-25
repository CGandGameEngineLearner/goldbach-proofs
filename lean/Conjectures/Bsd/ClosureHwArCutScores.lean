import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1

/- SPDX-License-Identifier: Apache-2.0
   The cut calculus and the joint score theorem are those of
   openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/HeckeWeil/AR (CutProof, ScoreProof, Flat, Scores, TileScore),
   in the form already verified in Conjectures.Bsd.ClosureExportRadcomC03ext5b1.
   Here every flag presentation of the HwCoreMega export is read as a flag
   presentation of that module, and the lattice flats of the export are
   compared with the maximal cone flats: a closed distributive sublattice
   stable under shifts and dilations has a distributive patch of cuts, so it
   lies in a maximal cone flat, and maximal cone flats are such sublattices. -/

noncomputable section

namespace Conjectures.Bsd.HwArCutScoresBridge

open Set Filter MeasureTheory
open scoped Topology

section SWorld

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type} [Flags X]

structure HFlat (S : Set X) : Prop where
  closed : IsClosed S
  zero_mem : (0 : X) ∈ S
  anchor_mem : ∀ t : ℝ, anchor t ∈ S
  dil_mem : ∀ {x : X}, x ∈ S → ∀ t : ℝ, dil t x ∈ S
  shift_mem : ∀ {x : X}, x ∈ S → ∀ t : ℝ, shift x t ∈ S
  inf_mem : ∀ {x y : X}, x ∈ S → y ∈ S → x ⊓ y ∈ S
  sup_mem : ∀ {x y : X}, x ∈ S → y ∈ S → x ⊔ y ∈ S
  distrib : ∀ {x y z : X}, x ∈ S → y ∈ S → z ∈ S →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

lemma hflat_of_max {S : Set X} (h : MaxFlat S) : HFlat S where
  closed := h.closed
  zero_mem := h.flat.zero_mem
  anchor_mem := h.anchor_mem
  dil_mem := fun hx t => h.flat.dil_mem hx t
  shift_mem := fun hx t => h.shift_mem hx t
  inf_mem := fun hx hy => h.inf_mem hx hy
  sup_mem := fun hx hy => h.sup_mem hx hy
  distrib := fun hx hy hz => h.distrib hx hy hz

def cutsOf (T : Set X) : Set (Obj X) := {U | ∃ x ∈ T, ∃ t : ℝ, cut x t = U}

lemma cut_shift_sub (y : X) (t s : ℝ) : cut (shift y (t - s)) t = cut y s := by
  rw [cut_shift]
  congr 1
  ring

lemma patch_cutsOf {T : Set X} (h : HFlat T) : Patch (cutsOf T) where
  bot_mem := ⟨0, h.zero_mem, 1, by rw [cut_zero]; exact ite_eq_right (by norm_num)⟩
  top_mem := ⟨0, h.zero_mem, 0, by rw [cut_zero]; exact ite_eq_left le_rfl⟩
  inf_mem := by
    rintro _ _ ⟨x, hx, t, rfl⟩ ⟨y, hy, s, rfl⟩
    exact ⟨x ⊓ shift y (t - s), h.inf_mem hx (h.shift_mem hy _), t, by
      rw [cut_inf, cut_shift_sub]⟩
  sup_mem := by
    rintro _ _ ⟨x, hx, t, rfl⟩ ⟨y, hy, s, rfl⟩
    exact ⟨x ⊔ shift y (t - s), h.sup_mem hx (h.shift_mem hy _), t, by
      rw [cut_sup, cut_shift_sub]⟩
  distrib := by
    rintro _ _ _ ⟨x, hx, t, rfl⟩ ⟨y, hy, s, rfl⟩ ⟨z, hz, r, rfl⟩
    have e := congrArg (fun w => cut w t)
      (h.distrib hx (h.shift_mem hy (t - s)) (h.shift_mem hz (t - r)))
    simpa only [cut_inf, cut_sup, cut_shift_sub] using e

lemma exists_max_of_hflat {T : Set X} (h : HFlat T) : ∃ S, MaxFlat S ∧ T ⊆ S := by
  obtain ⟨S, hS, hm⟩ := (patch_flat (patch_cutsOf h)).exists_max
  exact ⟨S, hm, fun x hx => hS (fun t => subset_closure ⟨x, hx, t, rfl⟩)⟩

lemma max_iff {S : Set X} :
    (HFlat S ∧ ∀ T : Set X, HFlat T → S ⊆ T → T = S) ↔ MaxFlat S := by
  constructor
  · rintro ⟨hS, hmax⟩
    obtain ⟨S', hS', hsub⟩ := exists_max_of_hflat hS
    have e := hmax S' (hflat_of_max hS') hsub
    exact e ▸ hS'
  · intro h
    refine ⟨hflat_of_max h, fun T hT hsub => ?_⟩
    obtain ⟨S', hS', hTS⟩ := exists_max_of_hflat hT
    exact (hTS.trans (h.2 hS'.flat (hsub.trans hTS))).antisymm hsub

lemma hflat_supported {D : Set (Obj X)} (hD : Patch D) : HFlat (supported (closure D)) := by
  have d : Panel (closure D) := hD.panel_closure
  have hf : ConeFlat (supported (closure D)) := patch_flat hD
  obtain ⟨S, hS, hm⟩ := hf.exists_max
  exact
    { closed := closed_supported d.closed
      zero_mem := d.zero_supported
      anchor_mem := fun t => d.shift_supported d.zero_supported t
      dil_mem := fun hx t => d.dil_supported hx t
      shift_mem := fun hx t => d.shift_supported hx t
      inf_mem := fun hx hy => d.inf_supported hx hy
      sup_mem := fun hx hy => d.sup_supported hx hy
      distrib := fun hx hy hz => hm.distrib (hS hx) (hS hy) (hS hz) }

end SWorld

section Bridge

open Conjectures.Bsd

abbrev sValLat (L : Type) [i : HwCoreMega.AR.ValLat L] : SeedC03.HeckeWeil.AR.ValLat L :=
  { toLattice := i.toLattice
    len := HwCoreMega.AR.len
    len_mono := HwCoreMega.AR.len_mono
    len_val := HwCoreMega.AR.len_val }

abbrev sRankLat (L : Type) [i : HwCoreMega.AR.RankLat L] : SeedC03.HeckeWeil.AR.RankLat L :=
  { toCompleteLattice := i.toCompleteLattice
    len := HwCoreMega.AR.len
    len_mono := HwCoreMega.AR.len_mono
    len_val := HwCoreMega.AR.len_val
    toMetricSpace := i.toMetricSpace
    len_bot := i.len_bot
    dist_eq_d1 := i.dist_eq_d1
    strict := @SeedC03.HeckeWeil.AR.Strict.mk L (sValLat L) i.strict.strictMono_len
    complete := i.complete }

lemma isFil_s {L : Type} [i : HwCoreMega.AR.RankLat L] {f : ℝ → L}
    (h : HwCoreMega.AR.IsFil f) : @SeedC03.HeckeWeil.AR.IsFil L (sRankLat L) f :=
  @SeedC03.HeckeWeil.AR.IsFil.mk L (sRankLat L) f h.anti h.left h.tail

lemma isFil_h {L : Type} [i : HwCoreMega.AR.RankLat L] {f : ℝ → L}
    (h : @SeedC03.HeckeWeil.AR.IsFil L (sRankLat L) f) : HwCoreMega.AR.IsFil f :=
  ⟨@SeedC03.HeckeWeil.AR.IsFil.anti L (sRankLat L) f h,
    @SeedC03.HeckeWeil.AR.IsFil.left L (sRankLat L) f h,
    @SeedC03.HeckeWeil.AR.IsFil.tail L (sRankLat L) f h⟩

lemma space_of_chord {X : Type} [MetricSpace X] (c : HwCoreMega.AR.CATSpace X) :
    SeedC03.Transcendence.Schanuel.CAT.Space X :=
  ⟨fun a b t => ⟨c.chord a b t, fun z => (c.dist_chord_le a b z t).trans_eq (by ring)⟩⟩

lemma chord_eq {X : Type} [MetricSpace X] (c : HwCoreMega.AR.CATSpace X)
    (x y : X) (t : unitInterval) :
    @SeedC03.Transcendence.Schanuel.CAT.chord X _ (space_of_chord c) x y t = c.chord x y t := by
  symm
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine @SeedC03.Transcendence.Schanuel.CAT.eq_chord X _ (space_of_chord c) x y
    (c.chord x y t) t ?_ ?_
  · have h := c.dist_chord_le x y x t
    rw [dist_self] at h
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h0 dist_nonneg) two_ne_zero).mp ?_
    rw [dist_comm]
    exact h.trans_eq (by ring)
  · have h := c.dist_chord_le x y y t
    rw [dist_self, dist_comm y x] at h
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h1 dist_nonneg) two_ne_zero).mp ?_
    rw [dist_comm]
    exact h.trans_eq (by ring)

abbrev sFlags (X : Type) [i : HwCoreMega.AR.Flags X] : SeedC03.HeckeWeil.AR.Flags X :=
  { toMetricSpace := (inferInstance : MetricSpace X)
    zero := (0 : X)
    comparison := space_of_chord (HwCoreMega.AR.Cat.comparison (X := X))
    complete := HwCoreMega.AR.Cat.complete
    len := HwCoreMega.AR.len
    shift := HwCoreMega.AR.shift
    rate := HwCoreMega.AR.rate X
    rate_nonneg := HwCoreMega.AR.Axis.rate_nonneg
    shift_zero := HwCoreMega.AR.Axis.shift_zero
    shift_shift := HwCoreMega.AR.Axis.shift_shift
    len_zero := HwCoreMega.AR.Axis.len_zero
    len_shift := HwCoreMega.AR.Axis.len_shift
    dist_sq_shift := HwCoreMega.AR.Axial.dist_sq_shift
    toLattice := (inferInstance : Lattice X)
    len_mono := HwCoreMega.AR.len_mono
    len_val := HwCoreMega.AR.len_val
    shift_mono := HwCoreMega.AR.ShiftLat.shift_mono
    monotone_shift := HwCoreMega.AR.ShiftLat.monotone_shift
    dist_sq_sort := HwCoreMega.AR.WBT.dist_sq_sort
    tight := HwCoreMega.AR.BT.tight
    dil := HwCoreMega.AR.dil
    dil_nonpos := HwCoreMega.AR.Cone.dil_nonpos
    dil_one := HwCoreMega.AR.Cone.dil_one
    dil_mul := HwCoreMega.AR.Cone.dil_mul
    dist_dil := HwCoreMega.AR.Cone.dist_dil
    dist_dil_self := HwCoreMega.AR.Cone.dist_dil_self
    dil_mono := HwCoreMega.AR.WBTCone.dil_mono
    Obj := HwCoreMega.AR.Flags.Obj X
    rankLat := @sRankLat _ (HwCoreMega.AR.Flags.rankLat (X := X))
    cut := HwCoreMega.AR.Flags.cut
    ind := HwCoreMega.AR.Flags.ind
    isFil_cut := fun x => @isFil_s _ (HwCoreMega.AR.Flags.rankLat (X := X)) _
      (HwCoreMega.AR.Flags.isFil_cut x)
    exists_cut := fun f hf => HwCoreMega.AR.Flags.exists_cut f
      (@isFil_h _ (HwCoreMega.AR.Flags.rankLat (X := X)) _ hf)
    le_iff_cut := HwCoreMega.AR.Flags.le_iff_cut
    len_eq_cut := HwCoreMega.AR.Flags.len_eq_cut
    cut_zero := HwCoreMega.AR.Flags.cut_zero
    cut_shift := HwCoreMega.AR.Flags.cut_shift
    cut_dil := HwCoreMega.AR.Flags.cut_dil
    cut_ind := HwCoreMega.AR.Flags.cut_ind }

lemma cadd_eq {X : Type} [i : HwCoreMega.AR.Flags X] (x y : X) :
    @SeedC03.HeckeWeil.AR.cadd X (sFlags X).toCone x y = HwCoreMega.AR.cadd x y := by
  change HwCoreMega.AR.dil 2
      (@SeedC03.Transcendence.Schanuel.CAT.chord X _
        (space_of_chord (HwCoreMega.AR.Cat.comparison (X := X))) x y _) =
    HwCoreMega.AR.dil 2 ((HwCoreMega.AR.Cat.comparison (X := X)).chord x y _)
  rw [chord_eq]

lemma patch_s {L : Type} [i : HwCoreMega.AR.RankLat L] {D : Set L}
    (h : HwCoreMega.AR.Patch D) : @SeedC03.HeckeWeil.AR.Patch L (sRankLat L) D :=
  @SeedC03.HeckeWeil.AR.Patch.mk L (sRankLat L) D h.bot_mem h.top_mem
    (fun hx hy => h.inf_mem hx hy) (fun hx hy => h.sup_mem hx hy)
    (fun hx hy hz => h.distrib hx hy hz)

lemma coneFlat_h {X : Type} [i : HwCoreMega.AR.Flags X] {S : Set X}
    (h : @HFlat X (sFlags X) S) : HwCoreMega.AR.ConeFlat S :=
  ⟨@HFlat.closed X (sFlags X) S h, @HFlat.zero_mem X (sFlags X) S h,
    @HFlat.anchor_mem X (sFlags X) S h,
    fun hx t => @HFlat.dil_mem X (sFlags X) S h _ hx t,
    fun hx t => @HFlat.shift_mem X (sFlags X) S h _ hx t,
    fun hx hy => @HFlat.inf_mem X (sFlags X) S h _ _ hx hy,
    fun hx hy => @HFlat.sup_mem X (sFlags X) S h _ _ hx hy,
    fun hx hy hz => @HFlat.distrib X (sFlags X) S h _ _ _ hx hy hz⟩

lemma coneFlat_s {X : Type} [i : HwCoreMega.AR.Flags X] {S : Set X}
    (h : HwCoreMega.AR.ConeFlat S) : @HFlat X (sFlags X) S :=
  @HFlat.mk X (sFlags X) S h.closed h.zero_mem h.anchor_mem
    (fun hx t => h.dil_mem hx t) (fun hx t => h.shift_mem hx t)
    (fun hx hy => h.inf_mem hx hy) (fun hx hy => h.sup_mem hx hy)
    (fun hx hy hz => h.distrib hx hy hz)

lemma maxFlat_s {X : Type} [i : HwCoreMega.AR.Flags X] {S : Set X}
    (h : HwCoreMega.AR.MaxFlat S) : @SeedC03.HeckeWeil.AR.MaxFlat X (sFlags X).toCone S :=
  (@max_iff X (sFlags X) S).mp
    ⟨coneFlat_s h.1, fun T hT hsub => h.2 T (coneFlat_h hT) hsub⟩

lemma maxFlat_h {X : Type} [i : HwCoreMega.AR.Flags X] {S : Set X}
    (h : @SeedC03.HeckeWeil.AR.MaxFlat X (sFlags X).toCone S) : HwCoreMega.AR.MaxFlat S :=
  have k := (@max_iff X (sFlags X) S).mpr h
  ⟨coneFlat_h k.1, fun T hT hsub => k.2 T (coneFlat_s hT) hsub⟩

lemma scoreLaw_h {X : Type} [i : HwCoreMega.AR.Flags X] {S : Set X}
    {μ : Measure (X → ℝ)} {c : ℝ}
    (h : @SeedC03.HeckeWeil.AR.ScoreLaw X (sFlags X) S μ c) : HwCoreMega.AR.ScoreLaw S μ c :=
  { finite := @SeedC03.HeckeWeil.AR.ScoreLaw.finite X (sFlags X) S μ c h
    mass := @SeedC03.HeckeWeil.AR.ScoreLaw.mass X (sFlags X) S μ c h
    lp := fun hx => @SeedC03.HeckeWeil.AR.ScoreLaw.lp X (sFlags X) S μ c h _ hx
    integral := fun hx => @SeedC03.HeckeWeil.AR.ScoreLaw.integral X (sFlags X) S μ c h _ hx
    integral_mul := fun hx hy =>
      @SeedC03.HeckeWeil.AR.ScoreLaw.integral_mul X (sFlags X) S μ c h _ _ hx hy
    ae_zero := @SeedC03.HeckeWeil.AR.ScoreLaw.ae_zero X (sFlags X) S μ c h
    ae_anchor := @SeedC03.HeckeWeil.AR.ScoreLaw.ae_anchor X (sFlags X) S μ c h
    ae_inf := fun hx hy => @SeedC03.HeckeWeil.AR.ScoreLaw.ae_inf X (sFlags X) S μ c h _ _ hx hy
    ae_sup := fun hx hy => @SeedC03.HeckeWeil.AR.ScoreLaw.ae_sup X (sFlags X) S μ c h _ _ hx hy
    ae_shift := fun hx t => @SeedC03.HeckeWeil.AR.ScoreLaw.ae_shift X (sFlags X) S μ c h _ hx t
    ae_dil := fun hx _ ht => @SeedC03.HeckeWeil.AR.ScoreLaw.ae_dil X (sFlags X) S μ c h _ hx _ ht
    ae_cadd := fun {x y} hx hy => by
      have k := @SeedC03.HeckeWeil.AR.ScoreLaw.ae_cadd X (sFlags X) S μ c h _ _ hx hy
      rw [cadd_eq] at k
      exact k
    measure_seen := fun hU =>
      @SeedC03.HeckeWeil.AR.ScoreLaw.measure_seen X (sFlags X) S μ c h _ hU }

theorem cutTheory (X : Type) [i : HwCoreMega.AR.Flags X] : HwCoreMega.AR.CutTheory X := by
  have T : @SeedC03.HeckeWeil.AR.CutTheory X (sFlags X) :=
    @SeedC03.HeckeWeil.AR.CutAPI.cuts SeedC03.HeckeWeil.AR.cutAPI X (sFlags X)
  exact
    { isFil_bounded := fun f ha hl l u h1 h2 =>
        @isFil_h _ (HwCoreMega.AR.Flags.rankLat (X := X)) _ (T.isFil_bounded f ha hl l u h1 h2)
      countable_cut := T.countable_cut
      measurable_cut := T.measurable_cut
      tendsto_cut_top := T.tendsto_cut_top
      tendsto_cut_bot := T.tendsto_cut_bot
      continuousAt_cut := fun h => T.continuousAt_cut h
      cut_inf := T.cut_inf
      cut_sup := T.cut_sup
      cut_clip := T.cut_clip
      ind_inf := T.ind_inf
      ind_sup := T.ind_sup
      len_ind := T.len_ind
      size_sq_ind := T.size_sq_ind
      pair_ind := T.pair_ind
      dist_sq_ind := T.dist_sq_ind
      gap_ind := T.gap_ind
      continuous_ind := T.continuous_ind
      isInd_ind := fun U => ⟨U, rfl⟩
      ind_cut_one := by
        rintro _ ⟨U, rfl⟩
        have h := HwCoreMega.AR.Flags.cut_ind (X := X) U 1
        exact congrArg HwCoreMega.AR.Flags.ind
          (h.trans ((ite_eq_right (by norm_num)).trans (ite_eq_left le_rfl)))
      total_obj := T.total_obj
      integrable_tail := T.integrable_tail
      integrable_gap_cut := T.integrable_gap_cut
      integral_gap_cut := T.integral_gap_cut
      integrable_dist_cut := T.integrable_dist_cut
      integral_dist_cut := T.integral_dist_cut
      tendsto_clip_cut := T.tendsto_clip_cut }

theorem scoreTheory (X : Type) [i : HwCoreMega.AR.Flags X] : HwCoreMega.AR.ScoreTheory X := by
  have T : @SeedC03.HeckeWeil.AR.ScoreTheory X (sFlags X) :=
    @SeedC03.HeckeWeil.AR.ScoreAPI.scores SeedC03.HeckeWeil.AR.scoreAPI X (sFlags X)
  exact
    { patch_flat := fun hD =>
        coneFlat_h (@hflat_supported X (sFlags X) _
          (@patch_s _ (HwCoreMega.AR.Flags.rankLat (X := X)) _ hD))
      scores_scale := fun hS _ hc => by
        obtain ⟨μ, hμ⟩ := T.scores_scale (maxFlat_s hS) hc
        exact ⟨μ, scoreLaw_h hμ⟩
      chains_flat := fun hC hD => by
        obtain ⟨S, hS, h1, h2⟩ := T.chains_flat hC hD
        exact ⟨S, maxFlat_h hS, h1, h2⟩
      integrable_layer_pair := T.integrable_layer_pair
      integral_layer_pair := T.integral_layer_pair }

end Bridge

end Conjectures.Bsd.HwArCutScoresBridge

theorem Conjectures.Bsd.ClosureHwArCutScores : (
Conjectures.Bsd.HwCoreMega.Targets.ArCutAndScoresTarget) := by
  exact ⟨⟨fun X _ => Conjectures.Bsd.HwArCutScoresBridge.cutTheory X⟩,
    ⟨fun X _ => Conjectures.Bsd.HwArCutScoresBridge.scoreTheory X⟩⟩
