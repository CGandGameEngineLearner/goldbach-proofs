import Conjectures.Bsd.ClosureC07PrslotTheory.MasksExt
import Conjectures.Bsd.ClosureC07PrslotTheory.MaxEvalExt

/-!
Kernel laws without LocalLaw (only SlotLaw/TapeLaw/RegLaw/CostLaw lemmas needed
by `PrSlotTheory`) for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/E/{Slot,Tape,Cost}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Filter Topology Set
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomProviders1

/-! ### SplitLaw (piece/inf/sup/anti from mask-splitting) -/

structure SplitLaw {G : QGroup} {C : Sheet} (X : C.Ob) (f : Set (Z G) → C.Arr)
    (k : Profile G → C.Cut) : Prop where
  masks : Masks X f
  le (P : Profile G) : k P ≤ X.full
  zero : k 0 = X.full
  map {P Q : Profile G} {E : Set (Z G)} (hE : MeasurableSet E) (h : ∀ z ∈ E, Q z ≤ P z) :
    (f E).map (k P) ≤ k Q

section SplitLemmas
variable {G : QGroup} {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr} {k : Profile G → C.Cut}

private lemma split_cut (h : SplitLaw X f k) {E : Set (Z G)} (hE : MeasurableSet E)
    {a : C.Cut} (ha : a ≤ X.full) :
    a ≤ (f E).map a ⊔ (f Eᶜ).map a := by
  apply le_trans _ (Arr.map_add_le (f E) (f Eᶜ) a)
  rw [← masks_union_disjoint h.masks hE hE.compl disjoint_compl_right,
    union_compl_self, h.masks.univ, Ob.map_id, inf_eq_left.mpr ha]

lemma split_anti (h : SplitLaw X f k) : Antitone k := by
  intro P Q hp
  have := h.map (P := Q) (Q := P) .univ (fun z _ => hp z)
  rwa [h.masks.univ, Ob.map_id, inf_eq_left.mpr (h.le _)] at this

lemma split_piece (h : SplitLaw X f k) (P : Profile G) {E : Set (Z G)} (hE : MeasurableSet E) :
    k (P.piece E) = (f E).comap (k P) := by
  apply le_antisymm
  · rw [← Arr.map_le_iff_le_comap (by rw [(h.masks.on E).src]; exact h.le _)]
    exact h.map hE fun _ hz => (profile_piece_apply_of_mem P hE hz).ge
  refine (split_cut h hE (by rw [← (h.masks.on E).src]; exact (f E).comap_le_full _)).trans (sup_le ?_ ?_)
  · rw [Arr.map_comap]
    exact inf_le_right.trans (split_anti h (profile_piece_le P))
  · refine le_trans ((f Eᶜ).map_mono (show (f E).comap (k P) ≤ k 0 by
      rw [h.zero, ← (h.masks.on E).src]; exact (f E).comap_le_full _)) ?_
    exact h.map hE.compl fun _ hz => (profile_piece_apply_of_notMem P hz).le

lemma split_inf (h : SplitLaw X f k) (P Q : Profile G) : k (P ⊓ Q) = k P ⊔ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine le_antisymm ?_ (sup_le (split_anti h inf_le_left) (split_anti h inf_le_right))
  exact (split_cut h he (h.le _)).trans (sup_le_sup
    (h.map he fun _ hz => le_min le_rfl hz)
    (h.map he.compl fun _ hz => le_min (le_of_not_ge hz) le_rfl))

lemma split_sup (h : SplitLaw X f k) (P Q : Profile G) : k (P ⊔ Q) = k P ⊓ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine (le_inf (split_anti h le_sup_left) (split_anti h le_sup_right)).antisymm ?_
  exact (split_cut h he (inf_le_left.trans (h.le _))).trans (sup_le
    (((f _).map_mono inf_le_right).trans (h.map he fun _ hz => max_le hz le_rfl))
    (((f _).map_mono inf_le_left).trans (h.map he.compl fun _ hz => max_le le_rfl (le_of_not_ge hz))))

end SplitLemmas

/-! ### Slot, Tape, Reg, Cost laws (no LocalLaw) -/

section KernelNoLocal
variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

lemma prslot_le_check (B : Box) (w : ℝ) (P : Profile G) {s : ℝ} (hs : s ∈ Icc 0 B.h) :
    F.slotKer B w P ≤ (F.check B w P s).ker :=
  ciInf_le (OrderBot.bddBelow _) (⟨s, hs⟩ : Icc 0 B.h)

lemma prslot_slotKer_le (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) :
    F.slotKer B w P ≤ (W.η.ob (F.fam.S B w)).full :=
  (prslot_le_check B w P (left_mem_Icc.mpr B.h_nonneg)).trans (by
    unfold PhaseRF.check
    have : (W.η.arr (F.fam.res B (B.box 0) w)).src = W.η.ob (F.fam.S B w) := by
      rw [W.η.src_arr, (h.rf.valid.res B (B.box 0) w).src]
    rw [← this, ← Arr.src_comp]
    exact (Arr.comp _ _).ker_le_full)

lemma prslot_test (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) {s : ℝ} (hs : s ∈ Icc 0 B.h) :
    (W.η.arr (F.fam.res B (B.box s) w)).map (F.slotKer B w P) ≤
      (F.proj (B.box s) w (B.zone P s)).ker := by
  have hm : (W.η.arr (F.fam.res B (B.box s) w)).tgt = (F.proj (B.box s) w (B.zone P s)).src := by
    rw [W.η.tgt_arr, (h.rf.valid.res B (B.box s) w).tgt, F.src_proj]
  rw [Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.res B (B.box s) w).src]; exact prslot_slotKer_le h B w P),
    ← Arr.ker_comp hm]
  exact prslot_le_check B w P hs

lemma prslot_into_slotKer (h : F.Valid) {B : Box} {w : ℝ} {P : Profile G} {X : W.G.Cut}
    (hx : X ≤ (W.η.ob (F.fam.S B w)).full)
    (hx' : ∀ {s : ℝ}, 0 < s → s ≤ B.h →
      (W.η.arr (F.fam.res B (B.box s) w)).map X ≤ (F.proj (B.box s) w (B.zone P s)).ker) :
    X ≤ F.slotKer B w P := by
  have : Nonempty (Icc 0 B.h) := ⟨0, le_rfl, B.h_nonneg⟩
  refine le_ciInf ?_
  rintro ⟨s, hs₀, hs⟩
  have hm : (W.η.arr (F.fam.res B (B.box s) w)).tgt = (F.proj (B.box s) w (B.zone P s)).src := by
    rw [W.η.tgt_arr, (h.rf.valid.res B (B.box s) w).tgt, F.src_proj]
  rw [PhaseRF.check, Arr.ker_comp hm,
    ← Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.res B (B.box s) w).src]; exact hx)]
  rcases hs₀.lt_or_eq with hs₀ | rfl
  · exact hx' hs₀ hs
  have e : (W.η.ob (F.fam.S (B.box 0) w)).full = ⊥ :=
    Ob.rk_eq_zero.mp (by
      rw [base_rk_slot h.toBase, Box.mass, Band.h_box_of_nonneg _ le_rfl, zero_mul, mul_zero])
  have hle : (W.η.arr (F.fam.res B (B.box 0) w)).map X ≤ (W.η.ob (F.fam.S (B.box 0) w)).full := by
    rw [← (h.rf.valid.res B (B.box 0) w).tgt, ← W.η.tgt_arr]; exact Arr.map_le_full _ _
  exact hle.trans (e.le.trans bot_le)

lemma prslot_slotKer_zero (h : F.Valid) (B : Box) (w : ℝ) :
    F.slotKer B w 0 = (W.η.ob (F.fam.S B w)).full := by
  refine (prslot_slotKer_le h B w 0).antisymm (prslot_into_slotKer h le_rfl ?_)
  intro s hs _
  have hz : B.zone (0 : Profile G) s = ∅ := by ext; simp [Box.zone, hs.not_ge]
  rw [hz, masks_empty (base_masks h.toBase _ _), Ob.ker_zero]
  rw [← (h.rf.valid.res B (B.box s) w).tgt, ← W.η.tgt_arr]; exact Arr.map_le_full _ _

lemma prslot_slotKer_clip (B : Box) (w : ℝ) (P : Profile G) :
    F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P := by
  unfold PhaseRF.slotKer PhaseRF.check
  refine iInf_congr fun s => ?_
  rw [box_zone_clip B P s.2.2]

lemma prslot_slotSplit (h : F.Valid) (B : Box) (w : ℝ) :
    SplitLaw (W.η.ob (F.fam.S B w)) (F.proj B w) (F.slotKer B w) where
  masks := base_masks h.toBase B w
  le := prslot_slotKer_le h B w
  zero := prslot_slotKer_zero h B w
  map {P Q E} he hp := by
    refine prslot_into_slotKer h (by rw [← F.tgt_proj B w E]; exact (F.proj B w E).map_le_full _) ?_
    intro s hs hs'
    have hmP := box_measurableSet_zone B P s
    have hmQ := box_measurableSet_zone B Q s
    rw [← Arr.map_comp, ← h.proj_res B (B.box s) w he, Arr.map_comp,
      Arr.map_le_iff_le_comap (by
        rw [F.src_proj, ← (h.rf.valid.res B (B.box s) w).tgt, ← W.η.tgt_arr]
        exact Arr.map_le_full _ _),
      ← Arr.ker_comp (by rw [F.tgt_proj, F.src_proj]), ← h.proj_inter (B.box s) w hmQ he]
    exact (prslot_test h B w P ⟨hs.le, hs'⟩).trans
      (masks_ker_anti (base_masks h.toBase _ _) (hmQ.inter he) hmP fun z hz =>
        ⟨hz.1.1, hz.1.2.trans (hp z hz.2)⟩)

private lemma band_box_le {B : Box} {x : ℝ} (hx : x ≤ B.h) : B.box x ≤ B :=
  ⟨le_rfl, (max_le hx B.h_nonneg).trans_eq' rfl⟩

private lemma box_le_box {B A : Box} {x y : ℝ} (h : A.band ≤ B.band) (hxy : x ≤ y) :
    A.box x ≤ B.box y :=
  ⟨h, max_le_max_right 0 hxy⟩

private lemma tendsto_len_of_tendsto {α : Type*} {l : Filter α} {f : α → W.G.Cut} {X : W.G.Cut}
    (ht : Tendsto f l (𝓝 X)) : Tendsto (fun a => len (f a)) l (𝓝 (len X)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => (Metric.tendsto_nhds.mp ht ε hε).mono fun a ha => ?_
  rw [Real.dist_eq, abs_lt]
  rw [Cut.dist_eq, d1_eq_sub] at ha
  have l1 := len_mono (le_sup_left : f a ≤ f a ⊔ X)
  have l2 := len_mono (le_sup_right : X ≤ f a ⊔ X)
  have i1 := len_mono (inf_le_left : f a ⊓ X ≤ f a)
  have i2 := len_mono (inf_le_right : f a ⊓ X ≤ X)
  exact ⟨by linarith, by linarith⟩

private lemma prslot_resComp (h : F.Valid) {B A D : Box} (w : ℝ) (ha : A ≤ B) (hd : D ≤ A) :
    Arr.comp (W.η.arr (F.fam.res A D w)) (W.η.arr (F.fam.res B A w)) =
      W.η.arr (F.fam.res B D w) := by
  rw [← arr_compT W.η ((h.rf.valid.res B A w).tgt.trans (h.rf.valid.res A D w).src.symm),
    h.rf.res_comp ha hd]

private lemma prslot_slotKer_band (h : F.Valid) (B : Box) (w : ℝ) {x : ℝ} (hx : x ∈ Icc 0 B.h) :
    F.slotKer B w (B.box x).profile = (W.η.arr (F.fam.res B (B.box x) w)).ker := by
  have ex : (B.box x).h = x := (Band.h_box_of_nonneg B.band hx.1)
  apply le_antisymm
  · have hz : B.zone ((B.box x).profile : Profile G) x = (B.box x).strip := by
      refine inter_eq_self_of_subset_left fun z hz => ?_
      exact ((B.box x).profile_of_mem hz |>.trans ex).ge
    have := prslot_le_check (F := F) B w (B.box x).profile hx
    rw [PhaseRF.check, hz, base_proj_strip (W := W) h.toBase,
      Arr.id_comp (by rw [W.η.tgt_arr, (h.rf.valid.res B (B.box x) w).tgt])] at this
    exact this
  · refine prslot_into_slotKer h (by rw [← (h.rf.valid.res B (B.box x) w).src, ← W.η.src_arr]; exact (W.η.arr _).ker_le_full) ?_
    intro s _ _
    rcases le_or_gt s x with hs | hs
    · rw [← prslot_resComp h w (band_box_le hx.2) (box_le_box le_rfl hs),
        Arr.map_comp, Arr.map_ker, Arr.map_bot]
      exact bot_le
    · have hz : B.zone ((B.box x).profile : Profile G) s = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz =>
          hs.not_ge (hz.2.trans (((B.box x).profile_le z).trans ex.le))
      rw [hz, masks_empty (base_masks h.toBase _ _), Ob.ker_zero,
        ← (h.rf.valid.res B (B.box s) w).tgt, ← W.η.tgt_arr]
      exact Arr.map_le_full _ _

lemma prslot_slotKer_box (h : F.Valid) (B : Box) (w : ℝ) :
    F.slotKer B w B.profile = ⊥ := by
  have := prslot_slotKer_band h B w (right_mem_Icc.mpr B.h_nonneg)
  rwa [B.box_h, h.rf.res_self, arr_idT W.η, Ob.ker_id] at this

private lemma step_eq_box_piece (B : Box) (M : Set (Z G)) (hm : MeasurableSet M)
    (hb : M ⊆ B.strip) (x : ℝ) (hx : 0 ≤ x) :
    Profile.step M x = (B.box x).profile.piece M := by
  apply Profile.ext; intro z
  by_cases hz : z ∈ M
  · rw [profile_step_apply_of_mem hm (B.isBounded_strip.subset hb) hx hz,
      profile_piece_apply_of_mem _ hm hz, (B.box x).profile_of_mem (hb hz),
      Band.h_box_of_nonneg B.band hx]
  · rw [profile_step_apply_of_notMem hz, profile_piece_apply_of_notMem _ hz]

private lemma prslot_slotKer_step (h : F.Valid) (B : Box) (w : ℝ)
    {M : Set (Z G)} (hm : MeasurableSet M) (hb : M ⊆ B.strip) {x : ℝ} (hx : x ∈ Icc 0 B.h) :
    F.slotKer B w (Profile.step M x) =
      (Arr.comp (F.proj (B.box x) w M) (W.η.arr (F.fam.res B (B.box x) w))).ker := by
  rw [step_eq_box_piece B M hm hb x hx.1, split_piece (prslot_slotSplit h B w) _ hm,
    prslot_slotKer_band h B w hx,
    ← Arr.ker_comp (by rw [F.tgt_proj, W.η.src_arr, (h.rf.valid.res B (B.box x) w).src]),
    h.proj_res B (B.box x) w hm]

lemma prslot_len_slotKer (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) :
    len (F.slotKer B w P) = F.fam.ρ * (B.mass - F.intensity.m (P ⊓ B.profile)) := by
  have ht : Tendsto (fun s => F.slotKer B w (boxStairs B (P ⊓ B.profile) s))
      atTop (𝓝 (F.slotKer B w (P ⊓ B.profile))) := by
    have : Nonempty (Icc 0 B.h) := ⟨0, le_rfl, B.h_nonneg⟩
    have anti := split_anti (prslot_slotSplit h B w)
    refine tendsto_atTop_isGLB (anti.comp_monotone (boxStairs_mono B _)) ⟨?_, ?_⟩
    · rintro _ ⟨s, rfl⟩; exact anti (boxStairs_le B _ s)
    · intro X hx
      refine le_ciInf fun x => (hx (mem_range_self {x})).trans ?_
      refine le_trans (anti (boxLayer_le_boxStairs B _ (Finset.mem_singleton_self x))) ?_
      rw [boxLayer, prslot_slotKer_step h B w (box_measurableSet_zone B _ _)
        (box_zone_subset_strip B _ _) x.2, PhaseRF.check, box_zone_clip B P x.2.2]
  have hlen (s : Finset (Icc 0 B.h)) :
      len (F.slotKer B w (boxStairs B (P ⊓ B.profile) s)) =
        F.fam.ρ * (B.mass - F.intensity.m (boxStairs B (P ⊓ B.profile) s)) := by
    refine box_induction_stairs B (P ⊓ B.profile) (C := fun Q =>
      len (F.slotKer B w Q) = F.fam.ρ * (B.mass - F.intensity.m Q)) ?_ ?_ s
    · intro x M hx hx' hm hb _
      have hepi := period_epi_eta_res h.rf.toPeriodRF (band_box_le hx') w
      rw [prslot_slotKer_step h B w hm hb ⟨hx, hx'⟩, step_eq_box_piece B M hm hb x hx, mul_sub,
        ← h.len_proj (B.box x) w hm,
        ← hepi.len_comp (by rw [W.η.tgt_arr, (h.rf.valid.res B (B.box x) w).tgt, F.src_proj]),
        eq_sub_iff_add_eq', Arr.len_add_ker, Arr.src_comp, W.η.src_arr,
        (h.rf.valid.res B (B.box x) w).src, base_rk_slot h.toBase B w]
    · intro X Y _ _ hd ix iy
      have e := ValLat.len_val (F.slotKer B w X) (F.slotKer B w Y)
      rw [← split_sup (prslot_slotSplit h B w), ← split_inf (prslot_slotSplit h B w),
        hd.eq_bot, bot_eq_zero, prslot_slotKer_zero h, Ob.len_full,
        base_rk_slot h.toBase, ix, iy] at e
      have m := F.intensity.m_sup_add_m_inf X Y
      rw [hd.eq_bot, bot_eq_zero, Intensity.m_zero, add_zero] at m
      rw [m]
      linear_combination e
  rw [← prslot_slotKer_clip]
  refine tendsto_nhds_unique (tendsto_len_of_tendsto ht) ?_
  simp only [Function.comp_def, hlen]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (intensity_tendsto_m_stairs B (P ⊓ B.profile) F.intensity inf_le_right))

lemma prslot_dist_slotKer (h : F.Valid) (B : Box) (w : ℝ) (P Q : Profile G) :
    dist (F.slotKer B w P) (F.slotKer B w Q) =
      F.fam.ρ * F.intensity.δ (P ⊓ B.profile) (Q ⊓ B.profile) := by
  have e : P ⊓ B.profile ⊓ (Q ⊓ B.profile) = P ⊓ Q ⊓ B.profile := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [Cut.dist_eq, d1_eq_sub,
    ← split_inf (prslot_slotSplit h B w),
    ← split_sup (prslot_slotSplit h B w), prslot_len_slotKer h, prslot_len_slotKer h,
    intensity_delta_eq, e, inf_sup_right, ← mul_sub, sub_sub_sub_cancel_left]

lemma prslot_slotKer_congr (h : F.Valid) (B : Box) (w : ℝ) {P Q : Profile G}
    (hδ : F.intensity.δ P Q = 0) : F.slotKer B w P = F.slotKer B w Q := by
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  rw [prslot_dist_slotKer h]
  exact mul_nonpos_of_nonneg_of_nonpos h.ρ_pos.le
    ((intensity_delta_inf_right F.intensity P Q B.profile).trans hδ.le)

private lemma prslot_map_slotKer (h : F.Valid) {B A : Box} (ha : A ≤ B) {u v : ℝ} {fv : W.C.Arr}
    (hf : Arr.On fv (F.fam.S B u) (F.fam.S A v))
    (g : ℝ → W.C.Arr)
    (hg : ∀ s, Arr.On (g s) (F.fam.S (B.box s) u) (F.fam.S (A.box s) v))
    (res : ∀ s, s ≤ A.h → Arr.comp (g s) (F.fam.res B (B.box s) u) =
      Arr.comp (F.fam.res A (A.box s) v) fv)
    (proj : ∀ s {E : Set (Z G)}, MeasurableSet E →
      Arr.comp (F.proj (A.box s) v E) (W.η.arr (g s)) =
        Arr.comp (W.η.arr (g s)) (F.proj (B.box s) u E))
    (P : Profile G) :
    (W.η.arr fv).map (F.slotKer B u P) ≤ F.slotKer A v P := by
  refine prslot_into_slotKer h (by rw [← hf.tgt, ← W.η.tgt_arr]; exact Arr.map_le_full _ _) ?_
  intro s hs hs'
  have hm := box_measurableSet_zone A P s
  rw [← Arr.map_comp, ← arr_compT W.η (hf.tgt.trans (h.rf.valid.res A (A.box s) v).src.symm),
    ← res s hs', arr_compT W.η ((h.rf.valid.res B (B.box s) u).tgt.trans (hg s).src.symm), Arr.map_comp,
    Arr.map_le_iff_le_comap (by
      rw [W.η.src_arr, (hg s).src, ← (h.rf.valid.res B (B.box s) u).tgt, ← W.η.tgt_arr]
      exact Arr.map_le_full _ _),
    ← Arr.ker_comp (by rw [W.η.tgt_arr, (hg s).tgt, F.src_proj]), proj s hm]
  exact (prslot_test h B u P ⟨hs.le, hs'.trans ha.2⟩).trans
    ((masks_ker_anti (base_masks h.toBase _ _) hm (box_measurableSet_zone B P s)
      fun _ hz => ⟨Band.strip_mono ha.1 hz.1, hz.2⟩).trans (Arr.ker_le_ker_comp ..))

lemma prslot_map_slotKer_rad (h : F.Valid) (B : Box) {q : Nat.Primes} (hq : q ∈ S)
    {u v : ℝ} (hu : u ≤ v) (P : Profile G) :
    (W.η.arr ((F.fam.slot B).rad q u v)).map (F.slotKer B u P) = F.slotKer B v P := by
  have hiso := (isogeny_rad_of_period h.rf.toPeriodRF hq B hu).generic
  apply eq_of_len_eq
  · exact prslot_map_slotKer h le_rfl ((h.rf.valid.slot B).rad q u v)
      (fun s => (F.fam.slot (B.box s)).rad q u v)
      (fun s => (h.rf.valid.slot (B.box s)).rad q u v)
      (fun _ _ => ((h.rf.res_hom B _).rad q u v).symm)
      (fun s _ hm => h.proj_rad (B.box s) q u v hm) P
  · rw [hiso.1.len_map (by rw [W.η.src_arr, ((h.rf.valid.slot B).rad q u v).src]; exact prslot_slotKer_le h B u P),
      prslot_len_slotKer h, prslot_len_slotKer h]

lemma prslot_comap_slotKer_rad (h : F.Valid) (B : Box) {q : Nat.Primes} (hq : q ∈ S)
    {u v : ℝ} (hu : u ≤ v) (P : Profile G) :
    (W.η.arr ((F.fam.slot B).rad q u v)).comap (F.slotKer B v P) = F.slotKer B u P := by
  have hiso := (isogeny_rad_of_period h.rf.toPeriodRF hq B hu).generic
  rw [← prslot_map_slotKer_rad h B hq hu P,
    hiso.1.comap_map (by rw [W.η.src_arr, ((h.rf.valid.slot B).rad q u v).src]; exact prslot_slotKer_le h B u P)]

lemma len_comap_epi {C : Sheet} [C.Length] {fv : C.Arr} {X Y : C.Ob} {U : C.Cut}
    (on : Arr.On fv X Y) (e : fv.Epi) (hu : U ≤ Y.full) :
    len (fv.comap U) = X.rk - Y.rk + len U := by
  rw [Arr.len_comap, e.im, on.tgt, inf_eq_right.mpr hu]
  rw [← on.src, ← on.tgt, ← Arr.len_add_ker, e.len_eq, add_sub_cancel_left, add_comm]

lemma prslot_slotKer_res (h : F.Valid) {B A : Box} (ha : A ≤ B) (w : ℝ) (P : Profile G) :
    (W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P) = F.slotKer B w (P ⊓ A.profile) := by
  symm
  apply eq_of_len_eq
  · rw [← Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.res B A w).src]; exact prslot_slotKer_le h B w _),
      ← prslot_slotKer_clip A w P]
    refine prslot_map_slotKer h ha (h.rf.valid.res B A w)
      (fun s => F.fam.res (B.box s) (A.box s) w)
      (fun s => h.rf.valid.res (B.box s) (A.box s) w) ?_
      (fun s _ hm => h.proj_res (B.box s) (A.box s) w hm) (P ⊓ A.profile)
    intro s hs
    rw [h.rf.res_comp ha (band_box_le hs),
      h.rf.res_comp (band_box_le (hs.trans ha.2)) (box_le_box ha.1 le_rfl)]
  · have hepi := period_epi_eta_res h.rf.toPeriodRF ha w
    rw [len_comap_epi (X := W.η.ob (F.fam.S B w))
        ⟨by rw [W.η.src_arr, (h.rf.valid.res B A w).src], by rw [W.η.tgt_arr, (h.rf.valid.res B A w).tgt]⟩
        hepi (prslot_slotKer_le h A w P),
      prslot_len_slotKer h, prslot_len_slotKer h, inf_assoc,
      inf_eq_left.mpr (Box.profile_mono ha), base_rk_slot h.toBase, base_rk_slot h.toBase]
    ring

lemma prslot_map_slotKer_res (h : F.Valid) {B A : Box} (ha : A ≤ B) (w : ℝ) (P : Profile G) :
    (W.η.arr (F.fam.res B A w)).map (F.slotKer B w P) = F.slotKer A w P := by
  have ke := prslot_slotKer_res h ha w A.profile
  rw [prslot_slotKer_box h, Arr.comap_bot, inf_idem] at ke
  symm
  have hepi := period_epi_eta_res h.rf.toPeriodRF ha w
  have hmc := hepi.map_comap (U := F.slotKer A w P)
    (by rw [W.η.tgt_arr, (h.rf.valid.res B A w).tgt]; exact prslot_slotKer_le h A w P)
  rw [← hmc, prslot_slotKer_res h ha, split_inf (prslot_slotSplit h B w), Arr.map_sup, ← ke,
    Arr.map_ker, sup_bot_eq]

private lemma prslot_comap_clip (h : F.Valid) {B A : Box} (ha : A ≤ B) (w : ℝ) (P : Profile G) :
    (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w (P ⊓ A.profile)) =
      (W.η.arr (F.fam.eval A w)).comap (F.slotKer A w P) := by
  rw [← prslot_slotKer_res h ha,
    ← Arr.comap_comp (by rw [W.η.tgt_arr, W.η.src_arr, (h.rf.valid.eval B w).tgt, (h.rf.valid.res B A w).src]),
    ← arr_compT W.η ((h.rf.valid.eval B w).tgt.trans (h.rf.valid.res B A w).src.symm),
    h.rf.res_eval ha]

lemma prslot_ker_clip (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) :
    F.ker w (P ⊓ B.profile) = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  apply le_antisymm
  · exact (ciInf_le (OrderBot.bddBelow _) B).trans_eq (by rw [prslot_slotKer_clip])
  refine le_ciInf fun A => ?_
  rw [← prslot_slotKer_clip A w, inf_assoc]
  rcases box_exists_or_disjoint_profile (G := G) B A with hd | ⟨C, hb, ha, e⟩
  · rw [hd.eq_bot, inf_bot_eq, bot_eq_zero, prslot_slotKer_zero h, Arr.comap_full,
      W.η.src_arr, (h.rf.valid.eval A w).src]
    · exact ((W.η.arr (F.fam.eval B w)).comap_le_full _).trans_eq
        (by rw [W.η.src_arr, (h.rf.valid.eval B w).src])
    · rw [W.η.tgt_arr, (h.rf.valid.eval A w).tgt]
  · rw [e, prslot_comap_clip h ha, ← prslot_comap_clip h hb]
    exact (W.η.arr (F.fam.eval B w)).comap_mono (split_anti (prslot_slotSplit h B w) inf_le_left)

lemma prslot_regular_zero (h : F.Valid) : F.Regular 0 :=
  ⟨fun B w => by rw [prslot_slotKer_zero h]; exact bundle_reg_full (h.rf.bundle_S B w)⟩

lemma prslot_regular_sup (h : F.Valid) {P Q : Profile G} (hp : F.Regular P) (hq : F.Regular Q) :
    F.Regular (P ⊔ Q) :=
  ⟨fun B w => by rw [split_sup (prslot_slotSplit h B w)]; exact reg_inf (hp.reg B w) (hq.reg B w)⟩

lemma prslot_regular_inf (h : F.Valid) {P Q : Profile G} (hp : F.Regular P) (hq : F.Regular Q) :
    F.Regular (P ⊓ Q) :=
  ⟨fun B w => by rw [split_inf (prslot_slotSplit h B w)]; exact reg_sup (hp.reg B w) (hq.reg B w)⟩

private lemma prslot_reg_slot (h : F.Valid) {B : Box} {w : ℝ} {P : Profile G}
    (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) (u : ℝ) :
    W.Reg (F.fam.S B u) (F.slotKer B u P) := by
  obtain ⟨q, hq⟩ := S.exists_mem
  rcases le_total w u with hw | hw
  · rw [← prslot_map_slotKer_rad h B hq hw]
    exact reg_map hr (h.rf.bundle_S B u) ((h.rf.valid.slot B).rad q w u)
  · rw [← prslot_comap_slotKer_rad h B hq hw]
    exact reg_comap hr (h.rf.bundle_S B u) ((h.rf.valid.slot B).rad q u w)

lemma prslot_regular_of_slot (h : F.Valid) {B : Box} {P : Profile G} (hp : P ≤ B.profile)
    {w : ℝ} (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) : F.Regular P := by
  refine ⟨fun A u => ?_⟩
  rw [← prslot_slotKer_clip]
  have e : P ⊓ A.profile = P ⊓ (B.profile ⊓ A.profile) := by rw [← inf_assoc, inf_of_le_left hp]
  rw [e]
  rcases box_exists_or_disjoint_profile (G := G) B A with hd | ⟨C, hb, ha, he⟩
  · rw [hd.eq_bot, inf_bot_eq, bot_eq_zero, prslot_slotKer_zero h]
    exact bundle_reg_full (h.rf.bundle_S A u)
  rw [he, ← prslot_slotKer_res h ha, ← prslot_map_slotKer_res h hb]
  exact reg_comap (reg_map (prslot_reg_slot h hr u) (h.rf.bundle_S C u) (h.rf.valid.res B C u))
    (h.rf.bundle_S A u) (h.rf.valid.res A C u)

lemma prslot_regular_box (h : F.Valid) (B : Box) : F.Regular B.profile :=
  prslot_regular_of_slot h le_rfl (w := 0) (by rw [prslot_slotKer_box h]; exact bundle_reg_bot (h.rf.bundle_S B 0))

private lemma prslot_of_submod (h : F.Valid) {A D : W.C.Ob} {X Y X' Y' : W.G.Cut}
    (hxy : W.Reg A X → W.Reg D Y →
      W.Reg A X' ∧ W.Reg D Y' ∧ W.deg A X + W.deg D Y ≤ W.deg A X' + W.deg D Y') :
    F.cutCost A X' + F.cutCost D Y' ≤ F.cutCost A X + F.cutCost D Y := by
  by_cases hx : F.cutCost A X = ⊤
  · rw [hx, EReal.top_add_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
  by_cases hy : F.cutCost D Y = ⊤
  · rw [hy, EReal.add_top_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
  replace hx := F.cutCost_ne_top.mp hx
  replace hy := F.cutCost_ne_top.mp hy
  obtain ⟨hx', hy', le⟩ := hxy hx hy
  rw [F.cutCost_of_reg hx, F.cutCost_of_reg hy, F.cutCost_of_reg hx', F.cutCost_of_reg hy',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, ← add_div,
    div_le_div_iff_of_pos_right h.ρ_pos]
  linarith only [le]

lemma prslot_charge_zero (h : F.Valid) (B : Box) (w : ℝ) : F.charge B w 0 = 0 := by
  rw [PhaseRF.charge, prslot_slotKer_zero h,
    F.cutCost_of_reg (bundle_reg_full (h.rf.bundle_S B w)), deg_full, sub_self, zero_div, EReal.coe_zero]

lemma prslot_charge_submod (h : F.Valid) (B : Box) (w : ℝ) (P Q : Profile G) :
    F.charge B w (P ⊔ Q) + F.charge B w (P ⊓ Q) ≤ F.charge B w P + F.charge B w Q := by
  unfold PhaseRF.charge
  rw [split_sup (prslot_slotSplit h B w), split_inf (prslot_slotSplit h B w)]
  exact prslot_of_submod h fun hx hy => ⟨reg_inf hx hy, reg_sup hx hy, supermod hx hy⟩

private lemma prslot_eval_submod (h : F.Valid) {B : Box} {Q : Profile G} (P : Profile G)
    (hq : Q ≤ B.profile) (w : ℝ) :
    F.h w (P ⊔ Q) +
      F.cutCost (F.fam.S B w)
        (F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P))
    ≤ F.h w P + F.charge B w Q := by
  unfold PhaseRF.h PhaseRF.charge
  have hsup : F.ker w (P ⊔ Q) = F.ker w P ⊓ F.ker w Q := by
    refine (le_inf (le_ciInf fun A => (ciInf_le (OrderBot.bddBelow _) A).trans
        ((W.η.arr (F.fam.eval A w)).comap_mono (split_anti (prslot_slotSplit h A w) le_sup_left)))
      (le_ciInf fun A => (ciInf_le (OrderBot.bddBelow _) A).trans
        ((W.η.arr (F.fam.eval A w)).comap_mono (split_anti (prslot_slotSplit h A w) le_sup_right)))).antisymm ?_
    refine le_ciInf fun A => ?_
    rw [split_sup (prslot_slotSplit h A w), Arr.comap_inf]
    exact inf_le_inf (ciInf_le (OrderBot.bddBelow _) A) (ciInf_le (OrderBot.bddBelow _) A)
  rw [hsup, show F.ker w Q = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w Q) by
    rw [← prslot_ker_clip h, inf_eq_left.mpr hq]]
  exact prslot_of_submod h fun hx hy =>
    ⟨reg_inf hx (reg_comap hy hx.bundle (h.rf.valid.eval B w)),
     reg_sup hy (reg_map hx hy.bundle (h.rf.valid.eval B w)),
     map_supermod (h.rf.valid.eval B w) hx hy⟩

lemma prslot_h_le_charge (h : F.Valid) {B : Box} {P : Profile G} (hp : P ≤ B.profile)
    {w : ℝ} (hw : B.mass ≤ w) : F.h w P ≤ F.charge B w P := by
  have hepi := weak_eval_epi h.rf hw
  have hker0 : F.ker w 0 = (W.η.ob (F.fam.T w)).full :=
    le_antisymm ((ciInf_le (OrderBot.bddBelow _) B).trans (by
      rw [← (h.rf.valid.eval B w).src, ← W.η.src_arr]; exact (W.η.arr _).comap_le_full _))
      (le_ciInf fun A => by
        rw [prslot_slotKer_zero h, Arr.comap_full, W.η.src_arr, (h.rf.valid.eval A w).src]
        rw [W.η.tgt_arr, (h.rf.valid.eval A w).tgt])
  have hmap : (W.η.arr (F.fam.eval B w)).map (F.ker w P) = F.slotKer B w P := by
    rw [show F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) by
      rw [← prslot_ker_clip h, inf_eq_left.mpr hp],
      (weak_eval_epi h.rf hw).map_comap (by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]; exact prslot_slotKer_le h B w P)]
  have := prslot_eval_submod h 0 hp w
  have h0 : F.h w 0 = 0 := by
    rw [PhaseRF.h, hker0, F.cutCost_of_reg (bundle_reg_full (h.rf.bundle_T w)),
      deg_full, sub_self, zero_div, EReal.coe_zero]
  have hmap0 : (W.η.arr (F.fam.eval B w)).map (F.ker w 0) = (W.η.ob (F.fam.S B w)).full := by
    rw [hker0, Arr.map_full (by rw [W.η.src_arr, (h.rf.valid.eval B w).src]),
      (weak_eval_epi h.rf hw).im, W.η.tgt_arr, (h.rf.valid.eval B w).tgt]
  rw [zero_sup, hmap0, sup_of_le_right (prslot_slotKer_le h B w P),
    F.cutCost_of_reg (bundle_reg_full (h.rf.bundle_S B w)), deg_full, sub_self, zero_div,
    EReal.coe_zero, add_zero, h0, zero_add] at this
  exact this

lemma prslot_charge_le (h : F.Valid) {B : Box} {P : Profile G} (hp : P ≤ B.profile)
    {w : ℝ} (hw : B.mass ≤ w) :
    F.charge B w P ≤ F.h w P + ↑(F.fam.defect B w / F.fam.ρ : ℝ) := by
  have hepi := weak_eval_epi h.rf hw
  have hmap : (W.η.arr (F.fam.eval B w)).map (F.ker w P) = F.slotKer B w P := by
    rw [show F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) by
      rw [← prslot_ker_clip h, inf_eq_left.mpr hp],
      hepi.map_comap (by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]; exact prslot_slotKer_le h B w P)]
  have hker_box : F.ker w B.profile = F.fam.evalKer B w := by
    rw [show F.ker w B.profile = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w B.profile) by
      rw [← prslot_ker_clip h, inf_idem], prslot_slotKer_box h]; rfl
  have hreg_ker_box : W.Reg (F.fam.T w) (F.ker w B.profile) := by
    rw [hker_box]; exact bundle_reg_ker (h.rf.bundle_T w) (h.rf.valid.eval B w).src
  have hh_box : F.h w B.profile = ↑(-W.deg (F.fam.T w) (F.ker w B.profile) / F.fam.ρ : ℝ) := by
    rw [PhaseRF.h, F.cutCost_of_reg hreg_ker_box, (h.rf.tape.neutral w).eq, zero_sub]
  have hc_box : F.charge B w B.profile = ↑(W.d (F.fam.S B w) / F.fam.ρ : ℝ) := by
    rw [PhaseRF.charge, prslot_slotKer_box h, F.cutCost_of_reg (bundle_reg_bot (h.rf.bundle_S B w)),
      bundle_deg_bot (h.rf.bundle_S B w), sub_zero]
  have := prslot_eval_submod h P (B := B) le_rfl w
  rw [sup_eq_right.mpr hp, prslot_slotKer_box h, hmap, bot_sup_eq, hc_box, hh_box, hker_box] at this
  rw [Table.defect, ← sub_neg_eq_add, sub_div, EReal.coe_sub, ← add_sub_assoc,
    EReal.le_sub_iff_add_le (by simp) (by simp), add_comm]
  exact this

lemma prslot_tendsto_h_sub (h : F.Valid) (full : F.fam.IsRF S) {B : Box} {P : Profile G}
    (hb : P ≤ B.profile) {c : EReal} {fv : ℝ → ℝ}
    (ha : ∀ w, F.charge B w P = c + ↑(fv w)) :
    Tendsto (fun w => F.h w P - ↑(fv w)) atTop (𝓝 c) := by
  let err w := F.fam.defect B w / F.fam.ρ
  have he : Tendsto (fun w => (-err w : ℝ)) atTop (𝓝 0) := by
    simpa [err] using ((full.full B).div_const F.fam.ρ).neg
  have hl : Tendsto (fun w => c - ↑(err w)) atTop (𝓝 c) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (EReal.continuousAt_add (p := (c, ↑(0 : ℝ))) (by simp) (by simp)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr he))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop B.mass] with w hw
    rw [EReal.le_sub_iff_add_le (by simp) (by simp), sub_eq_add_neg,
      show c + -(err w : EReal) + ↑(fv w) = (c + ↑(fv w)) + -(err w : EReal) by
        rw [add_assoc, add_comm (-(err w : EReal)) (↑(fv w)), ← add_assoc],
      ← ha, ← sub_eq_add_neg, EReal.sub_le_iff_le_add (by simp) (by simp)]
    exact prslot_charge_le h hb hw
  · filter_upwards [eventually_ge_atTop B.mass] with w hw
    rw [EReal.sub_le_iff_le_add (by simp) (by simp), ← ha]
    exact prslot_h_le_charge h hb hw

end KernelNoLocal

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
