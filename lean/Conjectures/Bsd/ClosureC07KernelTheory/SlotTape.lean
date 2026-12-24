import Conjectures.Bsd.ClosureC07KernelTheory.CoverRect
import Conjectures.Bsd.ClosureC07KernelTheory.SlotSharp

/-!
Slot and tape kernel calculus laws (`C07/E/Slot.lean` and `C07/E/Tape.lean`).

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07KernelAux

open Filter Topology Set
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Table
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomProviders1
open Conjectures.Bsd.RadcomProviders2.PhaseRF

section SplitLawSection
variable {G : QGroup}

/-- Kernel laws on pieces imply both lattice laws (`C07/E/Slot.lean:115`). -/
structure SplitLaw {C : Sheet} (X : C.Ob) (f : Set (Z G) → C.Arr)
    (k : Profile G → C.Cut) : Prop where
  masks : Masks X f
  le (P) : k P ≤ X.full
  zero : k 0 = X.full
  map {P Q E} (hE : MeasurableSet E) (h : ∀ z ∈ E, Q z ≤ P z) :
    (f E).map (k P) ≤ k Q

private theorem splitLaw_split {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr}
    {k : Profile G → C.Cut} (h : SplitLaw X f k) {E : Set (Z G)}
    (hE : MeasurableSet E) {a : C.Cut} (ha : a ≤ X.full) :
    a ≤ (f E).map a ⊔ (f Eᶜ).map a := by
  refine le_trans ?_ (map_add_le (f E) (f Eᶜ) a)
  have hadd : f E + f Eᶜ = X.id := by
    rw [h.masks.compl hE]
    refine Arr.ext (by rw [Arr.src_add, (h.masks.on E).src, Ob.src_id])
      (by rw [Arr.tgt_add, (h.masks.on E).tgt, Ob.tgt_id]) fun x => ?_
    rw [Arr.add_apply ⟨(h.masks.on E).src.trans (by rw [Arr.src_sub, Ob.src_id]),
        (h.masks.on E).tgt.trans (by rw [Arr.tgt_sub, Ob.tgt_id])⟩,
      Arr.sub_apply ⟨by rw [Ob.src_id, (h.masks.on E).src],
        by rw [Ob.tgt_id, (h.masks.on E).tgt]⟩, add_sub_cancel]
  rw [hadd, Ob.map_id, inf_eq_left.mpr ha]

theorem SplitLaw.anti {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr}
    {k : Profile G → C.Cut} (h : SplitLaw X f k) : Antitone k := by
  intro P Q hp
  have := h.map (P := Q) (Q := P) MeasurableSet.univ (fun z _ => hp z)
  rwa [h.masks.univ, Ob.map_id, inf_eq_left.mpr (h.le _)] at this

theorem SplitLaw.piece {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr}
    {k : Profile G → C.Cut} (h : SplitLaw X f k) (P : Profile G)
    {E : Set (Z G)} (hE : MeasurableSet E) :
    k (P.piece E) = (f E).comap (k P) := by
  refine le_antisymm ?_ ?_
  · rw [← Arr.map_le_iff_le_comap (by rw [(h.masks.on E).src]; exact h.le _)]
    exact h.map hE fun _ hz => (profile_piece_apply_of_mem P hE hz).ge
  · have hle : (f E).comap (k P) ≤ X.full :=
      ((f E).comap_le_full (k P)).trans_eq (congrArg Ob.full (h.masks.on E).src)
    refine (splitLaw_split h hE hle).trans (sup_le ?_ ?_)
    · rw [Arr.map_comap]
      exact inf_le_right.trans (h.anti (profile_piece_le P))
    · have h0 : (f E).comap (k P) ≤ k 0 := by rw [h.zero]; exact hle
      refine le_trans (Arr.map_mono _ h0) ?_
      exact h.map hE.compl fun _ hz => (profile_piece_apply_of_notMem P hz).le

theorem SplitLaw.inf {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr}
    {k : Profile G → C.Cut} (h : SplitLaw X f k) (P Q : Profile G) :
    k (P ⊓ Q) = k P ⊔ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine le_antisymm ?_ (sup_le (h.anti inf_le_left) (h.anti inf_le_right))
  exact (splitLaw_split h he (h.le _)).trans (sup_le_sup
    (h.map he fun _ hz => le_min le_rfl hz)
    (h.map he.compl fun _ hz => le_min (le_of_not_ge hz) le_rfl))

theorem SplitLaw.sup {C : Sheet} {X : C.Ob} {f : Set (Z G) → C.Arr}
    {k : Profile G → C.Cut} (h : SplitLaw X f k) (P Q : Profile G) :
    k (P ⊔ Q) = k P ⊓ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine (le_inf (h.anti le_sup_left) (h.anti le_sup_right)).antisymm ?_
  exact (splitLaw_split h he (inf_le_left.trans (h.le _))).trans (sup_le
    ((Arr.map_mono _ inf_le_right).trans (h.map he fun _ hz => max_le hz le_rfl))
    ((Arr.map_mono _ inf_le_left).trans (h.map he.compl fun _ hz => max_le le_rfl (le_of_not_ge hz))))

end SplitLawSection

section PhaseBasis

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}

structure PhaseBasis (F : SeedC07.PhaseRF W S G) : Prop extends F.Valid, MyMaxEval F.fam where
  iso_rad (B : Box) {q : Nat.Primes} (hq : q ∈ S) {u v : ℝ} (hu : u ≤ v) :
    (W.η.arr ((F.fam.slot B).rad q u v)).Iso
  epi_res {B A : Box} (h : A ≤ B) (w : ℝ) :
    (W.η.arr (F.fam.res B A w)).Epi
  local_epi_res {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
      {B A : Box} (h : A ≤ B) (w : ℝ) :
    ((W.place (some p)).redArr d (F.fam.res B A w)).Epi

variable {F : SeedC07.PhaseRF W S G}

lemma le_check (B : Box) (w : ℝ) (P : Profile G) {s : ℝ} (hs : s ∈ Icc 0 B.h) :
    F.slotKer B w P ≤ (F.check B w P s).ker :=
  ciInf_le (OrderBot.bddBelow _) (⟨s, hs⟩ : Icc 0 B.h)

lemma valid_slotKer_le (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) :
    F.slotKer B w P ≤ (W.η.ob (F.fam.S B w)).full := by
  refine (le_check B w P (left_mem_Icc.mpr B.h_nonneg)).trans ?_
  refine ((F.check B w P 0).ker_le_full).trans_eq ?_
  change (Arr.comp _ _).src.full = _
  rw [Arr.src_comp, W.η.src_arr, (h.rf.valid.res B (B.band.box 0) w).src]

lemma valid_test (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) {s : ℝ} (hs : s ∈ Icc 0 B.h) :
    (W.η.arr (F.fam.res B (B.band.box s) w)).map (F.slotKer B w P) ≤
      (F.proj (B.band.box s) w (B.zone P s)).ker := by
  have hmid : (W.η.arr (F.fam.res B (B.band.box s) w)).tgt =
      (F.proj (B.band.box s) w (B.zone P s)).src := by
    rw [W.η.tgt_arr, (h.rf.valid.res B (B.band.box s) w).tgt, F.src_proj]
  rw [Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.res B _ w).src]; exact valid_slotKer_le h B w P),
    ← Arr.ker_comp hmid]
  exact le_check B w P hs

lemma valid_into_slotKer (h : F.Valid) {B : Box} {w : ℝ} {P : Profile G} {X : W.G.Cut}
    (hx : X ≤ (W.η.ob (F.fam.S B w)).full)
    (hx' : ∀ {s : ℝ}, 0 < s → s ≤ B.h →
      (W.η.arr (F.fam.res B (B.band.box s) w)).map X ≤ (F.proj (B.band.box s) w (B.zone P s)).ker) :
    X ≤ F.slotKer B w P := by
  haveI : Nonempty (Icc (0 : ℝ) B.h) := ⟨⟨0, le_rfl, B.h_nonneg⟩⟩
  refine le_ciInf ?_
  rintro ⟨s, hs₀, hs⟩
  have hmid : (W.η.arr (F.fam.res B (B.band.box s) w)).tgt =
      (F.proj (B.band.box s) w (B.zone P s)).src := by
    rw [W.η.tgt_arr, (h.rf.valid.res B (B.band.box s) w).tgt, F.src_proj]
  rw [SeedC07.PhaseRF.check, Arr.ker_comp hmid,
    ← Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.res B _ w).src]; exact hx)]
  rcases hs₀.lt_or_eq with hs₀ | rfl
  · exact hx' hs₀ hs
  · have hrk : (W.η.ob (F.fam.S (B.band.box 0) w)).rk = 0 := by
      rw [rk_eta, h.rf.rank_S, Box.mass, Band.h_box, max_self, zero_mul, mul_zero]
    have e : (W.η.ob (F.fam.S (B.band.box 0) w)).full = ⊥ := Cut.len_eq_zero.mp hrk
    have hle : (W.η.arr (F.fam.res B (B.band.box 0) w)).map X ≤
        (W.η.ob (F.fam.S (B.band.box 0) w)).full := by
      rw [← (h.rf.valid.res B (B.band.box 0) w).tgt, ← W.η.tgt_arr]
      exact (W.η.arr _).map_le_full X
    rw [e, le_bot_iff] at hle
    rw [hle]
    exact bot_le

private theorem masks_proj {C : Sheet} {α : Type*} [MeasurableSpace α]
    {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f) {m : Set α} (hm : MeasurableSet m) :
    IsProj (f m) X :=
  ⟨h.on m, by rw [← h.inter hm hm, inter_self]⟩

private theorem masks_im_compl {C : Sheet} {α : Type*} [MeasurableSpace α]
    {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f) {m : Set α} (hm : MeasurableSet m) :
    (f mᶜ).im = (f m).ker := by
  rw [h.compl hm, show X.id - f m = rest (f m) by rw [rest, (h.on m).src],
    isProj_im_rest (masks_proj h hm)]

private lemma m_profile_eq {G : QGroup} (i : Intensity G) (B : Box) : i.m B.profile = B.mass := by
  unfold Intensity.m
  rw [Box.hypo_profile]
  calc MeasureTheory.Measure.real i.μ (B.strip ×ˢ Ico 0 B.h)
      = MeasureTheory.Measure.real (i.μ.map (fun x => (x.1.t, x.2))) (Ioo B.lo B.hi ×ˢ Ico 0 B.h) := by
        rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real,
            MeasureTheory.Measure.map_apply i.marginal_preserving.measurable (measurableSet_Ioo.prod measurableSet_Ico)]
        rfl
    _ = MeasureTheory.Measure.real ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
          (MeasureTheory.volume.restrict (Ici (0 : ℝ)))) (Ioo B.lo B.hi ×ˢ Ico 0 B.h) := by
        rw [i.marginal]
    _ = B.mass := by
        rw [MeasureTheory.Measure.real, MeasureTheory.Measure.prod_prod, ENNReal.toReal_mul,
            MeasureTheory.Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr Ico_subset_Ici_self, Real.volume_Ioo, Real.volume_Ico,
            sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr B.lo_lt_hi.le),
            ENNReal.toReal_ofReal B.h_nonneg, Box.mass, Band.ell, mul_comm]

private theorem base_masks {W : Coh} {S : GoodSet} {G : QGroup} {F : SeedC07.PhaseRF W S G}
    (hF : F.Base) (B : Box) (w : ℝ) :
    Masks (W.η.ob (F.fam.S B w)) (F.proj B w) where
  on := F.proj_on B w
  univ := hF.proj_univ B w
  compl := hF.proj_compl B w
  inter := hF.proj_inter B w

private theorem base_rk_slot {W : Coh} {S : GoodSet} {G : QGroup} {F : SeedC07.PhaseRF W S G}
    (hF : F.Base) (B : Box) (w : ℝ) :
    (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass := by
  have hp : B.profile.piece (univ : Set (Z G)) = (B.profile : Profile G) :=
    le_antisymm
      (fun z => by rw [Profile.piece_apply _ MeasurableSet.univ, indicator_of_mem (mem_univ z)])
      (fun z => by rw [Profile.piece_apply _ MeasurableSet.univ, indicator_of_mem (mem_univ z)])
  rw [← Ob.len_id, ← hF.proj_univ B w, hF.len_proj B w MeasurableSet.univ, hp, m_profile_eq]

private theorem base_proj_strip {W : Coh} {S : GoodSet} {G : QGroup} {F : SeedC07.PhaseRF W S G}
    (hF : F.Base) (B : Box) (w : ℝ) :
    F.proj B w (B.band.strip (G := G)) = (W.η.ob (F.fam.S B w)).id := by
  have hp : B.profile.piece (B.band.strip (G := G)) = (B.profile : Profile G) := by
    refine le_antisymm (fun z => ?_) (fun z => ?_)
    · rw [Profile.piece_apply _ B.band.measurableSet_strip]
      by_cases hz : z ∈ B.band.strip (G := G)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, B.profile_of_notMem hz]
    · rw [Profile.piece_apply _ B.band.measurableSet_strip]
      by_cases hz : z ∈ B.band.strip (G := G)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, B.profile_of_notMem hz]
  have hep : (F.proj B w (B.band.strip (G := G))).Epi := Arr.epi_of_le (by
    rw [F.tgt_proj, base_rk_slot hF B w, hF.len_proj B w B.band.measurableSet_strip,
        hp, m_profile_eq])
  exact (epi_cancel_iff hep (by rw [F.src_proj, F.tgt_proj]) (by rw [F.tgt_proj, Ob.src_id])).mp
    ((masks_proj (base_masks hF B w) B.band.measurableSet_strip).idem.trans
      (Arr.id_comp (F.tgt_proj B w _)).symm)

lemma masks_empty {C : Sheet} {α : Type*} [MeasurableSpace α]
    {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f) : f ∅ = X.zero X := by
  rw [← Set.compl_univ, h.compl MeasurableSet.univ, h.univ]
  exact Arr.ext (by rw [Arr.src_sub, Ob.src_id, Ob.src_zero])
    (by rw [Arr.tgt_sub, Ob.tgt_id, Ob.tgt_zero]) fun x => by
      have hid := id_on X
      have hsub := Arr.sub_apply (f := X.id) (g := X.id) ⟨rfl, rfl⟩ x
      change (X.id - X.id).run x = 0
      rw [hsub, sub_self]

lemma masks_ker_anti {C : Sheet} {α : Type*} [MeasurableSpace α]
    {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f)
    {m n : Set α} (hm : MeasurableSet m) (hn : MeasurableSet n) (hmn : m ⊆ n) :
    (f n).ker ≤ (f m).ker := by
  rw [← masks_im_compl h hm, ← masks_im_compl h hn]
  have hcm : nᶜ ⊆ mᶜ := Set.compl_subset_compl.mpr hmn
  have hcomp : f nᶜ = Arr.comp (f mᶜ) (f nᶜ) := by
    rw [← h.inter hm.compl hn.compl, Set.inter_eq_self_of_subset_right hcm]
  rw [hcomp]
  exact Arr.im_comp_le_im _ _

lemma valid_slotKer_zero (h : F.Valid) (B : Box) (w : ℝ) :
    F.slotKer B w 0 = (W.η.ob (F.fam.S B w)).full := by
  refine (valid_slotKer_le h B w 0).antisymm (valid_into_slotKer h le_rfl ?_)
  intro s hs _
  have hz : B.zone (0 : Profile G) s = ∅ := by
    ext z; simp [Box.zone, Profile.zero_apply, hs.not_ge]
  rw [hz, masks_empty (base_masks h.toBase _ _), Ob.ker_zero,
    ← (h.rf.valid.res B (B.band.box s) w).tgt, ← W.η.tgt_arr]
  exact (W.η.arr _).map_le_full _

omit [W.Here] in
lemma valid_slotKer_clip (B : Box) (w : ℝ) (P : Profile G) :
    F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P := by
  unfold SeedC07.PhaseRF.slotKer SeedC07.PhaseRF.check
  refine iInf_congr fun s => ?_
  rw [box_zone_clip B P s.2.2]

theorem valid_slotSplit (h : F.Valid) (B : Box) (w : ℝ) :
    SplitLaw (W.η.ob (F.fam.S B w)) (F.proj B w) (F.slotKer B w) where
  masks := base_masks h.toBase B w
  le := valid_slotKer_le h B w
  zero := valid_slotKer_zero h B w
  map {P Q E} he hp := by
    refine valid_into_slotKer h
      (((F.proj B w E).map_le_full _).trans_eq (congrArg Ob.full (F.tgt_proj B w E))) ?_
    intro s hs hs'
    have hcomp : Arr.comp (W.η.arr (F.fam.res B (B.band.box s) w)) (F.proj B w E) =
        Arr.comp (F.proj (B.band.box s) w E) (W.η.arr (F.fam.res B (B.band.box s) w)) :=
      (h.proj_res B (B.band.box s) w he).symm
    have hmid : (W.η.arr (F.fam.res B (B.band.box s) w)).tgt =
        (F.proj (B.band.box s) w (B.zone Q s)).src := by
      rw [W.η.tgt_arr, (h.rf.valid.res B _ w).tgt, F.src_proj]
    have hsrc : ((W.η.arr (F.fam.res B (B.band.box s) w)).map (F.slotKer B w P)) ≤
        (F.proj (B.band.box s) w E).src.full := by
      rw [F.src_proj, ← (h.rf.valid.res B _ w).tgt, ← W.η.tgt_arr]
      exact (W.η.arr _).map_le_full _
    rw [← Arr.map_comp, hcomp, Arr.map_comp, Arr.map_le_iff_le_comap hsrc,
      ← Arr.ker_comp (by rw [F.tgt_proj, F.src_proj]),
      ← h.proj_inter (B.band.box s) w (box_measurableSet_zone B Q s) he]
    refine (valid_test h B w P ⟨hs.le, hs'⟩).trans (masks_ker_anti (base_masks h.toBase _ _)
      ((box_measurableSet_zone B Q s).inter he) (box_measurableSet_zone B P s) ?_)
    exact fun z hz => ⟨hz.1.1, hz.1.2.trans (hp z hz.2)⟩

private theorem valid_resComp (h : F.Valid) (B : Box) (w : ℝ)
    {A D : Box} (ha : A ≤ B) (hd : D ≤ A) :
    Arr.comp (W.η.arr (F.fam.res A D w)) (W.η.arr (F.fam.res B A w)) =
      W.η.arr (F.fam.res B D w) := by
  rw [← arr_compT W.η ((h.rf.valid.res B A w).tgt.trans (h.rf.valid.res A D w).src.symm),
    h.rf.res_comp ha hd]

private theorem valid_slotKer_band (h : F.Valid) (B : Box) (w : ℝ) {x : ℝ} (hx : x ∈ Icc 0 B.h) :
    F.slotKer B w (B.band.box x).profile = (W.η.arr (F.fam.res B (B.band.box x) w)).ker := by
  have ex : (B.band.box x).h = x := max_eq_left hx.1
  apply le_antisymm
  · have hz : B.zone ((B.band.box x).profile (G := G)) x = (B.band.box x).band.strip (G := G) := by
      refine inter_eq_self_of_subset_left fun z hz => ?_
      change x ≤ ((B.band.box x).profile (G := G)) z
      rw [(B.band.box x).profile_of_mem hz, ex]
    have hle := le_check (F := F) B w (B.band.box x).profile hx
    rw [SeedC07.PhaseRF.check, hz, base_proj_strip h.toBase (B.band.box x) w,
      Arr.id_comp (by rw [W.η.tgt_arr, (h.rf.valid.res B _ w).tgt])] at hle
    exact hle
  · refine valid_into_slotKer h ((W.η.arr _).ker_le_full.trans_eq
      (by rw [W.η.src_arr, (h.rf.valid.res B _ w).src])) fun {s} _ _ => ?_
    rcases le_or_gt s x with hs | hs
    · rw [← valid_resComp h B w (box_band_box_le hx.2) (box_box_le_box le_rfl hs),
        Arr.map_comp, Arr.map_ker, Arr.map_bot]
      exact bot_le
    · have hz : B.zone ((B.band.box x).profile (G := G)) s = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz =>
          hs.not_ge (hz.2.trans (((B.band.box x).profile_le z).trans ex.le))
      rw [hz, masks_empty (base_masks h.toBase _ _), Ob.ker_zero,
        ← (h.rf.valid.res B _ w).tgt, ← W.η.tgt_arr]
      exact (W.η.arr _).map_le_full _

theorem valid_slotKer_box (h : F.Valid) (B : Box) (w : ℝ) :
    F.slotKer B w B.profile = ⊥ := by
  have := valid_slotKer_band h B w (right_mem_Icc.mpr B.h_nonneg)
  rwa [B.box_h, h.rf.res_self, arr_idT W.η, Ob.ker_id] at this

private theorem step_eq_piece (B : Box) (M : Set (Z G)) (hm : MeasurableSet M)
    (hb : M ⊆ B.band.strip) (x : ℝ) (hx : 0 ≤ x) :
    Profile.step M x = (B.band.box x).profile.piece M := by
  refine Profile.ext fun z => ?_
  by_cases hz : z ∈ M
  · rw [profile_step_apply_of_mem hm (B.band.isBounded_strip.subset hb) hx hz,
      profile_piece_apply_of_mem _ hm hz, (B.band.box x).profile_of_mem (hb hz),
      Band.h_box, max_eq_left hx]
  · rw [profile_step_apply_of_notMem hz, profile_piece_apply_of_notMem _ hz]

private theorem valid_slotKer_step (h : F.Valid) (B : Box) (w : ℝ)
    {M : Set (Z G)} (hm : MeasurableSet M) (hb : M ⊆ B.band.strip)
    {x : ℝ} (hx : x ∈ Icc 0 B.h) :
    F.slotKer B w (Profile.step M x) =
      (Arr.comp (F.proj (B.band.box x) w M) (W.η.arr (F.fam.res B (B.band.box x) w))).ker := by
  have hmid : (W.η.arr (F.fam.res B (B.band.box x) w)).tgt = (F.proj (B.band.box x) w M).src := by
    rw [W.η.tgt_arr, (h.rf.valid.res B _ w).tgt, F.src_proj]
  have hmid' : (F.proj B w M).tgt = (W.η.arr (F.fam.res B (B.band.box x) w)).src := by
    rw [F.tgt_proj, W.η.src_arr, (h.rf.valid.res B _ w).src]
  rw [step_eq_piece B M hm hb x hx.1, (valid_slotSplit h B w).piece _ hm,
    valid_slotKer_band h B w hx, ← Arr.ker_comp hmid', ← h.proj_res B (B.band.box x) w hm]

private theorem valid_tendsto_slotKer (h : F.Valid) (B : Box) (w : ℝ) (P : Profile G) :
    Tendsto (fun s => F.slotKer B w (boxStairs B P s)) atTop (𝓝 (F.slotKer B w P)) := by
  haveI : Nonempty (Icc (0 : ℝ) B.h) := ⟨⟨0, le_rfl, B.h_nonneg⟩⟩
  have anti := (valid_slotSplit h B w).anti
  refine tendsto_atTop_isGLB (anti.comp_monotone (boxStairs_mono B P)) ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩; exact anti (boxStairs_le B P s)
  · intro X hx
    refine le_ciInf fun x => (hx (mem_range_self {x})).trans ?_
    refine le_trans (anti (boxLayer_le_boxStairs B P (Finset.mem_singleton_self x))) ?_
    rw [boxLayer, valid_slotKer_step h B w (box_measurableSet_zone B P _)
      (box_zone_subset_strip B P _) x.2]
    rfl

/-! ### Basis slot laws -/

private theorem basis_len_stairs (h : PhaseBasis F) (B : Box) (w : ℝ) (P : Profile G) (s) :
    len (F.slotKer B w (boxStairs B P s)) =
      F.fam.ρ * (B.mass - F.intensity.m (boxStairs B P s)) := by
  refine box_induction_stairs B P (C := fun X =>
    len (F.slotKer B w X) = F.fam.ρ * (B.mass - F.intensity.m X)) ?_ ?_ s
  · intro x M hx hx' hm hb _
    have hmid : (W.η.arr (F.fam.res B (B.band.box x) w)).tgt = (F.proj (B.band.box x) w M).src := by
      rw [W.η.tgt_arr, (h.rf.valid.res B _ w).tgt, F.src_proj]
    have hepi : (W.η.arr (F.fam.res B (B.band.box x) w)).Epi :=
      h.epi_res (box_band_box_le hx') w
    rw [valid_slotKer_step h.toValid B w hm hb ⟨hx, hx'⟩, step_eq_piece B M hm hb x hx, mul_sub,
      ← h.len_proj (B.band.box x) w hm, ← epi_len_comp hepi hmid,
      eq_sub_iff_add_eq', len_add_ker, ← base_rk_slot h.toBase B w]
    congr 2
    rw [Arr.src_comp, W.η.src_arr, (h.rf.valid.res B _ w).src]
  · intro X Y _ _ hd ix iy
    have e := len_val (F.slotKer B w X) (F.slotKer B w Y)
    rw [← (valid_slotSplit h.toValid B w).sup, ← (valid_slotSplit h.toValid B w).inf, hd.eq_bot,
      show (⊥ : Profile G) = 0 from rfl, valid_slotKer_zero h.toValid, Ob.len_full, base_rk_slot h.toBase,
      ix, iy] at e
    have m := F.intensity.m_sup_add_m_inf X Y
    rw [hd.eq_bot, show (⊥ : Profile G) = 0 from rfl, Intensity.m_zero, add_zero] at m
    rw [m]
    linear_combination e

theorem basis_len_slotKer (h : PhaseBasis F) (B : Box) (w : ℝ) (P : Profile G) :
    len (F.slotKer B w P) = F.fam.ρ * (B.mass - F.intensity.m (P ⊓ B.profile)) := by
  rw [← valid_slotKer_clip B w P]
  refine tendsto_nhds_unique
    ((continuous_len.tendsto _).comp (valid_tendsto_slotKer h.toValid B w _)) ?_
  simp only [Function.comp_def, basis_len_stairs h B w]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (intensity_tendsto_m_stairs F.intensity B inf_le_right))

theorem basis_dist_slotKer (h : PhaseBasis F) (B : Box) (w : ℝ) (P Q : Profile G) :
    dist (F.slotKer B w P) (F.slotKer B w Q) =
      F.fam.ρ * F.intensity.δ (P ⊓ B.profile) (Q ⊓ B.profile) := by
  have e : P ⊓ B.profile ⊓ (Q ⊓ B.profile) = P ⊓ Q ⊓ B.profile := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [Cut.dist_eq, d1_eq_sub, ← (valid_slotSplit h.toValid B w).inf,
    ← (valid_slotSplit h.toValid B w).sup, basis_len_slotKer h, basis_len_slotKer h,
    intensity_δ_eq, e, inf_sup_right, ← mul_sub, sub_sub_sub_cancel_left]

theorem basis_slotKer_congr (h : PhaseBasis F) (B : Box) (w : ℝ) {P Q : Profile G}
    (hδ : F.intensity.δ P Q = 0) : F.slotKer B w P = F.slotKer B w Q := by
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  rw [basis_dist_slotKer h]
  exact mul_nonpos_of_nonneg_of_nonpos h.ρ_pos.le
    ((intensity_δ_inf_right F.intensity P Q B.profile).trans hδ.le)

private theorem basis_map_slotKer (h : PhaseBasis F) {F' : SeedC07.PhaseRF W S G} (h' : F'.Valid)
    {B A : Box} (ha : A ≤ B) {u v : ℝ} {f : W.C.Arr}
    (hf : Arr.On f (F.fam.S B u) (F'.fam.S A v))
    (g : ℝ → W.C.Arr)
    (hg : ∀ s, Arr.On (g s) (F.fam.S (B.band.box s) u) (F'.fam.S (A.band.box s) v))
    (res : ∀ s, s ≤ A.h → Arr.comp (g s) (F.fam.res B (B.band.box s) u) =
                           Arr.comp (F'.fam.res A (A.band.box s) v) f)
    (proj : ∀ s {E : Set (Z G)}, MeasurableSet E →
      Arr.comp (F'.proj (A.band.box s) v E) (W.η.arr (g s)) =
        Arr.comp (W.η.arr (g s)) (F.proj (B.band.box s) u E))
    (P : Profile G) :
    (W.η.arr f).map (F.slotKer B u P) ≤ F'.slotKer A v P := by
  refine valid_into_slotKer h'
    ((W.η.arr f).map_le_full _ |>.trans_eq (by rw [W.η.tgt_arr, hf.tgt])) fun {s} hs hs' => ?_
  have hm := box_measurableSet_zone A P s
  have hcomp : Arr.comp (W.η.arr (F'.fam.res A (A.band.box s) v)) (W.η.arr f) =
      Arr.comp (W.η.arr (g s)) (W.η.arr (F.fam.res B (B.band.box s) u)) := by
    rw [← arr_compT W.η (hf.tgt.trans (h'.rf.valid.res A _ v).src.symm),
      ← res s hs',
      arr_compT W.η ((h.rf.valid.res B _ u).tgt.trans (hg s).src.symm)]
  have hmid : (W.η.arr (g s)).tgt = (F'.proj (A.band.box s) v (A.zone P s)).src := by
    rw [W.η.tgt_arr, (hg s).tgt, F'.src_proj]
  rw [← Arr.map_comp, hcomp, Arr.map_comp,
    Arr.map_le_iff_le_comap (by
      rw [W.η.src_arr, (hg s).src, ← (h.rf.valid.res B _ u).tgt, ← W.η.tgt_arr]
      exact (W.η.arr _).map_le_full _),
    ← Arr.ker_comp hmid, proj s hm]
  refine (valid_test h.toValid B u P ⟨hs.le, hs'.trans ha.2⟩).trans ?_
  refine (masks_ker_anti (base_masks h.toBase _ _) hm (box_measurableSet_zone B P s)
    (fun _ hz => ⟨Band.strip_mono ha.1 hz.1, hz.2⟩)).trans
    (Arr.ker_le_ker_comp (W.η.arr (g s)) (F.proj (B.box s) u (A.zone P s)))

theorem basis_slotKer_hom (h : PhaseBasis F) {F' : SeedC07.PhaseRF W S G} (h' : F'.Valid)
    {f : SlotV → W.C.Arr} (hf : F.IsHom F' f) (B : Box) (w : ℝ) (P : Profile G) :
    (W.η.arr (f (.slot B w))).map (F.slotKer B w P) ≤ F'.slotKer B w P :=
  basis_map_slotKer h h' le_rfl (hf.fam.on _) (fun s => f (.slot (B.band.box s) w))
    (fun _ => hf.fam.on _) (fun _ _ => hf.fam.res _ _ _) (fun _ => hf.proj _ _) P

theorem basis_map_slotKer_rad (h : PhaseBasis F) (B : Box) {q : Nat.Primes} (hq : q ∈ S)
    {u v : ℝ} (hu : u ≤ v) (P : Profile G) :
    (W.η.arr ((F.fam.slot B).rad q u v)).map (F.slotKer B u P) = F.slotKer B v P := by
  refine eq_of_len_eq ?_ ?_
  · exact basis_map_slotKer h h.toValid le_rfl ((h.rf.valid.slot B).rad q u v)
      (fun s => (F.fam.slot (B.band.box s)).rad q u v)
      (fun _ => (h.rf.valid.slot _).rad q u v)
      (fun _ _ => ((h.rf.res_hom B _).rad q u v).symm)
      (fun _ => h.proj_rad _ _ _ _) P
  · rw [mono_len_map (h.iso_rad B hq hu).mono
      (by rw [W.η.src_arr, ((h.rf.valid.slot B).rad q u v).src]; exact valid_slotKer_le h.toValid B u P),
      basis_len_slotKer h, basis_len_slotKer h]

theorem basis_comap_slotKer_rad (h : PhaseBasis F) (B : Box) {q : Nat.Primes} (hq : q ∈ S)
    {u v : ℝ} (hu : u ≤ v) (P : Profile G) :
    (W.η.arr ((F.fam.slot B).rad q u v)).comap (F.slotKer B v P) = F.slotKer B u P := by
  rw [← basis_map_slotKer_rad h B hq hu P,
    (h.iso_rad B hq hu).mono.comap_map
      (by rw [W.η.src_arr, ((h.rf.valid.slot B).rad q u v).src]; exact valid_slotKer_le h.toValid B u P)]

theorem len_comap_epi {C : Sheet} [C.Length] {f : C.Arr} {X Y : C.Ob} {U : C.Cut}
    (on : Arr.On f X Y) (e : f.Epi) (h : U ≤ Y.full) :
    len (f.comap U) = X.rk - Y.rk + len U := by
  rw [len_comap_eq, e.im, on.tgt, inf_eq_right.mpr h, ← on.src, ← on.tgt,
    ← len_add_ker, epi_len_eq e, add_sub_cancel_left, add_comm]

theorem basis_slotKer_res (h : PhaseBasis F) {B A : Box} (ha : A ≤ B) (w : ℝ) (P : Profile G) :
    (W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P) = F.slotKer B w (P ⊓ A.profile) := by
  symm
  refine eq_of_len_eq ?_ ?_
  · rw [← Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.res B A w).src]; exact valid_slotKer_le h.toValid B w _),
      ← valid_slotKer_clip A w P]
    refine basis_map_slotKer h h.toValid ha (h.rf.valid.res B A w)
      (fun s => F.fam.res (B.band.box s) (A.band.box s) w)
      (fun _ => h.rf.valid.res _ _ w) ?_ (fun _ => h.proj_res _ _ _) _
    intro s hs
    rw [h.rf.res_comp ha (box_band_box_le hs),
      h.rf.res_comp (box_band_box_le (hs.trans ha.2)) (box_box_le_box ha.1 le_rfl)]
  · rw [len_comap_epi
      ⟨by rw [W.η.src_arr, (h.rf.valid.res B A w).src], by rw [W.η.tgt_arr, (h.rf.valid.res B A w).tgt]⟩
      (h.epi_res ha w) (valid_slotKer_le h.toValid A w P),
      basis_len_slotKer h, basis_len_slotKer h, inf_assoc,
      inf_eq_left.mpr (Box.profile_mono ha), base_rk_slot h.toBase, base_rk_slot h.toBase]
    ring

theorem basis_map_slotKer_res (h : PhaseBasis F) {B A : Box} (ha : A ≤ B) (w : ℝ) (P : Profile G) :
    (W.η.arr (F.fam.res B A w)).map (F.slotKer B w P) = F.slotKer A w P := by
  have ke := basis_slotKer_res h ha w A.profile
  rw [valid_slotKer_box h.toValid A w, Arr.comap_bot, inf_idem] at ke
  symm
  rw [← (h.epi_res ha w).map_comap (U := F.slotKer A w P)
    (by rw [W.η.tgt_arr, (h.rf.valid.res B A w).tgt]; exact valid_slotKer_le h.toValid A w P),
    basis_slotKer_res h ha, (valid_slotSplit h.toValid B w).inf,
    Arr.map_sup, ← ke, Arr.map_ker, sup_bot_eq]

theorem basis_slotLaw (h : PhaseBasis F) : SlotLaw F where
  host_slotKer B w P := ⟨h.rf.bundle_S B w, valid_slotKer_le h.toValid B w P⟩
  slotKer_zero := valid_slotKer_zero h.toValid
  slotKer_box := valid_slotKer_box h.toValid
  slotKer_clip := valid_slotKer_clip
  slotKer_anti B w := (valid_slotSplit h.toValid B w).anti
  slotKer_sup B w := (valid_slotSplit h.toValid B w).sup
  slotKer_inf B w := (valid_slotSplit h.toValid B w).inf
  slotKer_piece B w := (valid_slotSplit h.toValid B w).piece
  len_slotKer := basis_len_slotKer h
  dist_slotKer := basis_dist_slotKer h
  slotKer_congr := basis_slotKer_congr h
  slotKer_res := basis_slotKer_res h
  map_slotKer_res := basis_map_slotKer_res h
  map_slotKer_rad := basis_map_slotKer_rad h
  slotKer_hom := basis_slotKer_hom h

/-! ### Tape laws (`C07/E/Tape.lean`) -/

lemma into_ker {w : ℝ} {P : Profile G} {X : W.G.Cut}
    (hx : ∀ B : Box, X ≤ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)) :
    X ≤ F.ker w P :=
  le_ciInf hx

lemma ker_le_clip (w : ℝ) (P : Profile G) (B : Box) :
    F.ker w P ≤ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) :=
  ciInf_le (OrderBot.bddBelow _) B

lemma valid_ker_le (h : F.Valid) (w : ℝ) (P : Profile G) :
    F.ker w P ≤ (W.η.ob (F.fam.T w)).full :=
  (ker_le_clip w P default).trans
    ((W.η.arr _).comap_le_full _ |>.trans_eq (by rw [W.η.src_arr, (h.rf.valid.eval _ _).src]))

lemma valid_map_ker_le (h : F.Valid) (w : ℝ) (P : Profile G) (B : Box) :
    (W.η.arr (F.fam.eval B w)).map (F.ker w P) ≤ F.slotKer B w P :=
  (Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.eval B w).src]; exact valid_ker_le h w P)).mpr
    (ker_le_clip w P B)

lemma valid_ker_anti (h : F.Valid) (w : ℝ) : Antitone (F.ker w) :=
  fun _ _ hp => into_ker fun B =>
    (ker_le_clip w _ B).trans ((W.η.arr _).comap_mono ((valid_slotSplit h B w).anti hp))

lemma valid_ker_zero (h : F.Valid) (w : ℝ) :
    F.ker w 0 = (W.η.ob (F.fam.T w)).full := by
  refine (valid_ker_le h w 0).antisymm (into_ker fun B => ?_)
  rw [valid_slotKer_zero h B w, ← (h.rf.valid.eval B w).tgt, ← W.η.tgt_arr,
    Arr.comap_full rfl, W.η.src_arr, (h.rf.valid.eval B w).src]

lemma valid_ker_sup (h : F.Valid) (w : ℝ) (P Q : Profile G) :
    F.ker w (P ⊔ Q) = F.ker w P ⊓ F.ker w Q := by
  refine (le_inf (valid_ker_anti h w le_sup_left) (valid_ker_anti h w le_sup_right)).antisymm ?_
  refine into_ker fun B => ?_
  rw [(valid_slotSplit h B w).sup, Arr.comap_inf]
  exact le_inf (inf_le_left.trans (ker_le_clip w P B)) (inf_le_right.trans (ker_le_clip w Q B))

private theorem basis_comap_clip (h : PhaseBasis F) {B A : Box} (ha : A ≤ B)
    (w : ℝ) (P : Profile G) :
    (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w (P ⊓ A.profile)) =
      (W.η.arr (F.fam.eval A w)).comap (F.slotKer A w P) := by
  have hm := (h.rf.valid.eval B w).tgt.trans (h.rf.valid.res B A w).src.symm
  rw [← basis_slotKer_res h ha,
    ← Arr.comap_comp (by rw [W.η.tgt_arr, W.η.src_arr]; exact congrArg W.η.ob hm),
    ← arr_compT W.η hm, h.rf.res_eval ha]

theorem basis_ker_clip (h : PhaseBasis F) (B : Box) (w : ℝ) (P : Profile G) :
    F.ker w (P ⊓ B.profile) = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  refine le_antisymm ?_ (into_ker fun A => ?_)
  · simpa only [valid_slotKer_clip] using ker_le_clip (F := F) w (P ⊓ B.profile) B
  · rw [← valid_slotKer_clip A w, inf_assoc]
    rcases box_exists_or_disjoint_profile (G := G) B A with hd | ⟨C, hb, ha, e⟩
    · rw [hd.eq_bot, inf_bot_eq, show (⊥ : Profile G) = 0 from rfl, valid_slotKer_zero h.toValid,
        ← (h.rf.valid.eval A w).tgt, ← W.η.tgt_arr, Arr.comap_full rfl,
        W.η.src_arr, (h.rf.valid.eval A w).src,
        ← (h.rf.valid.eval B w).src, ← W.η.src_arr]
      exact (W.η.arr _).comap_le_full _
    · rw [e, basis_comap_clip h ha, ← basis_comap_clip h hb]
      exact (W.η.arr _).comap_mono ((valid_slotSplit h.toValid B w).anti inf_le_left)

theorem basis_ker_of_le (h : PhaseBasis F) {B : Box} {P : Profile G} (hb : P ≤ B.profile) (w : ℝ) :
    F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  rw [← basis_ker_clip h, inf_eq_left.mpr hb]

theorem basis_ker_box (h : PhaseBasis F) (B : Box) (w : ℝ) :
    F.ker w B.profile = F.fam.evalKer B w := by
  rw [basis_ker_of_le h le_rfl, valid_slotKer_box h.toValid]
  rfl

theorem basis_len_ker_of_le_box (h : PhaseBasis F) {B : Box} {P : Profile G}
    (hb : P ≤ B.profile) {w : ℝ} (hw : B.mass ≤ w) :
    len (F.ker w P) = F.fam.ρ * (w - F.intensity.m P) := by
  rw [basis_ker_of_le h hb,
    len_comap_epi
      ⟨by rw [W.η.src_arr, (h.rf.valid.eval B w).src], by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]⟩
      (h.eval_epi hw) (valid_slotKer_le h.toValid B w P),
    basis_len_slotKer h, inf_eq_left.mpr hb, base_rk_slot h.toBase,
    rk_eta, h.rf.rank_T, max_eq_left (B.mass_nonneg.trans hw)]
  ring

private theorem basis_ker_step (h : PhaseBasis F) (w : ℝ) (P : Profile G) {Q : Profile G}
    {B : Box} (hb : Q ≤ B.profile) :
    dist (F.ker w P) (F.ker w (P ⊔ Q)) ≤
      F.fam.ρ * (F.intensity.m (P ⊔ Q) - F.intensity.m P) := by
  calc
    dist (F.ker w P) (F.ker w (P ⊔ Q))
        = dist (F.ker w P ⊓ F.ker w (P ⊓ Q)) (F.ker w P ⊓ F.ker w Q) := by
      rw [inf_eq_left.mpr (valid_ker_anti h.toValid w inf_le_left), valid_ker_sup h.toValid]
    _ ≤ dist (F.ker w (P ⊓ Q)) (F.ker w Q) := d1_inf_left_le ..
    _ ≤ dist (F.slotKer B w (P ⊓ Q)) (F.slotKer B w Q) := by
      rw [basis_ker_of_le h hb, basis_ker_of_le h (inf_le_right.trans hb)]
      exact dist_comap_le ..
    _ = F.fam.ρ * (F.intensity.m (P ⊔ Q) - F.intensity.m P) := by
      rw [basis_dist_slotKer h, inf_eq_left.mpr hb, inf_eq_left.mpr (inf_le_right.trans hb),
        intensity_δ_of_le F.intensity inf_le_right]
      congr 1
      linear_combination -F.intensity.m_sup_add_m_inf P Q

private theorem basis_dist_ker_of_le (h : PhaseBasis F) (w : ℝ) {P Q : Profile G} (hp : P ≤ Q) :
    dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * (F.intensity.m Q - F.intensity.m P) := by
  refine profile_induction_sup_clip hp zero_lt_one
    (C := fun Q => dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * (F.intensity.m Q - F.intensity.m P))
    (by simp) ?_
  intro A _ _ ih B _
  refine (dist_triangle _ (F.ker w A) _).trans
    ((add_le_add ih (basis_ker_step h w _ inf_le_right)).trans ?_)
  rw [← mul_add, sub_add_sub_cancel']

theorem basis_dist_ker_le (h : PhaseBasis F) (w : ℝ) (P Q : Profile G) :
    dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * F.intensity.δ P Q := by
  refine (dist_triangle_right _ _ (F.ker w (P ⊔ Q))).trans ?_
  refine (add_le_add (basis_dist_ker_of_le h w le_sup_left)
    (basis_dist_ker_of_le h w le_sup_right)).trans_eq ?_
  rw [← mul_add, intensity_δ_eq]
  congr 1
  linear_combination F.intensity.m_sup_add_m_inf P Q

theorem basis_ker_congr (h : PhaseBasis F) (w : ℝ) {P Q : Profile G}
    (hδ : F.intensity.δ P Q = 0) : F.ker w P = F.ker w Q :=
  dist_eq_zero.mp (le_antisymm ((basis_dist_ker_le h w P Q).trans (by rw [hδ, mul_zero])) dist_nonneg)

theorem basis_ker_hom (h : PhaseBasis F) {F' : SeedC07.PhaseRF W S G} (h' : F'.Valid)
    {f : SlotV → W.C.Arr} (hf : F.IsHom F' f) (w : ℝ) (P : Profile G) :
    (W.η.arr (f (.tape w))).map (F.ker w P) ≤ F'.ker w P := by
  refine into_ker fun B => ?_
  have hcomp : Arr.comp (W.η.arr (F'.fam.eval B w)) (W.η.arr (f (.tape w))) =
      Arr.comp (W.η.arr (f (.slot B w))) (W.η.arr (F.fam.eval B w)) := by
    rw [← arr_compT W.η ((hf.fam.on (.tape w)).tgt.trans (h'.rf.valid.eval B w).src.symm),
      ← hf.fam.eval B w,
      arr_compT W.η ((h.rf.valid.eval B w).tgt.trans (hf.fam.on (.slot B w)).src.symm)]
  have h1 : (W.η.arr (f (.tape w))).map (F.ker w P) ≤ (W.η.arr (F'.fam.eval B w)).src.full := by
    rw [W.η.src_arr, (h'.rf.valid.eval B w).src,
      show W.η.ob (F'.fam.T w) = (W.η.arr (f (.tape w))).tgt by rw [W.η.tgt_arr, (hf.fam.on (.tape w)).tgt]]
    exact (W.η.arr _).map_le_full _
  rw [← Arr.map_le_iff_le_comap h1, ← Arr.map_comp, hcomp, Arr.map_comp]
  exact (Arr.map_mono _ (valid_map_ker_le h.toValid w P B)).trans (basis_slotKer_hom h h' hf B w P)

theorem basis_comap_ker_rad (h : PhaseBasis F) {q : Nat.Primes} (hq : q ∈ S)
    {u v : ℝ} (hu : u ≤ v) (P : Profile G) :
    (W.η.arr (F.fam.tape.rad q u v)).comap (F.ker v P) = F.ker u P := by
  have eq (B : Box) :
      (W.η.arr (F.fam.tape.rad q u v)).comap
        ((W.η.arr (F.fam.eval B v)).comap (F.slotKer B v P)) =
        (W.η.arr (F.fam.eval B u)).comap (F.slotKer B u P) := by
    have h1 := ((h.rf.valid.tape.rad q u v).tgt.trans (h.rf.valid.eval B v).src.symm)
    have h2 := ((h.rf.valid.eval B u).tgt.trans ((h.rf.valid.slot B).rad q u v).src.symm)
    rw [← Arr.comap_comp (by rw [W.η.tgt_arr, W.η.src_arr]; exact congrArg W.η.ob h1),
      ← arr_compT W.η h1, (h.rf.eval_hom B).rad q u v,
      arr_compT W.η h2,
      Arr.comap_comp (by rw [W.η.tgt_arr, W.η.src_arr]; exact congrArg W.η.ob h2),
      basis_comap_slotKer_rad h B hq hu]
  refine le_antisymm ?_ ?_
  · exact into_ker fun B => ((W.η.arr _).comap_mono (ker_le_clip v P B)).trans (eq B).le
  · rw [← Arr.map_le_iff_le_comap (by rw [W.η.src_arr, (h.rf.valid.tape.rad q u v).src]; exact valid_ker_le h.toValid u P)]
    refine into_ker fun B => ?_
    rw [Arr.map_le_iff_le_comap (by
        rw [W.η.src_arr, (h.rf.valid.tape.rad q u v).src]
        exact valid_ker_le h.toValid u P),
      eq B]
    exact ker_le_clip u P B

theorem basis_separating (h : PhaseBasis F) {ι : Type} [Fintype ι] (B : ι → Box)
    (disj : Pairwise fun j k => (B j).band.Disj (B k).band) {w : ℝ} (hw : 0 < w)
    (mass : ∑ j, (B j).mass = w)
    (X : W.G.Cut) (hx : ∀ j, X ≤ F.ker w (B j).profile) : X ≤ ⊥ := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra he
    have : IsEmpty ι := not_nonempty_iff.mp he
    rw [Fintype.sum_empty] at mass
    exact hw.ne mass
  have hm : (W.η.arr (F.fam.joint B w)).Mono := h.joint_mono disj mass.ge
  rw [← hm.ker]
  intro x hmem
  refine Arr.mem_ker.mpr ⟨by rw [W.η.src_arr, (F.fam.joint_on B w).src]; exact ((hx i).trans (valid_ker_le h.toValid w _)) hmem, ?_⟩
  rw [Table.joint, arr_lift_mapT W.η _ (fun j => h.rf.valid.eval (B j) w)]
  have hmem_zero : ∀ j : ι, W.η.arr (F.fam.eval (B j) w) x = 0 := fun j =>
    (Arr.mem_ker.mp ((basis_ker_box h (B j) w).le (hx j hmem))).2
  have hx_mem : ((stackMap W.η (F.fam.slots B w)).lift (W.η.ob (F.fam.T w))
      (fun j => W.η.arr (F.fam.eval (B j) w))) x ∈ (stackMap W.η (F.fam.slots B w)).total.full :=
    ((stackMap W.η (F.fam.slots B w)).lift _ _).apply_mem x
  exact stack_el_ext (stackMap W.η (F.fam.slots B w)) hx_mem (Cut.zero_mem _) fun j => by
    rw [map_zero, stack_pr_lift_apply (stackMap W.η (F.fam.slots B w))
      (fun k => ⟨by rw [W.η.src_arr, (h.rf.valid.eval (B k) w).src],
        by rw [W.η.tgt_arr, (h.rf.valid.eval (B k) w).tgt]; rfl⟩) j]
    exact hmem_zero j

theorem basis_tapeLaw (h : PhaseBasis F) : TapeLaw F where
  host_ker w P := ⟨h.rf.bundle_T w, valid_ker_le h.toValid w P⟩
  ker_zero := valid_ker_zero h.toValid
  ker_anti := valid_ker_anti h.toValid
  ker_sup := valid_ker_sup h.toValid
  ker_clip := basis_ker_clip h
  ker_box := basis_ker_box h
  dist_ker_le := basis_dist_ker_le h
  ker_congr := basis_ker_congr h
  comap_ker_rad := basis_comap_ker_rad h
  ker_hom := basis_ker_hom h
  len_ker_of_le_box := basis_len_ker_of_le_box h
  separating := basis_separating h

end PhaseBasis

end Conjectures.Bsd.ClosureC07KernelAux
