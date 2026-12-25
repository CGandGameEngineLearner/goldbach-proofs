import Conjectures.Bsd.ClosureStFinishService.SlotOverlap
import Conjectures.Bsd.ClosureStFinishService.KernelBase
import Conjectures.Bsd.ClosureStFinishService.Local

/-
KernelTheory provider: slot kernels, tape kernels, regularity laws, cost laws,
and local specialized kernel laws.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/E/{Slot,Tape,Cost,Kernel,KernelProof}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology Set
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.ClosureStFinishService.KernelBase

/-! ### KernelLaw interfaces (mirroring C07/E/Kernel.lean) -/

structure SlotLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  host_slotKer (B w P) : W.Host (F.fam.S B w) (F.slotKer B w P)
  slotKer_zero (B w) : F.slotKer B w 0 = (W.η.ob (F.fam.S B w)).full
  slotKer_box (B w) : F.slotKer B w B.profile = ⊥
  slotKer_clip (B w P) : F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P
  slotKer_anti (B w) : Antitone (F.slotKer B w)
  slotKer_sup (B w P Q) : F.slotKer B w (P ⊔ Q) = F.slotKer B w P ⊓ F.slotKer B w Q
  slotKer_inf (B w P Q) : F.slotKer B w (P ⊓ Q) = F.slotKer B w P ⊔ F.slotKer B w Q
  slotKer_piece (B w P) {E} (hE : MeasurableSet E) :
    F.slotKer B w (P.piece E) = (F.proj B w E).comap (F.slotKer B w P)
  len_slotKer (B w P) :
    len (F.slotKer B w P) = F.fam.ρ * (B.mass - F.intensity.m (P ⊓ B.profile))
  dist_slotKer (B w P Q) :
    dist (F.slotKer B w P) (F.slotKer B w Q) =
      F.fam.ρ * F.intensity.δ (P ⊓ B.profile) (Q ⊓ B.profile)
  slotKer_congr (B w) {P Q} (h : F.intensity.δ P Q = 0) :
    F.slotKer B w P = F.slotKer B w Q
  slotKer_res {B A : Box} (h : A ≤ B) (w P) :
    (W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P) = F.slotKer B w (P ⊓ A.profile)
  map_slotKer_res {B A : Box} (h : A ≤ B) (w P) :
    (W.η.arr (F.fam.res B A w)).map (F.slotKer B w P) = F.slotKer A w P
  map_slotKer_rad (B) {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr ((F.fam.slot B).rad q u v)).map (F.slotKer B u P) = F.slotKer B v P
  slotKer_hom {F' : PhaseRF W S G} (h' : F'.Valid) {f} (hf : F.IsHom F' f) (B w P) :
    (W.η.arr (f (.slot B w))).map (F.slotKer B w P) ≤ F'.slotKer B w P

structure TapeLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  host_ker (w P) : W.Host (F.fam.T w) (F.ker w P)
  ker_zero (w) : F.ker w 0 = (W.η.ob (F.fam.T w)).full
  ker_anti (w) : Antitone (F.ker w)
  ker_sup (w P Q) : F.ker w (P ⊔ Q) = F.ker w P ⊓ F.ker w Q
  ker_clip (B : Box) (w P) :
    F.ker w (P ⊓ B.profile) = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)
  ker_box (B : Box) (w) : F.ker w B.profile = F.fam.evalKer B w
  dist_ker_le (w P Q) : dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * F.intensity.δ P Q
  ker_congr (w) {P Q} (h : F.intensity.δ P Q = 0) : F.ker w P = F.ker w Q
  comap_ker_rad {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr (F.fam.tape.rad q u v)).comap (F.ker v P) = F.ker u P
  ker_hom {F' : PhaseRF W S G} (h' : F'.Valid) {f} (hf : F.IsHom F' f) (w P) :
    (W.η.arr (f (.tape w))).map (F.ker w P) ≤ F'.ker w P
  len_ker_of_le_box {B : Box} {P : Profile G} (hP : P ≤ B.profile) {w} (hw : B.mass ≤ w) :
    len (F.ker w P) = F.fam.ρ * (w - F.intensity.m P)
  separating {ι : Type} [Fintype ι] (B : ι → Box)
      (disj : Pairwise fun j k => (B j).Disj (B k).band) {w} (hw : 0 < w)
      (mass : ∑ j, (B j).mass = w) (x) (hx : ∀ j, x ≤ F.ker w (B j).profile) : x ≤ ⊥

def locSlotKer {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (P : Profile G) : W.C.Cut :=
  (W.place (some p)).spec d (F.fam.S B w) (F.slotKer B w P)

structure LocalLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
    (p : Nat.Primes) (d : ℝ) : Prop where
  le (B w P) : locSlotKer F p d B w P ≤ ((W.place (some p)).red d (F.fam.S B w)).full
  zero (B w) : locSlotKer F p d B w 0 = ((W.place (some p)).red d (F.fam.S B w)).full
  box (B w) : locSlotKer F p d B w B.profile = ⊥
  piece (B w P) {E} (hE : MeasurableSet E) :
    locSlotKer F p d B w (P.piece E) = (F.loc p d B w E).comap (locSlotKer F p d B w P)
  sup (B w P Q) : locSlotKer F p d B w (P ⊔ Q) = locSlotKer F p d B w P ⊓ locSlotKer F p d B w Q
  inf (B w P Q) : locSlotKer F p d B w (P ⊓ Q) = locSlotKer F p d B w P ⊔ locSlotKer F p d B w Q
  anti (B w) : Antitone (locSlotKer F p d B w)
  res {B A : Box} (h : A ≤ B) (w P) :
    ((W.place (some p)).redArr d (F.fam.res B A w)).comap (locSlotKer F p d A w P) =
      locSlotKer F p d B w (P ⊓ A.profile)
  eval (B w P) :
    ((W.place (some p)).redArr d (F.fam.eval B w)).map
      ((W.place (some p)).spec d (F.fam.T w) (F.ker w P)) ≤ locSlotKer F p d B w P

structure RegLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  regular_zero : F.Regular 0
  regular_box (B : Box) : F.Regular B.profile
  regular_sup {P Q} : F.Regular P → F.Regular Q → F.Regular (P ⊔ Q)
  regular_inf {P Q} : F.Regular P → F.Regular Q → F.Regular (P ⊓ Q)
  regular_of_slot {B : Box} {P} (hP : P ≤ B.profile) {w} (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) :
    F.Regular P
  reg_ker {P} (h : F.Regular P) (w) : W.Reg (F.fam.T w) (F.ker w P)
  regular_of_ker (hi : F.Interpolates) {P : Profile G} {w} (hw : P.mass < w)
      (hr : W.Reg (F.fam.T w) (F.ker w P)) : F.Regular P

structure CostLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  charge_zero (B w) : F.charge B w 0 = 0
  charge_box (B w) : F.charge B w B.profile = ↑(W.d (F.fam.S B w) / F.fam.ρ : ℝ)
  charge_submod (B w P Q) :
    F.charge B w (P ⊔ Q) + F.charge B w (P ⊓ Q) ≤ F.charge B w P + F.charge B w Q
  h_zero (w) : F.h w 0 = 0
  h_nonneg (w P) : 0 ≤ F.h w P
  h_eq {w P} (hr : W.Reg (F.fam.T w) (F.ker w P)) :
    F.h w P = ↑(-W.deg (F.fam.T w) (F.ker w P) / F.fam.ρ : ℝ)
  h_sup (w P Q) : F.h w (P ⊔ Q) ≤ F.h w P + F.h w Q
  h_le_charge {B : Box} {P} (hP : P ≤ B.profile) {w} (hw : B.mass ≤ w) :
    F.h w P ≤ F.charge B w P
  charge_le {B : Box} {P} (hP : P ≤ B.profile) {w} (hw : B.mass ≤ w) :
    F.charge B w P ≤ F.h w P + ↑(F.fam.defect B w / F.fam.ρ : ℝ)
  h_sup_le_charge (hi : F.Interpolates) (hh : F.Haar) {B : Box} {P Q}
      (hQ : Q ≤ B.profile) (hd : P ⊓ Q = 0) {w} (hw : P.mass + Q.mass ≤ w) :
    F.h w (P ⊔ Q) ≤ F.h w P + F.charge B w Q
  cutCost_lsc {A} (h : W.Bundle A) : LowerSemicontinuous (F.cutCost A)

structure KernelLaw {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop
    extends SlotLaw F, TapeLaw F, RegLaw F, CostLaw F where
  loc {p} (hp : p ∈ S) {d} (hd : 0 ≤ d) : LocalLaw F p d

class KernelTheory : Prop where
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} (h : F.Valid) :
    KernelLaw F

theorem KernelLaw.slotKer_proj {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : KernelLaw F) (B : Box) (w : ℝ) {E : Set (Z G)} (hE : MeasurableSet E) :
    F.slotKer B w (B.profile.piece E) = (F.proj B w E).ker := by
  rw [h.slotKer_piece B w B.profile hE, h.slotKer_box]; rfl

theorem KernelLaw.ker_of_le_box {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : KernelLaw F) {B : Box} {P : Profile G} (hb : P ≤ B.profile) (w : ℝ) :
    F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  rw [← h.ker_clip, inf_eq_left.mpr hb]

theorem KernelLaw.tendsto_h_sub {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
    (h : KernelLaw F) (full : F.fam.IsRF S) {B : Box} {P : Profile G} (hb : P ≤ B.profile)
    {c : EReal} {f : ℝ → ℝ} (ha : ∀ w, F.charge B w P = c + ↑(f w)) :
    Tendsto (fun w => F.h w P - ↑(f w)) atTop (𝓝 c) := by
  let err := fun w => F.fam.defect B w / F.fam.ρ
  have he : Tendsto (fun w => (-err w : ℝ)) atTop (𝓝 0) := by
    simpa [err] using ((full.full B).div_const F.fam.ρ).neg
  have hl : Tendsto (fun w => c - ↑(err w)) atTop (𝓝 c) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (EReal.continuousAt_add (p := (c, ↑(0 : ℝ))) (by simp) (by simp)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr he))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop B.mass] with w hw
    rw [EReal.le_sub_iff_add_le (by simp) (by simp),
        show c - ↑(err w) + ↑(f w) = c + ↑(f w) - ↑(err w) by
          cases c with
          | bot => simp
          | top => simp
          | coe r =>
            change (↑(r - err w + f w) : EReal) = ↑(r + f w - err w)
            congr 1; ring,
        ← ha, EReal.sub_le_iff_le_add (by simp) (by simp)]
    exact h.charge_le hb hw
  · filter_upwards [eventually_ge_atTop B.mass] with w hw
    rw [EReal.sub_le_iff_le_add (by simp) (by simp), ← ha]
    exact h.h_le_charge hb hw

/-! ### SplitLaw (C07/E/Slot) -/

structure SplitLaw {C : Sheet} {G : QGroup} (X : C.Ob) (f : Set (Z G) → C.Arr)
    (k : Profile G → C.Cut) : Prop where
  masks : Masks X f
  le (P) : k P ≤ X.full
  zero : k 0 = X.full
  map {P Q E} (hE : MeasurableSet E) (h : ∀ z ∈ E, Q z ≤ P z) :
    (f E).map (k P) ≤ k Q

section SplitLawAux
variable {C : Sheet} [C.Ab] {G : QGroup} {X : C.Ob} {f : Set (Z G) → C.Arr} {k : Profile G → C.Cut}

private theorem arr_sub_apply' {f g : C.Arr} (hp : f.Par g) (x : C.El) :
    (f - g) x = f x - g x := Arr.sub_apply hp x

private theorem masks_empty (m : Masks X f) : f ∅ = X.zero X := by
  have h := m.compl MeasurableSet.univ
  rw [Set.compl_univ, m.univ] at h
  rw [h]
  refine Arr.ext rfl rfl fun x => ?_
  rw [arr_sub_apply' ⟨rfl, rfl⟩, sub_self, Ob.zero_apply]

private theorem masks_union_disjoint (m : Masks X f) {E F : Set (Z G)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hd : Disjoint E F) :
    f (E ∪ F) = f E + f F := by
  have hc : (E ∪ F)ᶜ = Eᶜ ∩ Fᶜ := Set.compl_union E F
  have h1 := m.compl (hE.union hF)
  have h2 := m.inter hE.compl hF.compl
  rw [hc, h2, m.compl hE, m.compl hF] at h1
  have hi : Arr.comp (f E) (f F) = X.zero X := by
    rw [← m.inter hE hF, hd.eq_bot, show (⊥ : Set (Z G)) = ∅ from rfl, masks_empty m]
  have hpU : Arr.Par X.id (f (E ∪ F)) := ⟨(m.on _).src.symm, (m.on _).tgt.symm⟩
  have hpE : Arr.Par X.id (f E) := ⟨(m.on E).src.symm, (m.on E).tgt.symm⟩
  have hpF : Arr.Par X.id (f F) := ⟨(m.on F).src.symm, (m.on F).tgt.symm⟩
  have hpEF : Arr.Par (f E) (f F) := ⟨(m.on E).src.trans (m.on F).src.symm, (m.on E).tgt.trans (m.on F).tgt.symm⟩
  have hex : f (E ∪ F) = X.id - Arr.comp (X.id - f E) (X.id - f F) := by
    calc f (E ∪ F) = X.id - (X.id - f (E ∪ F)) :=
          Arr.ext (m.on _).src (m.on _).tgt fun x => by
            rw [Arr.sub_apply (f := X.id) (g := X.id - f (E ∪ F)) ⟨rfl, rfl⟩,
                Arr.sub_apply (f := X.id) (g := f (E ∪ F)) hpU, sub_sub_cancel]
      _ = X.id - Arr.comp (X.id - f E) (X.id - f F) := by rw [h1]
  rw [hex]
  refine Arr.ext (m.on _).src.symm (m.on _).tgt.symm fun x => ?_
  have hhi : (f E) ((f F) x) = 0 := by
    have := congrArg (fun a : C.Arr => a x) hi
    rwa [Arr.comp_apply, Ob.zero_apply] at this
  have h1id : X.id (X.id x) = X.id x := Ob.id_apply (X.id.apply_mem x)
  have h2E : (f E) (X.id x) = f E x := Arr.apply_id (m.on E).src x
  have hfxF : X.id (f F x) = f F x := Ob.id_apply ((m.on F).tgt ▸ (f F).apply_mem x)
  rw [Arr.sub_apply (f := X.id) (g := Arr.comp (X.id - f E) (X.id - f F)) ⟨rfl, rfl⟩,
      Arr.comp_apply, Arr.sub_apply (f := X.id) (g := f F) hpF, map_sub (X.id - f E).run,
      Arr.sub_apply (f := X.id) (g := f E) hpE, Arr.sub_apply (f := X.id) (g := f E) hpE,
      Arr.add_apply hpEF, h1id, h2E, hfxF, hhi, sub_zero]
  abel

private theorem masks_ker_anti (m : Masks X f) {E F : Set (Z G)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) : (f F).ker ≤ (f E).ker := by
  have he : E = E ∩ F := (inter_eq_self_of_subset_left h).symm
  rw [he, m.inter hE hF]; exact Arr.ker_le_ker_comp _ _

private theorem splitLaw_split (h : SplitLaw X f k) {E : Set (Z G)} (hE : MeasurableSet E)
    {a : C.Cut} (ha : a ≤ X.full) : a ≤ (f E).map a ⊔ (f Eᶜ).map a := by
  intro x hx
  have heq : f E x + f Eᶜ x = x := by
    have h1 := masks_union_disjoint h.masks hE hE.compl disjoint_compl_right
    rw [Set.union_compl_self, h.masks.univ] at h1
    have h2 := congrArg (fun g : C.Arr => g x) h1
    rw [Arr.add_apply ⟨(h.masks.on E).src.trans (h.masks.on Eᶜ).src.symm,
          (h.masks.on E).tgt.trans (h.masks.on Eᶜ).tgt.symm⟩, Ob.id_apply (ha hx)] at h2
    exact h2.symm
  rw [← heq]
  exact cut_add_mem_sup (Arr.mem_map_of_mem (f E) hx) (Arr.mem_map_of_mem (f Eᶜ) hx)

theorem splitLaw_anti (h : SplitLaw X f k) : Antitone k := fun P Q hp => by
  have := h.map (P := Q) (Q := P) .univ (fun z _ => hp z)
  rw [h.masks.univ] at this
  exact fun x hx => this (Arr.mem_map.mpr ⟨x, hx, Ob.id_apply (h.le Q hx)⟩)

theorem splitLaw_piece (h : SplitLaw X f k) (P : Profile G) {E : Set (Z G)} (hE : MeasurableSet E) :
    k (P.piece E) = (f E).comap (k P) := by
  refine le_antisymm ?_ ?_
  · rw [← arr_map_le_iff_le_comap (f E) ((h.masks.on E).src.symm ▸ h.le _)]
    exact h.map hE fun _ hz => (profile_piece_apply_of_mem P hE hz).ge
  · refine (splitLaw_split h hE ((h.masks.on E).src ▸ (f E).comap_le_full _)).trans (sup_le ?_ ?_)
    · exact (Arr.map_comap (f E) _).trans_le (inf_le_right.trans (splitLaw_anti h (profile_piece_le P)))
    · refine ((f Eᶜ).map_mono (show (f E).comap (k P) ≤ k 0 by rw [h.zero]; exact (h.masks.on E).src ▸ (f E).comap_le_full _)).trans ?_
      exact h.map hE.compl fun _ hz => (profile_piece_apply_of_notMem P hz).le

theorem splitLaw_inf (h : SplitLaw X f k) (P Q : Profile G) : k (P ⊓ Q) = k P ⊔ k Q := by
  have he := measurableSet_le P.measurable Q.measurable
  refine le_antisymm ?_ (sup_le (splitLaw_anti h inf_le_left) (splitLaw_anti h inf_le_right))
  exact (splitLaw_split h he (h.le _)).trans (sup_le_sup
    (h.map he fun _ hz => le_min le_rfl hz)
    (h.map he.compl fun _ hz => le_min (le_of_not_ge hz) le_rfl))

theorem splitLaw_sup (h : SplitLaw X f k) (P Q : Profile G) : k (P ⊔ Q) = k P ⊓ k Q := by
  let E : Set (Z G) := {z | P z ≤ Q z}
  have he : MeasurableSet E := measurableSet_le P.measurable Q.measurable
  refine le_antisymm (le_inf (splitLaw_anti h le_sup_left) (splitLaw_anti h le_sup_right)) ?_
  exact (splitLaw_split h he (inf_le_left.trans (h.le _))).trans (sup_le
    (((f E).map_mono inf_le_right).trans (h.map he fun _ hz => max_le hz le_rfl))
    (((f Eᶜ).map_mono inf_le_left).trans (h.map he.compl fun _ hz => max_le le_rfl (le_of_not_ge hz))))

end SplitLawAux

/-! ### KernelTheory proof (C07/E/{Slot,Tape,Cost,KernelProof}) -/

theorem kernelTheory [SlotTheory] [LocalTheory] : KernelTheory where
  law {W} _ {S G F} h := by
    have hmax := SlotTheory.maxEval h.rf
    have hρ : 0 < F.fam.ρ := h.ρ_pos
    have hmasks_of : ∀ {F' : PhaseRF W S G}, F'.Base → ∀ B w,
        Masks (W.η.ob (F'.fam.S B w)) (F'.proj B w) := fun {F'} hb B w =>
      ⟨F'.proj_on B w, hb.proj_univ B w, hb.proj_compl B w, hb.proj_inter B w⟩
    have hmasks := hmasks_of h.toBase
    have ker_zero_arr : ∀ (X Y : W.G.Ob), (X.zero Y).ker = X.full := fun X Y =>
      le_antisymm (X.zero Y).ker_le_full fun x hx => Arr.mem_ker.mpr ⟨hx, Ob.zero_apply X Y x⟩
    have hbox_h : ∀ (B : Box) {x : ℝ}, 0 ≤ x → (B.box x).h = x := fun _ _ hx => max_eq_left hx
    have hbox_band_le : ∀ {B : Box} {x : ℝ}, x ≤ B.h → B.box x ≤ B := fun {B} {x} hx =>
      ⟨le_rfl, max_le hx B.h_nonneg⟩
    have hbox_le_box : ∀ {B : Box} {x y : ℝ}, x ≤ y → B.box x ≤ B.box y := fun {_} {_} {_} hxy =>
      ⟨le_rfl, max_le_max hxy le_rfl⟩
    have hbox_self : ∀ (B : Box), B.box B.h = B := fun B =>
      Box.ext rfl (max_eq_left B.h_nonneg)
    have hproj_strip : ∀ B w, F.proj B w B.strip = (W.η.ob (F.fam.S B w)).id := fun B w => by
      have hlen0 : len (F.proj B w B.stripᶜ) = 0 := by
        rw [h.len_proj B w B.measurableSet_strip.compl]
        have hzero : B.profile.piece B.stripᶜ = (0 : Profile G) := by
          apply Profile.ext; intro z
          by_cases hz : z ∈ B.strip
          · exact profile_piece_apply_of_notMem _ (by simp [hz])
          · rw [profile_piece_apply_of_mem _ B.measurableSet_strip.compl hz,
                Box.profile, profile_step_apply_of_notMem hz]; rfl
        rw [hzero, Intensity.m_zero, mul_zero]
      have hz : F.proj B w B.stripᶜ = (W.η.ob (F.fam.S B w)).zero (W.η.ob (F.fam.S B w)) := by
        have him : (F.proj B w B.stripᶜ).im = ⊥ := Cut.len_eq_zero.mp hlen0
        exact (Arr.eq_zero_iff_im (F.proj_on B w _)).mpr him
      have hc := h.proj_compl B w B.measurableSet_strip
      rw [hz] at hc
      refine Arr.ext (F.proj_on B w _).src (F.proj_on B w _).tgt fun x => ?_
      have := congrArg (fun a : W.G.Arr => a x) hc
      rw [arr_sub_apply' ⟨(F.proj_on B w _).src.symm, (F.proj_on B w _).tgt.symm⟩, Ob.zero_apply] at this
      exact (sub_eq_zero.mp this.symm).symm
    have hiso_rad : ∀ (B : Box) {q : Nat.Primes}, q ∈ S → ∀ {u v : ℝ}, u ≤ v →
        (W.η.arr ((F.fam.slot B).rad q u v)).Iso := fun B {q} hq {u v} hu =>
      (periodRF_isogeny_rad h.rf.toPeriodRF hq B hu).generic
    have hepi_res : ∀ {B A : Box}, A ≤ B → ∀ (w : ℝ), (W.η.arr (F.fam.res B A w)).Epi :=
      fun {B A} ha w => by
        obtain ⟨_, hp⟩ := S.exists_mem
        exact localEpi_generic (periodRF_localEpi_res h.rf.toPeriodRF hp ha w)
          (h.rf.valid.res B A w).tgt (h.rf.bundle_S A w)
    have hloc_epi_res : ∀ {p : Nat.Primes}, p ∈ S → ∀ {d : ℝ}, 0 ≤ d → ∀ {B A : Box},
        A ≤ B → ∀ (w : ℝ), ((W.place (some p)).redArr d (F.fam.res B A w)).Epi :=
      fun {p} hp {d} hd {B A} ha w => periodRF_localEpi_res h.rf.toPeriodRF hp ha w d hd
    have hslot_le : ∀ B w P, F.slotKer B w P ≤ (W.η.ob (F.fam.S B w)).full := fun B w P =>
      (ciInf_le (OrderBot.bddBelow _) (⟨0, le_rfl, B.h_nonneg⟩ : Icc 0 B.h)).trans
        (by
          have hs : (F.check B w P 0).src = W.η.ob (F.fam.S B w) := by
            rw [PhaseRF.check, Arr.src_comp, W.η.src_arr, (h.rf.valid.res B (B.box 0) w).src]
          exact hs ▸ (F.check B w P 0).ker_le_full)
    have hinto_slot : ∀ {B w P X}, X ≤ (W.η.ob (F.fam.S B w)).full →
        (∀ {s : ℝ}, 0 < s → s ≤ B.h →
          (W.η.arr (F.fam.res B (B.box s) w)).map X ≤ (F.proj (B.box s) w (B.zone P s)).ker) →
        X ≤ F.slotKer B w P := fun {B w P X} hx hx' => by
      have : Nonempty (Icc 0 B.h) := ⟨0, le_rfl, B.h_nonneg⟩
      refine le_ciInf fun ⟨s, hs0, hs⟩ => ?_
      have hmid : (W.η.arr (F.fam.res B (B.box s) w)).tgt = (F.proj (B.box s) w (B.zone P s)).src := by
        rw [W.η.tgt_arr, (h.rf.valid.res B (B.box s) w).tgt, (F.proj_on ..).src]
      rw [PhaseRF.check, Arr.ker_comp hmid,
          ← arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.res B (B.box s) w).src]; exact hx)]
      rcases hs0.lt_or_eq with hs0 | rfl
      · exact hx' hs0 hs
      · have he : (W.η.ob (F.fam.S (B.box 0) w)).full = ⊥ := by
          have hr : (W.η.ob (F.fam.S (B.box 0) w)).rk = 0 := by
            change W.r (F.fam.S (B.box 0) w) = 0; simp [h.rf.rank_S, Box.mass]
          exact Ob.rk_eq_zero.mp hr
        have hm := (W.η.arr (F.fam.res B (B.box 0) w)).map_le_full X
        rw [W.η.tgt_arr, (h.rf.valid.res B (B.box 0) w).tgt, he] at hm
        exact hm.trans bot_le
    have hslot_zero : ∀ B w, F.slotKer B w 0 = (W.η.ob (F.fam.S B w)).full := fun B w =>
      le_antisymm (hslot_le B w 0) (hinto_slot le_rfl fun {s} hs _ => by
        have hz : B.zone (0 : Profile G) s = ∅ := by ext; simp [Box.zone, hs.not_ge]
        rw [hz, masks_empty (hmasks _ _), ker_zero_arr]
        have hm := (W.η.arr (F.fam.res B (B.box s) w)).map_le_full (W.η.ob (F.fam.S B w)).full
        rwa [W.η.tgt_arr, (h.rf.valid.res B (B.box s) w).tgt] at hm)
    have hslot_clip : ∀ B w P, F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P := fun B w P => by
      unfold PhaseRF.slotKer PhaseRF.check
      exact iInf_congr fun s => by rw [box_zone_clip B P s.2.2]
    have hslot_split : ∀ B w, SplitLaw (W.η.ob (F.fam.S B w)) (F.proj B w) (F.slotKer B w) :=
      fun B w => {
        masks := hmasks B w
        le := hslot_le B w
        zero := hslot_zero B w
        map := fun {P Q E} he hp => hinto_slot
          (by rw [← (F.proj_on B w E).tgt]; exact (F.proj B w E).map_le_full _)
          fun {s} hs hs' => by
            have hmid_p2 : (F.proj (B.box s) w E).tgt = (F.proj (B.box s) w (B.zone Q s)).src := by
              rw [(F.proj_on ..).tgt, (F.proj_on ..).src]
            have ht : (W.η.arr (F.fam.res B (B.box s) w)).map ((F.proj B w E).map (F.slotKer B w P)) ≤
                (F.proj (B.box s) w (B.zone Q s)).ker := by
              rw [← Arr.map_comp, ← h.proj_res B (B.box s) w he, Arr.map_comp,
                  arr_map_le_iff_le_comap _ (by rw [(F.proj_on ..).src, ← (h.rf.valid.res B (B.box s) w).tgt, ← W.η.tgt_arr]; exact (W.η.arr _).map_le_full _),
                  ← Arr.ker_comp hmid_p2, ← h.proj_inter (B.box s) w (box_measurableSet_zone B Q s) he]
              have htest : (W.η.arr (F.fam.res B (B.box s) w)).map (F.slotKer B w P) ≤
                  (F.proj (B.box s) w (B.zone P s)).ker := by
                rw [arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.res B (B.box s) w).src]; exact hslot_le B w P),
                    ← Arr.ker_comp (by rw [W.η.tgt_arr, (h.rf.valid.res B (B.box s) w).tgt, (F.proj_on ..).src])]
                exact ciInf_le (OrderBot.bddBelow _) (⟨s, hs.le, hs'⟩ : Icc 0 B.h)
              exact htest.trans (masks_ker_anti (hmasks (B.box s) w)
                ((box_measurableSet_zone B Q s).inter he) (box_measurableSet_zone B P s)
                fun z hz => ⟨hz.1.1, hz.1.2.trans (hp z hz.2)⟩)
            exact ht
      }
    have hslot_band : ∀ B w {x : ℝ}, x ∈ Icc 0 B.h →
        F.slotKer B w (B.box x).profile = (W.η.arr (F.fam.res B (B.box x) w)).ker := fun B w {x} hx => by
      have ex : (B.box x).h = x := hbox_h B hx.1
      refine le_antisymm ?_ (hinto_slot
        (by rw [← (h.rf.valid.res B (B.box x) w).src, ← W.η.src_arr]; exact (W.η.arr _).ker_le_full)
        fun {s} _ _ => ?_)
      · have hz : B.zone ((B.box x).profile : Profile G) x = (B.box x).strip :=
          inter_eq_self_of_subset_left fun z hz => ((B.box x).profile_of_mem hz |>.trans ex).ge
        have hc : F.slotKer B w (B.box x).profile ≤ (F.check B w (B.box x).profile x).ker :=
          ciInf_le (OrderBot.bddBelow _) (⟨x, hx⟩ : Icc 0 B.h)
        rwa [PhaseRF.check, hz, hproj_strip, Arr.id_comp (by rw [W.η.tgt_arr, (h.rf.valid.res B (B.box x) w).tgt])] at hc
      · rcases le_or_gt s x with hs | hs
        · have hrc : Arr.comp (W.η.arr (F.fam.res (B.box x) (B.box s) w)) (W.η.arr (F.fam.res B (B.box x) w)) =
              W.η.arr (F.fam.res B (B.box s) w) := by
            rw [← arr_compT W.η ((h.rf.valid.res B (B.box x) w).tgt.trans (h.rf.valid.res (B.box x) (B.box s) w).src.symm),
                h.rf.res_comp (hbox_band_le hx.2) (hbox_le_box hs)]
          have hmid_x : (W.η.arr (F.fam.res B (B.box x) w)).tgt = (W.η.arr (F.fam.res (B.box x) (B.box s) w)).src := by
            rw [W.η.tgt_arr, W.η.src_arr, (h.rf.valid.res B (B.box x) w).tgt, (h.rf.valid.res (B.box x) (B.box s) w).src]
          rw [← hrc, Arr.map_comp, Arr.map_ker, Arr.map_bot]; exact bot_le
        · have hz : B.zone ((B.box x).profile : Profile G) s = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun z hz =>
              hs.not_ge (hz.2.trans (((B.box x).profile_le z).trans ex.le))
          rw [hz, masks_empty (hmasks _ _), ker_zero_arr]
          have hm := (W.η.arr (F.fam.res B (B.box s) w)).map_le_full (W.η.arr (F.fam.res B (B.box x) w)).ker
          rwa [W.η.tgt_arr, (h.rf.valid.res B (B.box s) w).tgt] at hm
    have hslot_box : ∀ B w, F.slotKer B w B.profile = ⊥ := fun B w => by
      have := hslot_band B w (right_mem_Icc.mpr B.h_nonneg)
      rwa [hbox_self, h.rf.res_self, arr_idT W.η, Ob.ker_id] at this
    have hstep_eq : ∀ (B : Box) (M : Set (Z G)), MeasurableSet M → M ⊆ B.strip → ∀ x, 0 ≤ x →
        Profile.step M x = (B.box x).profile.piece M := fun B M hm hb x hx => by
      apply Profile.ext; intro z; by_cases hz : z ∈ M
      · rw [profile_step_apply_of_mem hm (B.isBounded_strip.subset hb) hx hz,
            profile_piece_apply_of_mem _ hm hz, (B.box x).profile_of_mem (hb hz), hbox_h B hx]
      · rw [profile_step_apply_of_notMem hz, profile_piece_apply_of_notMem _ hz]
    have hslot_step : ∀ B w {M : Set (Z G)}, MeasurableSet M → M ⊆ B.strip → ∀ {x}, x ∈ Icc 0 B.h →
        F.slotKer B w (Profile.step M x) =
          (Arr.comp (F.proj (B.box x) w M) (W.η.arr (F.fam.res B (B.box x) w))).ker :=
      fun B w {M} hm hb {x} hx => by
        have hmid_x : (W.η.arr (F.fam.res B (B.box x) w)).tgt = (F.proj (B.box x) w M).src := by
          rw [W.η.tgt_arr, (h.rf.valid.res B (B.box x) w).tgt, (F.proj_on ..).src]
        have hmid_y : (F.proj B w M).tgt = (W.η.arr (F.fam.res B (B.box x) w)).src := by
          rw [(F.proj_on ..).tgt, W.η.src_arr, (h.rf.valid.res B (B.box x) w).src]
        rw [hstep_eq B M hm hb x hx.1, splitLaw_piece (hslot_split B w) _ hm,
            hslot_band B w hx, ← Arr.ker_comp hmid_y, ← h.proj_res B (B.box x) w hm]
    have hlen_slotKer : ∀ B w P, len (F.slotKer B w P) = F.fam.ρ * (B.mass - F.intensity.m (P ⊓ B.profile)) := by
      intro B w P
      rw [← hslot_clip B w P]
      have htend : Tendsto (fun s => F.slotKer B w (boxStairs B (P ⊓ B.profile) s)) atTop
          (𝓝 (F.slotKer B w (P ⊓ B.profile))) := by
        have : Nonempty (Icc 0 B.h) := ⟨0, le_rfl, B.h_nonneg⟩
        have anti := splitLaw_anti (hslot_split B w)
        refine tendsto_atTop_isGLB (anti.comp_monotone (boxStairs_mono B _)) ⟨?_, ?_⟩
        · rintro _ ⟨s, rfl⟩; exact anti (boxStairs_le B _ s)
        · intro X hx
          refine le_ciInf fun x => (hx (mem_range_self {x})).trans ?_
          have hle_s : boxLayer B (P ⊓ B.profile) x ≤ boxStairs B (P ⊓ B.profile) {x} :=
            Finset.le_sup (f := fun y : Icc 0 B.h => boxLayer B (P ⊓ B.profile) y)
              (Finset.mem_singleton_self x)
          refine (anti hle_s).trans ?_
          rw [boxLayer, hslot_step B w (box_measurableSet_zone B _ x.1) (box_zone_subset_strip B _ x.1) x.2,
              PhaseRF.check]
      have hstairs : ∀ s, len (F.slotKer B w (boxStairs B (P ⊓ B.profile) s)) =
          F.fam.ρ * (B.mass - F.intensity.m (boxStairs B (P ⊓ B.profile) s)) := fun s =>
        box_induction_stairs B (P ⊓ B.profile)
          (C := fun X => len (F.slotKer B w X) = F.fam.ρ * (B.mass - F.intensity.m X))
          (fun {x M} hx hx' hm hb _ => by
            rw [hslot_step B w hm hb ⟨hx, hx'⟩, hstep_eq B M hm hb x hx, mul_sub,
                ← h.len_proj (B.box x) w hm,
                ← Arr.Epi.len_comp (hepi_res (hbox_band_le hx') w)
                  (by rw [W.η.tgt_arr, (h.rf.valid.res B (B.box x) w).tgt, (F.proj_on ..).src]),
                eq_sub_iff_add_eq', Arr.len_add_ker,
                show (Arr.comp (F.proj (B.box x) w M) (W.η.arr (F.fam.res B (B.box x) w))).src.rk = F.fam.ρ * B.mass by
                  rw [Arr.src_comp, W.η.src_arr, (h.rf.valid.res B (B.box x) w).src]; exact h.rf.rank_S B w])
          (fun {X Y} _ _ hd ix iy => by
            have e := len_val (F.slotKer B w X) (F.slotKer B w Y)
            rw [← splitLaw_sup (hslot_split B w), ← splitLaw_inf (hslot_split B w),
                hd.eq_bot, bot_eq_zero, hslot_zero,
                show len (W.η.ob (F.fam.S B w)).full = (W.η.ob (F.fam.S B w)).rk from rfl,
                show (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass from h.rf.rank_S B w, ix, iy] at e
            have m := F.intensity.m_sup_add_m_inf X Y
            rw [hd.eq_bot, bot_eq_zero, Intensity.m_zero, add_zero] at m
            rw [m]; linarith) s
      refine tendsto_nhds_unique ((continuous_len.tendsto _).comp htend) ?_
      simp only [Function.comp_def, hstairs]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (intensity_tendsto_m_stairs F.intensity B inf_le_right))
    have hdist_slotKer : ∀ B w P Q, dist (F.slotKer B w P) (F.slotKer B w Q) =
        F.fam.ρ * F.intensity.δ (P ⊓ B.profile) (Q ⊓ B.profile) := fun B w P Q => by
      have e : P ⊓ B.profile ⊓ (Q ⊓ B.profile) = P ⊓ Q ⊓ B.profile := by rw [inf_inf_inf_comm, inf_idem]
      rw [Cut.dist_eq, d1_eq_sub, ← splitLaw_inf (hslot_split B w), ← splitLaw_sup (hslot_split B w),
          hlen_slotKer, hlen_slotKer, intensity_δ_eq, e, inf_sup_right, ← mul_sub, sub_sub_sub_cancel_left]
    have hslot_congr : ∀ B w {P Q}, F.intensity.δ P Q = 0 → F.slotKer B w P = F.slotKer B w Q :=
      fun B w {P Q} hδ => dist_eq_zero.mp (le_antisymm
        (by rw [hdist_slotKer]; exact mul_nonpos_of_nonneg_of_nonpos hρ.le ((intensity_δ_inf_right ..).trans hδ.le))
        dist_nonneg)
    have hmap_slotKer : ∀ {B A : Box}, A ≤ B → ∀ {u v f} (g : ℝ → W.C.Arr) {F' : PhaseRF W S G},
        F'.Valid → Arr.On f (F.fam.S B u) (F'.fam.S A v) →
        (∀ s, Arr.On (g s) (F.fam.S (B.box s) u) (F'.fam.S (A.box s) v)) →
        (∀ s, s ≤ A.h → Arr.comp (g s) (F.fam.res B (B.box s) u) = Arr.comp (F'.fam.res A (A.box s) v) f) →
        (∀ s {E}, MeasurableSet E →
          Arr.comp (F'.proj (A.box s) v E) (W.η.arr (g s)) = Arr.comp (W.η.arr (g s)) (F.proj (B.box s) u E)) →
        ∀ P, (W.η.arr f).map (F.slotKer B u P) ≤ F'.slotKer A v P := by
      intro B A ha u v f g F' h' hf hg res proj P
      have : Nonempty (Icc 0 A.h) := ⟨0, le_rfl, A.h_nonneg⟩
      refine le_ciInf fun ⟨s, hs0, hs⟩ => ?_
      have hmid_f : (W.η.arr (F'.fam.res A (A.box s) v)).tgt = (F'.proj (A.box s) v (A.zone P s)).src := by
        rw [W.η.tgt_arr, (h'.rf.valid.res A (A.box s) v).tgt, (F'.proj_on ..).src]
      rw [PhaseRF.check, Arr.ker_comp hmid_f,
          ← arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h'.rf.valid.res A (A.box s) v).src, ← hf.tgt, ← W.η.tgt_arr]; exact (W.η.arr f).map_le_full _)]
      rcases hs0.lt_or_eq with hs0 | rfl
      · have hm := box_measurableSet_zone A P s
        have hmid_3 : (W.η.arr (g s)).tgt = (F'.proj (A.box s) v (A.zone P s)).src := by
          rw [W.η.tgt_arr, (hg s).tgt, (F'.proj_on ..).src]
        rw [← Arr.map_comp, ← arr_compT W.η (hf.tgt.trans (h'.rf.valid.res A (A.box s) v).src.symm),
            ← res s hs, arr_compT W.η ((h.rf.valid.res B (B.box s) u).tgt.trans (hg s).src.symm),
            Arr.map_comp,
            arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (hg s).src, ← (h.rf.valid.res B (B.box s) u).tgt, ← W.η.tgt_arr]; exact (W.η.arr _).map_le_full _),
            ← Arr.ker_comp hmid_3, proj s hm]
        have htest : (W.η.arr (F.fam.res B (B.box s) u)).map (F.slotKer B u P) ≤
            (F.proj (B.box s) u (B.zone P s)).ker := by
          rw [arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.res B (B.box s) u).src]; exact hslot_le B u P),
              ← Arr.ker_comp (by rw [W.η.tgt_arr, (h.rf.valid.res B (B.box s) u).tgt, (F.proj_on ..).src])]
          exact ciInf_le (OrderBot.bddBelow _) (⟨s, hs0.le, hs.trans ha.2⟩ : Icc 0 B.h)
        exact htest.trans ((masks_ker_anti (hmasks (B.box s) u) hm (box_measurableSet_zone B P s)
          fun _ hz => ⟨Band.strip_mono ha.1 hz.1, hz.2⟩).trans (Arr.ker_le_ker_comp _ _))
      · have he : (W.η.ob (F'.fam.S (A.box 0) v)).full = ⊥ :=
          Ob.rk_eq_zero.mp (by change W.r (F'.fam.S (A.box 0) v) = 0; simp [h'.rf.rank_S, Box.mass])
        have hm := (W.η.arr (F'.fam.res A (A.box 0) v)).map_le_full ((W.η.arr f).map (F.slotKer B u P))
        rw [W.η.tgt_arr, (h'.rf.valid.res A (A.box 0) v).tgt, he] at hm
        exact hm.trans bot_le
    have hlen_comap_epi : ∀ {C : Sheet} [C.Length] {f : C.Arr} {X Y U},
        Arr.On f X Y → f.Epi → U ≤ Y.full → len (f.comap U) = X.rk - Y.rk + len U :=
      fun {C} _ {f} {X Y U} on he hu => by
        rw [Arr.len_comap, he, on.tgt, inf_eq_right.mpr hu, ← on.src, ← on.tgt,
            ← Arr.len_add_ker f, Arr.Epi.len_eq he]; ring
    have hslot_res : ∀ {B A : Box}, A ≤ B → ∀ w P,
        (W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P) = F.slotKer B w (P ⊓ A.profile) :=
      fun {B A} ha w P => symm <| eq_of_len_eq
        (by rw [← arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.res B A w).src]; exact hslot_le B w _),
                ← hslot_clip A w P]
            exact hmap_slotKer ha (fun s => F.fam.res (B.box s) (A.box s) w) h
              (h.rf.valid.res B A w) (fun _ => h.rf.valid.res _ _ _)
              (fun s hs => by
                have h1 := h.rf.res_comp (B := B) (A := B.box s) (D := A.box s)
                  (hbox_band_le (hs.trans ha.2)) ⟨ha.1, le_rfl⟩
                have h2 := h.rf.res_comp (B := B) (A := A) (D := A.box s)
                  ha (hbox_band_le hs)
                exact (h1 w).trans (h2 w).symm)
              (fun _ => h.proj_res _ _ _) (P ⊓ A.profile))
        (by rw [hlen_comap_epi (X := W.η.ob (F.fam.S B w)) (Y := W.η.ob (F.fam.S A w))
                  ⟨by rw [W.η.src_arr, (h.rf.valid.res B A w).src], by rw [W.η.tgt_arr, (h.rf.valid.res B A w).tgt]⟩
                  (hepi_res ha w) (hslot_le A w P),
                hlen_slotKer, hlen_slotKer, inf_assoc, inf_eq_left.mpr (Box.profile_mono ha),
                show (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass from h.rf.rank_S B w,
                show (W.η.ob (F.fam.S A w)).rk = F.fam.ρ * A.mass from h.rf.rank_S A w]; ring)
    have hmap_slot_res : ∀ {B A : Box}, A ≤ B → ∀ w P,
        (W.η.arr (F.fam.res B A w)).map (F.slotKer B w P) = F.slotKer A w P :=
      fun {B A} ha w P => by
        have ke := hslot_res ha w A.profile
        rw [hslot_box, Arr.comap_bot, inf_idem] at ke
        symm
        have hsub : F.slotKer A w P ≤ (W.η.arr (F.fam.res B A w)).im := by
          rw [hepi_res ha w, W.η.tgt_arr, (h.rf.valid.res B A w).tgt]; exact hslot_le A w P
        rw [← arr_map_comap_of_le (W.η.arr (F.fam.res B A w)) hsub,
            hslot_res ha, splitLaw_inf (hslot_split B w), arr_map_sup, ← ke, Arr.map_ker, sup_bot_eq]
    have hmap_slot_rad : ∀ B {q}, q ∈ S → ∀ {u v}, u ≤ v → ∀ P,
        (W.η.arr ((F.fam.slot B).rad q u v)).map (F.slotKer B u P) = F.slotKer B v P :=
      fun B {q} hq {u v} hu P => eq_of_len_eq
        (hmap_slotKer le_rfl (fun s => (F.fam.slot (B.box s)).rad q u v) h
          ((h.rf.valid.slot B).rad q u v) (fun _ => (h.rf.valid.slot _).rad q u v)
          (fun _ _ => ((h.rf.res_hom _ _).rad q u v).symm) (fun _ => h.proj_rad _ _ _ _) P)
        (by rw [Arr.Mono.len_map (hiso_rad B hq hu).1 (by rw [W.η.src_arr, ((h.rf.valid.slot B).rad q u v).src]; exact hslot_le B u P),
                hlen_slotKer, hlen_slotKer])
    have hcomap_slot_rad : ∀ B {q}, q ∈ S → ∀ {u v}, u ≤ v → ∀ P,
        (W.η.arr ((F.fam.slot B).rad q u v)).comap (F.slotKer B v P) = F.slotKer B u P :=
      fun B {q} hq {u v} hu P => by
        rw [← hmap_slot_rad B hq hu P,
            Arr.Mono.comap_map (hiso_rad B hq hu).1 (by rw [W.η.src_arr, ((h.rf.valid.slot B).rad q u v).src]; exact hslot_le B u P)]
    have hslot_hom : ∀ {F' : PhaseRF W S G} (h' : F'.Valid) {f} (hf : F.IsHom F' f) (B w P),
        (W.η.arr (f (.slot B w))).map (F.slotKer B w P) ≤ F'.slotKer B w P :=
      fun {F'} h' {f} hf B w P =>
        hmap_slotKer le_rfl (fun s => f (.slot (B.box s) w)) h' (hf.fam.on _)
          (fun _ => hf.fam.on _) (fun _ _ => hf.fam.res _ _ _) (fun _ => hf.proj _ _) P
    -- Tape laws
    have hker_le_clip : ∀ w P B, F.ker w P ≤ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) :=
      fun w P B => ciInf_le (OrderBot.bddBelow _) B
    have hker_le : ∀ w P, F.ker w P ≤ (W.η.ob (F.fam.T w)).full := fun w P =>
      (hker_le_clip w P default).trans (by rw [← (h.rf.valid.eval default w).src, ← W.η.src_arr]; exact (W.η.arr _).comap_le_full _)
    have hker_zero : ∀ w, F.ker w 0 = (W.η.ob (F.fam.T w)).full := fun w =>
      le_antisymm (hker_le w 0) (le_ciInf fun B => by
        rw [hslot_zero, Arr.comap_full (by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]), W.η.src_arr, (h.rf.valid.eval B w).src])
    have hker_anti : ∀ w, Antitone (F.ker w) := fun w _ _ hp =>
      le_ciInf fun B => (hker_le_clip w _ B).trans ((W.η.arr _).comap_mono (splitLaw_anti (hslot_split B w) hp))
    have hker_sup : ∀ w P Q, F.ker w (P ⊔ Q) = F.ker w P ⊓ F.ker w Q := fun w P Q =>
      le_antisymm (le_inf (hker_anti w le_sup_left) (hker_anti w le_sup_right))
        (le_ciInf fun B => by
          rw [splitLaw_sup (hslot_split B w), Arr.comap_inf]
          exact inf_le_inf (hker_le_clip w P B) (hker_le_clip w Q B))
    have hcomap_clip : ∀ {B A : Box}, A ≤ B → ∀ w P,
        (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w (P ⊓ A.profile)) =
          (W.η.arr (F.fam.eval A w)).comap (F.slotKer A w P) := fun {B A} ha w P => by
      have hmid_e : (W.η.arr (F.fam.eval B w)).tgt = (W.η.arr (F.fam.res B A w)).src := by
        rw [W.η.tgt_arr, W.η.src_arr, (h.rf.valid.eval B w).tgt, (h.rf.valid.res B A w).src]
      rw [← hslot_res ha, ← Arr.comap_comp hmid_e, ← arr_compT W.η ((h.rf.valid.eval B w).tgt.trans (h.rf.valid.res B A w).src.symm),
          h.rf.res_eval ha]
    have hker_clip : ∀ (B : Box) w P,
        F.ker w (P ⊓ B.profile) = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := fun B w P =>
      le_antisymm (by simpa only [hslot_clip B w P] using hker_le_clip w (P ⊓ B.profile) B)
        (le_ciInf fun A => by
          rw [← hslot_clip A w, inf_assoc]
          rcases box_exists_or_disjoint_profile B A (G := G) with hd | ⟨C, hb, ha, e⟩
          · rw [hd.eq_bot, inf_bot_eq, bot_eq_zero, hslot_zero,
                Arr.comap_full (by rw [W.η.tgt_arr, (h.rf.valid.eval A w).tgt]), W.η.src_arr, (h.rf.valid.eval A w).src,
                ← (h.rf.valid.eval B w).src, ← W.η.src_arr]; exact (W.η.arr _).comap_le_full _
          · rw [e, hcomap_clip ha, ← hcomap_clip hb]
            exact (W.η.arr _).comap_mono (splitLaw_anti (hslot_split B w) inf_le_left))
    have hker_box : ∀ (B : Box) w, F.ker w B.profile = F.fam.evalKer B w := fun B w => by
      rw [← inf_eq_left.mpr (le_refl B.profile), hker_clip, hslot_box]; rfl
    have hlen_ker_le : ∀ {B : Box} {P : Profile G}, P ≤ B.profile → ∀ {w}, B.mass ≤ w →
        len (F.ker w P) = F.fam.ρ * (w - F.intensity.m P) := fun {B P} hb {w} hw => by
      rw [← inf_eq_left.mpr hb, hker_clip,
          hlen_comap_epi (X := W.η.ob (F.fam.T w)) (Y := W.η.ob (F.fam.S B w))
            ⟨by rw [W.η.src_arr, (h.rf.valid.eval B w).src], by rw [W.η.tgt_arr, (h.rf.valid.eval B w).tgt]⟩
            (hmax.eval_epi hw) (hslot_le B w P),
          hlen_slotKer, inf_eq_left.mpr hb,
          show (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass from h.rf.rank_S B w,
          show (W.η.ob (F.fam.T w)).rk = F.fam.ρ * max w 0 from h.rf.rank_T w,
          max_eq_left (B.mass_nonneg.trans hw)]; ring
    have hdist_of_le : ∀ w {P Q : Profile G}, P ≤ Q →
        dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * (F.intensity.m Q - F.intensity.m P) :=
      fun w {P Q} hp => profile_induction_sup_clip hp zero_lt_one
        (C := fun Q => dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * (F.intensity.m Q - F.intensity.m P))
        (by simp) fun A _ _ ih B _ => by
          refine (dist_triangle _ (F.ker w A) _).trans ((add_le_add ih ?_).trans (by rw [← mul_add, sub_add_sub_cancel']))
          calc dist (F.ker w A) (F.ker w (A ⊔ Q ⊓ B.profile))
              = dist (F.ker w A ⊓ F.ker w (A ⊓ (Q ⊓ B.profile))) (F.ker w A ⊓ F.ker w (Q ⊓ B.profile)) := by
                  rw [inf_eq_left.mpr (hker_anti w inf_le_left), hker_sup]
            _ ≤ dist (F.ker w (A ⊓ (Q ⊓ B.profile))) (F.ker w (Q ⊓ B.profile)) := d1_inf_left_le ..
            _ ≤ dist (F.slotKer B w (A ⊓ Q)) (F.slotKer B w Q) := by
                  rw [show A ⊓ (Q ⊓ B.profile) = (A ⊓ Q) ⊓ B.profile from (inf_assoc ..).symm,
                      hker_clip B w (A ⊓ Q), hker_clip B w Q]; exact Arr.dist_comap_le ..
            _ = F.fam.ρ * (F.intensity.m (A ⊔ Q ⊓ B.profile) - F.intensity.m A) := by
                  rw [hdist_slotKer, show A ⊓ Q ⊓ B.profile = A ⊓ (Q ⊓ B.profile) from inf_assoc ..,
                      intensity_δ_of_le _ inf_le_right]
                  congr 1; linear_combination -F.intensity.m_sup_add_m_inf A (Q ⊓ B.profile)
    have hdist_ker : ∀ w P Q, dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * F.intensity.δ P Q :=
      fun w P Q => (dist_triangle_right _ _ (F.ker w (P ⊔ Q))).trans <|
        (add_le_add (hdist_of_le w le_sup_left) (hdist_of_le w le_sup_right)).trans_eq <| by
          rw [← mul_add, intensity_δ_eq]; congr 1; linear_combination F.intensity.m_sup_add_m_inf P Q
    have hker_congr : ∀ w {P Q}, F.intensity.δ P Q = 0 → F.ker w P = F.ker w Q :=
      fun w {P Q} hδ => dist_eq_zero.mp (le_antisymm ((hdist_ker w P Q).trans (by rw [hδ, mul_zero])) dist_nonneg)
    have hker_hom : ∀ {F' : PhaseRF W S G} (h' : F'.Valid) {f} (hf : F.IsHom F' f) w P,
        (W.η.arr (f (.tape w))).map (F.ker w P) ≤ F'.ker w P := fun {F'} h' {f} hf w P =>
      le_ciInf fun B => by
        have htape_tgt : (f (.tape w)).tgt = F'.fam.T w := (hf.fam.on (.tape w)).tgt
        rw [← arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h'.rf.valid.eval B w).src, ← htape_tgt, ← W.η.tgt_arr]; exact (W.η.arr _).map_le_full _),
            ← Arr.map_comp, ← arr_compT W.η (htape_tgt.trans (h'.rf.valid.eval B w).src.symm),
            ← hf.fam.eval B w, arr_compT W.η ((h.rf.valid.eval B w).tgt.trans (hf.fam.on (.slot B w)).src.symm),
            Arr.map_comp]
        exact ((W.η.arr _).map_mono ((arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.eval B w).src]; exact hker_le w P)).mpr (hker_le_clip w P B))).trans (hslot_hom h' hf B w P)
    have hcomap_ker_rad : ∀ {q}, q ∈ S → ∀ {u v}, u ≤ v → ∀ P,
        (W.η.arr (F.fam.tape.rad q u v)).comap (F.ker v P) = F.ker u P := fun {q} hq {u v} hu P => by
      have eqB : ∀ B : Box, (W.η.arr (F.fam.tape.rad q u v)).comap
          ((W.η.arr (F.fam.eval B v)).comap (F.slotKer B v P)) =
          (W.η.arr (F.fam.eval B u)).comap (F.slotKer B u P) := fun B => by
        have hm1 : (W.η.arr (F.fam.tape.rad q u v)).tgt = (W.η.arr (F.fam.eval B v)).src := by
          rw [W.η.tgt_arr, W.η.src_arr, (h.rf.valid.tape.rad q u v).tgt, (h.rf.valid.eval B v).src]
        have hm2 : (W.η.arr (F.fam.eval B u)).tgt = (W.η.arr ((F.fam.slot B).rad q u v)).src := by
          rw [W.η.tgt_arr, W.η.src_arr, (h.rf.valid.eval B u).tgt, ((h.rf.valid.slot B).rad q u v).src]
        rw [← Arr.comap_comp hm1, ← arr_compT W.η ((h.rf.valid.tape.rad q u v).tgt.trans (h.rf.valid.eval B v).src.symm),
            (h.rf.eval_hom B).rad q u v,
            arr_compT W.η ((h.rf.valid.eval B u).tgt.trans ((h.rf.valid.slot B).rad q u v).src.symm),
            Arr.comap_comp hm2, hcomap_slot_rad B hq hu P]
      refine le_antisymm (le_ciInf fun B => ((W.η.arr _).comap_mono (hker_le_clip v P B)).trans (eqB B).le) ?_
      rw [← arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.tape.rad q u v).src]; exact hker_le u P)]
      exact le_ciInf fun B =>
        (arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.tape.rad q u v).src]; exact hker_le u P)).mpr
          ((eqB B).symm ▸ hker_le_clip u P B)
    have hsep : ∀ {ι : Type} [Fintype ι] (B : ι → Box),
        Pairwise (fun j k => (B j).Disj (B k).band) → ∀ {w}, 0 < w → ∑ j, (B j).mass = w →
        ∀ x, (∀ j, x ≤ F.ker w (B j).profile) → x ≤ ⊥ := fun {ι} _ B disj {w} hw mass x hx => by
      obtain ⟨i⟩ : Nonempty ι := by by_contra! he; rw [Fintype.sum_empty] at mass; exact hw.ne mass
      have hm := hmax.joint_mono disj mass.ge
      rw [← hm, ker_arr_joint_iff h.rf.valid W.η B w]
      exact ⟨(hx i).trans (hker_le w _), fun j => (hx j).trans_eq (hker_box (B j) w)⟩
    -- RegLaw
    have hreg_zero : F.Regular 0 := ⟨fun B w => by rw [hslot_zero]; exact bundle_reg_full (h.rf.bundle_S B w)⟩
    have hreg_sup : ∀ {P Q}, F.Regular P → F.Regular Q → F.Regular (P ⊔ Q) := fun hp hq =>
      ⟨fun B w => by rw [splitLaw_sup (hslot_split B w)]; exact reg_inf (hp.reg B w) (hq.reg B w)⟩
    have hreg_inf : ∀ {P Q}, F.Regular P → F.Regular Q → F.Regular (P ⊓ Q) := fun hp hq =>
      ⟨fun B w => by rw [splitLaw_inf (hslot_split B w)]; exact reg_sup (hp.reg B w) (hq.reg B w)⟩
    have hreg_slot : ∀ {B : Box} {w P}, W.Reg (F.fam.S B w) (F.slotKer B w P) → ∀ u,
        W.Reg (F.fam.S B u) (F.slotKer B u P) := fun {B w P} hr u => by
      obtain ⟨q, hq⟩ := S.exists_mem
      rcases le_total w u with hw | hw
      · rw [← hmap_slot_rad B hq hw]; exact reg_map hr (h.rf.bundle_S B u) ((h.rf.valid.slot B).rad q w u)
      · rw [← hcomap_slot_rad B hq hw]; exact reg_comap hr (h.rf.bundle_S B u) ((h.rf.valid.slot B).rad q u w)
    have hreg_of_slot : ∀ {B : Box} {P}, P ≤ B.profile → ∀ {w},
        W.Reg (F.fam.S B w) (F.slotKer B w P) → F.Regular P := fun {B P} hp {w} hr =>
      ⟨fun A u => by
        rw [← hslot_clip A u, show P ⊓ A.profile = P ⊓ (B.profile ⊓ A.profile) by rw [← inf_assoc, inf_of_le_left hp]]
        rcases box_exists_or_disjoint_profile B A (G := G) with hd | ⟨C, hb, ha, he⟩
        · rw [hd.eq_bot, inf_bot_eq, bot_eq_zero, hslot_zero]; exact bundle_reg_full (h.rf.bundle_S A u)
        · rw [he, ← hslot_res ha, ← hmap_slot_res hb]
          exact reg_comap (reg_map (hreg_slot hr u) (h.rf.bundle_S C u) (h.rf.valid.res B C u))
            (h.rf.bundle_S A u) (h.rf.valid.res A C u)⟩
    have hreg_box : ∀ B : Box, F.Regular B.profile := fun B =>
      hreg_of_slot le_rfl (w := 0) (by rw [hslot_box]; exact bundle_reg_bot (h.rf.bundle_S B 0))
    have hreg_ker : ∀ {P}, F.Regular P → ∀ w, W.Reg (F.fam.T w) (F.ker w P) := fun {P} hp w =>
      profile_of_clip P zero_lt_one (C := fun Q => W.Reg (F.fam.T w) (F.ker w Q))
        (by rw [hker_zero]; exact bundle_reg_full (h.rf.bundle_T w))
        (fun hs ht => by rw [hker_sup]; exact reg_inf hs ht)
        (fun B _ => by rw [hker_clip]; exact reg_comap (hp.reg B w) (h.rf.bundle_T w) (h.rf.valid.eval B w))
    have hreg_of_ker : ∀ (hi : F.Interpolates) {P : Profile G} {w}, P.mass < w →
        W.Reg (F.fam.T w) (F.ker w P) → F.Regular P := fun hi {P w} hw hr =>
      profile_of_clip P (sub_pos.mpr hw) hreg_zero hreg_sup fun B hb => by
        have hw' : P.mass + (B.profile (G := G)).mass ≤ w := by rw [box_mass_profile]; linarith
        have hm : B.mass ≤ w := by linarith [P.mass_nonneg]
        refine hreg_of_slot (w := w) inf_le_right ?_
        have hker_inf : F.ker w (P ⊓ B.profile) = F.ker w P ⊔ F.ker w B.profile := by
          refine (eq_of_len_eq (sup_le (hker_anti w inf_le_left) (hker_anti w inf_le_right)) ?_).symm
          have m := profile_mass_sup_add_mass_inf P B.profile
          have hu : (P ⊔ B.profile).mass ≤ w := by linarith [(P ⊓ B.profile).mass_nonneg]
          have lv := len_val (F.ker w P) (F.ker w B.profile)
          have interp : ∀ Q : Profile G, Q.mass ≤ w → len (F.ker w Q) = F.fam.ρ * (w - Q.mass) :=
            fun Q hQ => by rw [hi, max_eq_left (sub_nonneg.mpr hQ)]
          rw [← hker_sup, interp _ hu, interp _ ((Profile.mass_mono le_sup_left).trans hu),
              interp _ ((Profile.mass_mono le_sup_right).trans hu)] at lv
          rw [interp _ ((Profile.mass_mono inf_le_sup).trans hu)]
          linear_combination lv + F.fam.ρ * m
        rw [hslot_clip B w,
            ← arr_map_comap_of_le (W.η.arr (F.fam.eval B w)) (V := F.slotKer B w P)
                (by rw [hmax.eval_epi hm, W.η.tgt_arr, (h.rf.valid.eval B w).tgt]; exact hslot_le B w P),
            ← hker_clip, hker_inf]
        exact reg_map (reg_sup hr (hreg_ker (hreg_box B) w)) (h.rf.bundle_S B w) (h.rf.valid.eval B w)
    -- CostLaw
    have hof_submod : ∀ {A D : W.C.Ob} {X Y X' Y' : W.G.Cut},
        (W.Reg A X → W.Reg D Y → W.Reg A X' ∧ W.Reg D Y' ∧ W.deg A X + W.deg D Y ≤ W.deg A X' + W.deg D Y') →
        F.cutCost A X' + F.cutCost D Y' ≤ F.cutCost A X + F.cutCost D Y := fun {A D X Y X' Y'} hxy => by
      by_cases hx : F.cutCost A X = ⊤
      · rw [hx, EReal.top_add_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
      by_cases hy : F.cutCost D Y = ⊤
      · rw [hy, EReal.add_top_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
      replace hx := F.cutCost_ne_top.mp hx; replace hy := F.cutCost_ne_top.mp hy
      obtain ⟨hx', hy', le⟩ := hxy hx hy
      rw [F.cutCost_of_reg hx, F.cutCost_of_reg hy, F.cutCost_of_reg hx', F.cutCost_of_reg hy',
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, ← add_div,
          div_le_div_iff_of_pos_right hρ]
      linarith
    have hcost_full : ∀ {A : W.C.Ob}, W.Bundle A → F.cutCost A (W.η.ob A).full = 0 := fun ha => by
      rw [F.cutCost_of_reg (bundle_reg_full ha), deg_full, sub_self, zero_div, EReal.coe_zero]
    have htape_nn : ∀ w X, 0 ≤ F.cutCost (F.fam.T w) X := fun w X => by
      unfold PhaseRF.cutCost; split
      · rename_i hx
        rw [(h.rf.tape.neutral w).eq, zero_sub, EReal.coe_nonneg]
        exact div_nonneg (neg_nonneg.mpr ((h.rf.tape.neutral w).le hx)) hρ.le
      · exact le_top
    have hheq : ∀ {w P}, W.Reg (F.fam.T w) (F.ker w P) →
        F.h w P = ↑(-W.deg (F.fam.T w) (F.ker w P) / F.fam.ρ : ℝ) := fun hr => by
      rw [PhaseRF.h, F.cutCost_of_reg hr, (h.rf.tape.neutral _).eq, zero_sub]
    have hmap_eval : ∀ {B : Box} {P : Profile G}, P ≤ B.profile → ∀ {w}, B.mass ≤ w →
        (W.η.arr (F.fam.eval B w)).map (F.ker w P) = F.slotKer B w P := fun {B P} hp {w} hw => by
      have hk : F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
        rw [← hker_clip B w P, inf_eq_left.mpr hp]
      rw [hk]
      exact arr_map_comap_of_le (W.η.arr (F.fam.eval B w))
        (by rw [hmax.eval_epi hw, W.η.tgt_arr, (h.rf.valid.eval B w).tgt]; exact hslot_le B w P)
    have heval_submod : ∀ P {B : Box} {Q : Profile G}, Q ≤ B.profile → ∀ w,
        F.h w (P ⊔ Q) + F.cutCost (F.fam.S B w)
          (F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P)) ≤
          F.h w P + F.charge B w Q := fun P {B Q} hq w => by
      change F.cutCost (F.fam.T w) (F.ker w (P ⊔ Q)) + F.cutCost (F.fam.S B w) _ ≤
        F.cutCost (F.fam.T w) (F.ker w P) + F.cutCost (F.fam.S B w) (F.slotKer B w Q)
      have hk : F.ker w (P ⊔ Q) = F.ker w P ⊓ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w Q) := by
        rw [hker_sup]
        have hq' := hker_clip B w Q
        rw [inf_eq_left.mpr hq] at hq'
        exact congrArg (F.ker w P ⊓ ·) hq'
      rw [hk]
      exact hof_submod (A := F.fam.T w) (D := F.fam.S B w)
        (X := F.ker w P) (Y := F.slotKer B w Q)
        (X' := F.ker w P ⊓ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w Q))
        (Y' := F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P))
        fun hx hy =>
          ⟨reg_inf hx (reg_comap hy hx.bundle (h.rf.valid.eval B w)),
           reg_sup hy (reg_map hx (h.rf.bundle_S B w) (h.rf.valid.eval B w)),
           map_supermod (h.rf.valid.eval B w) hx hy⟩
    have hh_zero : ∀ w, F.h w 0 = 0 := fun w => by
      rw [PhaseRF.h, hker_zero, hcost_full (h.rf.bundle_T w)]
    have hcharge_zero : ∀ B w, F.charge B w 0 = 0 := fun B w => by
      rw [PhaseRF.charge, hslot_zero, hcost_full (h.rf.bundle_S B w)]
    -- LocalLaw
    have hloc : ∀ {p : Nat.Primes}, p ∈ S → ∀ {d : ℝ}, 0 ≤ d → LocalLaw F p d := fun {p} hp {d} hd => by
      have hl := LocalTheory.law h hp hd
      have hsplit : ∀ B w, SplitLaw ((W.place (some p)).red d (F.fam.S B w))
          (F.loc p d B w) (locSlotKer F p d B w) := fun B w => {
        masks := hl.masks B w
        le := fun P => dom_spec_le ⟨⟨h.rf.bundle_S B w, hslot_le B w P⟩, Or.inl (W.extended (some p))⟩ hd
        zero := by rw [locSlotKer, hslot_zero, place_spec_full _ hd (h.rf.bundle_S B w)]
        map := fun {P Q E} he hle =>
          spec_map_spec (specializable_spec (h.specializable hp hd B w he)) (W.extended (some p))
            (hslot_le B w P) (hslot_le B w Q) ((hslot_split B w).map he hle)
      }
      exact {
        le := fun B w => (hsplit B w).le
        zero := fun B w => (hsplit B w).zero
        box := fun B w => by rw [locSlotKer, hslot_box, place_spec_bot _ hd (h.rf.bundle_S B w)]
        piece := fun B w P {E} hE => splitLaw_piece (hsplit B w) P hE
        sup := fun B w => splitLaw_sup (hsplit B w)
        inf := fun B w => splitLaw_inf (hsplit B w)
        anti := fun B w => splitLaw_anti (hsplit B w)
        res := fun {B A} ha w P => by
          rw [locSlotKer, locSlotKer, ← hslot_res ha]
          symm
          let v := W.place (some p)
          have e : v.Extended := W.extended (some p)
          have haB : W.Bundle (F.fam.S B w) := h.rf.bundle_S B w
          have haA : W.Bundle (F.fam.S A w) := h.rf.bundle_S A w
          have hf := h.rf.valid.res B A w
          have hY : F.slotKer A w P ≤ (W.η.ob (F.fam.S A w)).full := hslot_le A w P
          have hdomY : v.Dom (F.fam.S A w) (F.slotKer A w P) := ⟨⟨haA, hY⟩, Or.inl e⟩
          have hdomC : v.Dom (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) :=
            dom_comap hdomY haB hf
          have hle : v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) ≤
              (v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P)) :=
            dom_spec_comap_le hdomY hd haB hf
          have hspecY_le : v.spec d (F.fam.S A w) (F.slotKer A w P) ≤ (v.red d (F.fam.S A w)).full :=
            dom_spec_le hdomY hd
          have hron : Arr.On (v.redArr d (F.fam.res B A w)) (v.red d (F.fam.S B w)) (v.red d (F.fam.S A w)) :=
            redArr_on v hf
          have hproj_on : Arr.On ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P)))
              (v.red d (F.fam.S A w)) ((v.red d (F.fam.S A w)).quot (v.spec d (F.fam.S A w) (F.slotKer A w P))) :=
            ⟨Ob.src_proj _ _, Ob.tgt_proj _ _⟩
          have hmid : (v.redArr d (F.fam.res B A w)).tgt =
              ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P))).src :=
            hron.tgt.trans (Ob.src_proj _ _).symm
          have he' : (v.redArr d (F.fam.res B A w)).Epi := hloc_epi_res hp hd ha w
          have hmapf : ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P))).map
              (v.red d (F.fam.S A w)).full =
              ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P))).im :=
            Arr.map_full hproj_on.src
          have hcg : W.charge (Arr.comp ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P)))
              (v.redArr d (F.fam.res B A w))).im +
              W.charge (Arr.comp ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P)))
                (v.redArr d (F.fam.res B A w))).ker =
              W.charge (v.red d (F.fam.S B w)).full := by
            have := charge_arr_add_ker W.charge (Arr.comp ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P)))
              (v.redArr d (F.fam.res B A w)))
            change W.charge _ + W.charge _ = W.charge _ at this
            simpa only [Arr.src_comp, hron.src] using this
          rw [Arr.im_comp, epi_im_eq_tgt he', hron.tgt, hmapf,
              Arr.ker_comp hmid, Ob.ker_proj hspecY_le] at hcg
          have hcp : W.charge ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P))).im +
              W.charge (v.spec d (F.fam.S A w) (F.slotKer A w P)) =
              W.charge (v.red d (F.fam.S A w)).full := by
            have := charge_arr_add_ker W.charge ((v.red d (F.fam.S A w)).proj (v.spec d (F.fam.S A w) (F.slotKer A w P)))
            change W.charge _ + W.charge _ = W.charge _ at this
            simpa only [hproj_on.src, Ob.ker_proj hspecY_le] using this
          have hcC : W.charge (v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P))) =
              v.weight * d * len ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) :=
            dom_charge_spec hdomC hd
          have hcY : W.charge (v.spec d (F.fam.S A w) (F.slotKer A w P)) =
              v.weight * d * len (F.slotKer A w P) :=
            dom_charge_spec hdomY hd
          have hcB : W.charge (v.red d (F.fam.S B w)).full =
              v.weight * d * len (W.η.ob (F.fam.S B w)).full := by
            rw [← place_spec_full v hd haB]
            exact dom_charge_spec ⟨⟨haB, le_rfl⟩, Or.inl e⟩ hd
          have hcA : W.charge (v.red d (F.fam.S A w)).full =
              v.weight * d * len (W.η.ob (F.fam.S A w)).full := by
            rw [← place_spec_full v hd haA]
            exact dom_charge_spec ⟨⟨haA, le_rfl⟩, Or.inl e⟩ hd
          have hlenC : len ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P)) =
              len (W.η.ob (F.fam.S B w)).full - len (W.η.ob (F.fam.S A w)).full + len (F.slotKer A w P) :=
            hlen_comap_epi ⟨by rw [W.η.src_arr, hf.src], by rw [W.η.tgt_arr, hf.tgt]⟩ (hepi_res ha w) hY
          have hceq : W.charge ((v.redArr d (F.fam.res B A w)).comap (v.spec d (F.fam.S A w) (F.slotKer A w P))) =
              W.charge (v.spec d (F.fam.S B w) ((W.η.arr (F.fam.res B A w)).comap (F.slotKer A w P))) := by
            rw [hcC, hlenC, mul_add, mul_sub, ← hcB, ← hcA, ← hcY]
            linarith
          by_contra hne
          exact (charge_strict_mono_lt (tor_strict (tor_red v hd (F.fam.S B w)))
            (hron.src ▸ (v.redArr d (F.fam.res B A w)).comap_le_full _)
            (hle.lt_of_ne hne)).not_ge hceq.le
        eval := fun B w P =>
          spec_map_spec (specializes_arr (W.extended (some p)) hd (h.rf.bundle_T w) (h.rf.bundle_S B w) (h.rf.valid.eval B w))
            (W.extended (some p)) (hker_le w P) (hslot_le B w P)
            ((arr_map_le_iff_le_comap _ (by rw [W.η.src_arr, (h.rf.valid.eval ..).src]; exact hker_le w P)).mpr (hker_le_clip w P B))
      }
    exact {
      host_slotKer := fun B w P => ⟨h.rf.bundle_S B w, hslot_le B w P⟩
      slotKer_zero := hslot_zero
      slotKer_box := hslot_box
      slotKer_clip := hslot_clip
      slotKer_anti := fun B w => splitLaw_anti (hslot_split B w)
      slotKer_sup := fun B w => splitLaw_sup (hslot_split B w)
      slotKer_inf := fun B w => splitLaw_inf (hslot_split B w)
      slotKer_piece := fun B w P {E} hE => splitLaw_piece (hslot_split B w) P hE
      len_slotKer := hlen_slotKer
      dist_slotKer := hdist_slotKer
      slotKer_congr := hslot_congr
      slotKer_res := hslot_res
      map_slotKer_res := hmap_slot_res
      map_slotKer_rad := hmap_slot_rad
      slotKer_hom := hslot_hom
      host_ker := fun w P => ⟨h.rf.bundle_T w, hker_le w P⟩
      ker_zero := hker_zero
      ker_anti := hker_anti
      ker_sup := hker_sup
      ker_clip := hker_clip
      ker_box := hker_box
      dist_ker_le := hdist_ker
      ker_congr := hker_congr
      comap_ker_rad := hcomap_ker_rad
      ker_hom := hker_hom
      len_ker_of_le_box := hlen_ker_le
      separating := hsep
      regular_zero := hreg_zero
      regular_box := hreg_box
      regular_sup := hreg_sup
      regular_inf := hreg_inf
      regular_of_slot := hreg_of_slot
      reg_ker := hreg_ker
      regular_of_ker := hreg_of_ker
      charge_zero := hcharge_zero
      charge_box := fun B w => by
        rw [PhaseRF.charge, hslot_box, F.cutCost_of_reg (bundle_reg_bot (h.rf.bundle_S B w)),
            bundle_deg_bot (h.rf.bundle_S B w), sub_zero]
      charge_submod := fun B w P Q => by
        unfold PhaseRF.charge
        rw [splitLaw_sup (hslot_split B w), splitLaw_inf (hslot_split B w)]
        exact hof_submod fun hx hy => ⟨reg_inf hx hy, reg_sup hx hy, supermod hx hy⟩
      h_zero := hh_zero
      h_nonneg := fun w P => htape_nn w (F.ker w P)
      h_eq := hheq
      h_sup := fun w P Q => by
        unfold PhaseRF.h; rw [hker_sup]
        exact (le_add_of_nonneg_right (htape_nn w _)).trans
          (hof_submod fun hx hy => ⟨reg_inf hx hy, reg_sup hx hy, supermod hx hy⟩)
      h_le_charge := fun {B P} hp {w} hw => by
        have := heval_submod 0 hp w
        rw [show (0 : Profile G) ⊔ P = P from sup_eq_right.mpr bot_le,
            hmap_eval (P := 0) bot_le hw, hslot_zero,
            sup_eq_right.mpr (hslot_le B w P), hcost_full (h.rf.bundle_S B w),
            hh_zero, add_zero, zero_add] at this
        exact this
      charge_le := fun {B P} hp {w} hw => by
        have := heval_submod P (B := B) le_rfl w
        rw [sup_eq_right.mpr hp, hslot_box, hmap_eval hp hw, bot_sup_eq,
            PhaseRF.charge, hslot_box, F.cutCost_of_reg (bundle_reg_bot (h.rf.bundle_S B w)),
            bundle_deg_bot (h.rf.bundle_S B w), sub_zero,
            hheq (hreg_ker (hreg_box B) w), hker_box] at this
        rw [Table.defect, ← sub_neg_eq_add, sub_div, EReal.coe_sub, ← add_sub_assoc,
            EReal.le_sub_iff_add_le (by simp) (by simp), add_comm]
        exact this
      h_sup_le_charge := fun hi hh {B P Q} hq hd {w} hw => by
        have hspan : F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P) =
            (W.η.ob (F.fam.S B w)).full := by
          have m := profile_mass_sup_add_mass_inf P Q
          rw [hd, profile_mass_zero, add_zero] at m
          rw [sup_comm]
          refine eq_of_len_eq (sup_le (by rw [← (h.rf.valid.eval B w).tgt, ← W.η.tgt_arr]; exact (W.η.arr _).map_le_full _) (hslot_le B w Q)) ?_
          have hgap : gap ((W.η.arr (F.fam.eval B w)).map (F.ker w P)) (F.slotKer B w Q) =
              len (F.ker w P) - len (F.ker w (P ⊔ Q)) := by
            let ef := W.η.arr (F.fam.eval B w)
            have hle_ef : F.ker w P ≤ ef.src.full := by
              rw [show ef.src = W.η.ob (F.fam.T w) from
                (W.η.src_arr _).trans (congrArg W.η.ob (h.rf.valid.eval B w).src)]
              exact hker_le w P
            have h2 : ef.map (F.ker w P ⊓ ef.comap (F.slotKer B w Q)) =
                ef.map (F.ker w P) ⊓ F.slotKer B w Q := by
              refine le_antisymm (le_inf (ef.map_mono inf_le_left)
                ((ef.map_mono inf_le_right).trans ((Arr.map_comap ef _).trans_le inf_le_right))) ?_
              intro y ⟨hy1, hy2⟩
              obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy1
              exact Arr.mem_map_of_mem ef ⟨hx, Arr.mem_comap.mpr ⟨hle_ef hx, hy2⟩⟩
            have hinf : (F.ker w P ⊓ ef.comap (F.slotKer B w Q)) ⊓ ef.ker = F.ker w P ⊓ ef.ker := by
              refine le_antisymm (inf_le_inf_right _ inf_le_left)
                (le_inf (le_inf inf_le_left (inf_le_right.trans (ef.ker_le_comap _))) inf_le_right)
            have h1 := Arr.len_map (f := ef) hle_ef
            have h3 := Arr.len_map (f := ef) (U := F.ker w P ⊓ ef.comap (F.slotKer B w Q))
              (inf_le_left.trans hle_ef)
            rw [gap] at h1 h3
            rw [h2, hinf] at h3
            have hk : F.ker w (P ⊔ Q) = F.ker w P ⊓ ef.comap (F.slotKer B w Q) := by
              rw [hker_sup]
              have hq' := hker_clip B w Q
              rw [inf_eq_left.mpr hq] at hq'
              exact congrArg (F.ker w P ⊓ ·) hq'
            rw [gap, hk]
            linarith
          have h1 : len (F.ker w P) = F.fam.ρ * (w - P.mass) := by rw [hi, max_eq_left (by linarith [Q.mass_nonneg])]
          have h2 : len (F.ker w (P ⊔ Q)) = F.fam.ρ * (w - (P ⊔ Q).mass) := by rw [hi, max_eq_left (by linarith)]
          have h3 : len (F.slotKer B w Q) = F.fam.ρ * (B.mass - Q.mass) := by
            rw [hlen_slotKer, inf_eq_left.mpr hq, hh, intensity_m_haar]
          have h4 : len (W.η.ob (F.fam.S B w)).full = F.fam.ρ * B.mass := h.rf.rank_S B w
          have h5 := gap_eq_sup ((W.η.arr (F.fam.eval B w)).map (F.ker w P)) (F.slotKer B w Q)
          have h6 : len ((W.η.arr (F.fam.eval B w)).map (F.ker w P) ⊔ F.slotKer B w Q) -
              len (F.slotKer B w Q) = len (F.ker w P) - len (F.ker w (P ⊔ Q)) :=
            h5.symm.trans hgap
          rw [h1, h2, h3, m] at h6
          rw [h4]
          linarith [show F.fam.ρ * (w - P.mass) - F.fam.ρ * (w - (P.mass + Q.mass)) +
            F.fam.ρ * (B.mass - Q.mass) = F.fam.ρ * B.mass by ring]
        have := heval_submod P hq w
        rwa [hspan, hcost_full (h.rf.bundle_S B w), add_zero] at this
      cutCost_lsc := fun {A} ha => lowerSemicontinuous_iff_isClosed_preimage.mpr fun c => by
        induction c with
        | top => simp
        | bot =>
          have e : F.cutCost A ⁻¹' Iic ⊥ = ∅ := eq_empty_iff_forall_notMem.mpr
            fun X hx => F.cutCost_ne_bot A X (bot_unique hx)
          exact e ▸ isClosed_empty
        | coe c =>
          convert (Coh.Metric.closed ha).preimage
            (continuous_id.prodMk (continuous_const (y := W.d A - c * F.fam.ρ))) using 1
          ext X; simp only [mem_preimage, mem_Iic, mem_ofPred, id_eq, PhaseRF.cutCost]
          split
          · rename_i hx; rw [and_iff_right hx, EReal.coe_le_coe_iff, div_le_iff₀ hρ, sub_le_comm]
          · simp [*]
      loc := hloc
    }

end Conjectures.Bsd.ClosureStFinishService.LocalAux
