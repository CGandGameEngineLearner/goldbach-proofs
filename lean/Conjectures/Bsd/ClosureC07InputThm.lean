import Mathlib
import Conjectures.Bsd.ClosureC04SlotTheory
import Conjectures.Bsd.ClosureC07KernelTheory
import Conjectures.Bsd.ClosureC07LocalTheory
import Conjectures.Bsd.ClosureC07PrslotTheory
import Conjectures.Bsd.ClosureStCheapService
import Conjectures.Bsd.ClosureStUpgradeService
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave

/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/{Beam,Hermite,InputProof}.lean.
   Specialized to the exported PhaseRF and C08 kernel interfaces. We
   compare the kernels of two parallel arrows directly when the image
   of their difference has zero local length. The local slot and kernel
   facts use the verified ClosureStCosetService and ClosureC08OptimizerTheory
   libraries by hengbote. -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomC08Spine
open RadcomMegaC04C06 (SlotTheory UpgradeService)
open RadcomMegaC07C08 (phaseKernel)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory)
open ClosureStCosetService.CosetTopo ClosureStCosetService.KernelBase
open ClosureStCosetService.SlotAux
open ClosureStCosetService.LocalAux (weakRF_isCross weakRF_epi_cross)
open Filter Set Topology MeasureTheory
open scoped ENNReal

open Sheet Arr

namespace SeedC03.Sheet.LocLen
variable {C : Sheet} (ℓ : C.LocLen)

lemma gap_to_inf {U : C.Cut} (hu : ℓ.Local U) (V V' : C.Cut) :
    ℓ.gap U (V ⊓ V') ≤ ℓ.gap U V + ℓ.gap U V' := by
  simpa only [inf_idem] using ℓ.gap_inf_le hu hu V V'

theorem ker_gap_of_sub_zero [C.Ab] {f g : C.Arr} (hp : f.Par g)
    (h : ℓ.arr (f - g) = 0) {U : C.Cut} (hu : ℓ.Local U)
    (hs : ℓ.Local f.src.full) (hl : U ≤ f.src.full) :
    ℓ.gap U f.ker = ℓ.gap U g.ker := by
  have hz : ℓ.gap U (f - g).ker ≤ 0 := by
    apply (ℓ.gap_mono_left hs hl _).trans
    change ℓ.gap f.src.full ((f - g).comap ⊥) ≤ 0
    rw [← ℓ.gap_map (f - g) hs le_rfl, ℓ.gap_bot]
    exact h.le
  have hf : g.ker ⊓ (f-g).ker ≤ f.ker := by
    intro x hx
    have hz' := (Arr.mem_ker.mp hx.2).2
    rw [Arr.sub_apply hp, (Arr.mem_ker.mp hx.1).2, sub_zero] at hz'
    exact Arr.mem_ker.mpr ⟨hx.2.1, hz'⟩
  have hg : f.ker ⊓ (f-g).ker ≤ g.ker := by
    intro x hx
    have hz' := (Arr.mem_ker.mp hx.2).2
    rw [Arr.sub_apply hp, (Arr.mem_ker.mp hx.1).2, zero_sub, neg_eq_zero] at hz'
    exact Arr.mem_ker.mpr ⟨by rw [← hp.1]; exact hx.1.1, hz'⟩
  exact le_antisymm
    ((ℓ.gap_anti_right hu hf).trans ((ℓ.gap_to_inf hu ..).trans (add_le_of_nonpos_right hz)))
    ((ℓ.gap_anti_right hu hg).trans ((ℓ.gap_to_inf hu ..).trans (add_le_of_nonpos_right hz)))

end SeedC03.Sheet.LocLen

namespace SeedC07.PhaseRF

/-- Validity of combined crossing/suffix from M at D to B at d
with exponent n (band shift from destination back to source). -/
structure Fit (p : Nat.Primes) (M : Box) (D : ℝ) (B : Box) (d : ℝ) (n : ℤ) : Prop where
  nonneg : 0 ≤ d
  le : d ≤ D
  cross : Box.Cross p d M B
  translate : B.translate (n * logPrime p) ≤ M

namespace Fit

open Filter

variable {p : Nat.Primes} {M B : Box} {D d : ℝ} {n : ℤ}

lemma eventually (p : Nat.Primes) (I : Band) (hD : 0 ≤ D) (n : ℤ) (B : Box)
    (h : B.band.translate (n * logPrime p) ≤ I) :
    ∀ᶠ t in atTop, Fit p (I.box t) D B D n := by
  let c := logPrime p * min B.nuLo (B.band.translate (n * logPrime p)).nuLo
  have hc : 0 < c := mul_pos (SeedC04.logPrime_pos _) (lt_min B.nuLo_pos Band.nuLo_pos)
  filter_upwards [eventually_ge_atTop B.h, eventually_ge_atTop (D / c + B.h)]
    with t ht ht'
  have : B.translate (n * logPrime p) ≤ I.box t := ⟨h, ht.trans (le_max_left ..)⟩
  refine ⟨hD, le_rfl, ⟨n, this, fun _ => ?_⟩, this⟩
  exact (div_le_iff₀' hc).mp (le_sub_iff_add_le.mpr (ht'.trans (le_max_left ..)))

lemma weaker (h : Fit p M D B d n) {A : Box} (le : A ≤ B) {b}
    (hb : 0 ≤ b) (hd : b ≤ d) :
    Fit p M D A b n :=
  ⟨hb, hd.trans h.le, box_cross_mono (box_cross_right h.cross le) hd,
    (box_translate_le_translate le _).trans h.translate⟩

lemma thinner {I : Band} {a} (h : Fit p M D (I.box a) d n)
    {a'} (ha : a' ≤ a) {b} (hb : 0 ≤ b) (hd : b ≤ d) :
    Fit p M D (I.box a') b n :=
  h.weaker (A := I.box a') ⟨le_rfl, max_le_max ha le_rfl⟩ hb hd

end Fit

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
  (p : S) (w : ℝ)

abbrev LT (d : ℝ) := (W.place (some p.val)).red d (F.fam.T w)

abbrev LS (d : ℝ) (B : Box) := (W.place (some p.val)).red d (F.fam.S B w)

abbrev eva (d : ℝ) (B : Box) := (W.place (some p.val)).redArr d (F.fam.eval B w)

abbrev dropT (D d : ℝ) := (W.place (some p.val)).down D d (F.fam.T w)

/-- Specialized tape kernel. -/
abbrev specKer (d : ℝ) (P : Profile G) := (W.place (some p.val)).spec d (F.fam.T w) (F.ker w P)

/-- Combined crossing and shortening duration. -/
def ray (M : Box) (D : ℝ) (B : Box) (d : ℝ) :=
  Arr.comp (F.fam.cross p d M B w) ((W.place (some p.val)).down D d (F.fam.S M w))

lemma src_ray (M D B d) : (F.ray p w M D B d).src = F.LS p w D M := by
  rw [ray, src_comp, (W.place (some p.val)).src_down]

lemma tgt_ray (M D B d) : (F.ray p w M D B d).tgt = F.LS p w d B := by
  rw [ray, tgt_comp, (F.fam.cross_on ..).2]

lemma dropT_on {D d} (hd : 0 ≤ d) (hD : d ≤ D) :
    Arr.On (F.dropT p w D d) (F.LT p w D) (F.LT p w d) :=
  (W.place (some p.val)).down_on hd hD _

lemma dropT_self (d) : F.dropT p w d d = (F.LT p w d).id :=
  (W.place (some p.val)).down_self ..

variable {F}

lemma Valid.eva_on (h : F.Valid) (d B) :
    Arr.On (F.eva p w d B) (F.LT p w d) (F.LS p w d B) :=
  (W.place (some p.val)).redArr_on d (h.rf.valid.eval B w)

variable {p} {M B : Box} {D d : ℝ} {n : ℤ}

lemma Valid.ray_eva (h : F.Valid) (q : Fit p.val M D B d n) :
    Arr.comp (F.ray p w M D B d) (F.eva p w D M) =
      Arr.comp (F.eva p w d B) (F.dropT p w D d) := by
  unfold ray eva dropT
  rw [comp_assoc, (W.place (some p.val)).down_redArr q.nonneg q.le (h.rf.valid.eval ..),
    ← comp_assoc, (weakRF_isCross h.rf p.property q.nonneg q.cross).eval]

variable (F) [EvalTheory] (ω : (W.place p.val).Ev)

lemma localLT (hd : 0 ≤ d) : ω.len.Local (F.LT p w d).full :=
  ω.local_full ((W.place (some p.val)).local_red hd _)

lemma localLS (hd : 0 ≤ d) (B : Box) : ω.len.Local (F.LS p w d B).full :=
  ω.local_full ((W.place (some p.val)).local_red hd _)

/-- Mask translated to destination (destination z ↦ source z * a^n). -/
def back (a : Z G) (n : ℤ) (U : Set (Z G)) : Set (Z G) :=
  (· * a^n) ⁻¹' U

omit [EvalTheory] in
lemma measurableSet_back (a : Z G) (n : ℤ) {U : Set (Z G)} (h : MeasurableSet U) :
    MeasurableSet (back a n U) :=
  h.preimage (by fun_prop)

omit [EvalTheory] in
@[simp] lemma back_zero (a : Z G) (U : Set (Z G)) : back a 0 U = U := by
  simp [back]

variable {F} {R : Rotation (W.evalBase S) G} [LocalTheory] {U : Set (Z G)}

namespace Seeded

variable (h : F.Seeded R)

include h

variable [KernelTheory]

/-- Leak of a masked slot cut to a ray kernel is leak of its ray
image to the destination piece. -/
lemma gap_ray (q : Fit p.val M D B d n) (hU : MeasurableSet U)
    {X : W.C.Cut} (hX : X ≤ (F.LS p w D M).full) :
    ω.len.gap X ((F.loc p D M w U).comap (RadcomMegaC04C06.crossKer F.fam p w M D B d)) =
      ω.len.gap ((F.ray p w M D B d).map X)
        (RadcomProviders2.PhaseRF.locSlotKer F p d B w (B.profile.piece (back (R.α (Sigma.mk p ω)) n U))) := by

  let c := F.fam.cross p d M B w
  let k := (W.place (some p.val)).down D d (F.fam.S M w)
  let u := F.loc p d M w U
  let v := F.loc p D M w U
  let t := F.loc p d B w (back (R.α (Sigma.mk p ω)) n U)
  have H := (KernelTheory.law h.toValid).loc p.property q.nonneg
  have l := LocalTheory.law h.toValid p.property q.nonneg
  have L := LocalTheory.law h.toValid p.property (q.nonneg.trans q.le)
  have hc : c.On (F.LS p w d M) (F.LS p w d B) := F.fam.cross_on ..
  have hk : k.On (F.LS p w D M) (F.LS p w d M) :=
    (W.place (some p.val)).down_on q.nonneg q.le _
  have hu : u.On (F.LS p w d M) (F.LS p w d M) := (l.masks M w).on _
  have hv : v.On (F.LS p w D M) (F.LS p w D M) := (L.masks M w).on _
  have ht : t.On (F.LS p w d B) (F.LS p w d B) := (l.masks B w).on _
  have hp : (t.comp c).Par (c.comp u) :=
    ⟨hc.1.trans hu.1.symm, ht.2.trans hc.2.symm⟩
  have hz : ω.len.arr (t.comp c - c.comp u) = 0 := by
    have v' := h.transport.loc_cross p.property q.nonneg ω q.cross q.translate w
      (measurableSet_back (R.α (Sigma.mk p ω)) n hU)
    simpa [t, c, u, back, ← Set.preimage_comp, Function.comp_def] using v'
  have hx := (F.localLS w ω (q.nonneg.trans q.le) M).of_le hX
  have h1 : k.map X ≤ (F.LS p w d M).full := by
    rw [← hk.2]
    exact k.map_le_full _
  have h2 := F.localLS w ω q.nonneg M
  have h3 : k.map X ≤ (t.comp c).src.full := by rwa [src_comp, hc.1]
  have eq := ω.len.ker_gap_of_sub_zero hp hz (h2.of_le h1) (by rwa [src_comp, hc.1]) h3
  rw [H.piece _ _ _ (measurableSet_back _ _ hU), H.box, Arr.comap_bot]
  change ω.len.gap X (v.comap (c.comp k).ker) = ω.len.gap ((c.comp k).map X) t.ker
  have e : u.comp k = k.comp v := L.down q.nonneg q.le M w hU
  rw [← ker_comp (f := v) (g := c.comp k) (hv.2.trans hk.1.symm), comp_assoc, ← e,
      ← comp_assoc, ker_comp (f := k) (g := c.comp u) (hk.2.trans hu.1.symm),
      ← ω.len.gap_map k hx (by rwa [hk.1]), ← eq, ker_comp (hc.2.trans ht.1.symm),
      map_comp, ω.len.gap_map c (h2.of_le h1) (by rwa [hc.1])]

lemma gap_ray_eva (q : Fit p.val M D B d n) (hU : MeasurableSet U) (X : W.C.Cut) :
    ω.len.gap ((F.eva p w D M).map X)
        ((F.loc p D M w U).comap (RadcomMegaC04C06.crossKer F.fam p w M D B d)) =
      ω.len.gap ((F.eva p w d B).map ((F.dropT p w D d).map X))
        (RadcomProviders2.PhaseRF.locSlotKer F p d B w (B.profile.piece (back (R.α (Sigma.mk p ω)) n U))) := by
  have hx := (F.eva p w D M).map_le_full X
  rw [(h.toValid.eva_on ..).2] at hx
  rw [h.gap_ray w ω q hU hx, ← map_comp, h.toValid.ray_eva w q, map_comp]

/-- Feeding a tape condition into a masked ray.
The evaluated slot image lies (modulo nulls) in the masked kernel. -/
lemma feed (q : Fit p.val M D B D n) (hU : MeasurableSet U)
    {P : Profile G} (hP : B.profile.piece (back (R.α (Sigma.mk p ω)) n U) ≤ P)
    {X : W.C.Cut} (hX : X ≤ F.specKer p w D P) :
    ω.len.gap ((F.eva p w D M).map X)
      ((F.loc p D M w U).comap (RadcomMegaC04C06.crossKer F.fam p w M D B D)) = 0 := by
  rw [h.gap_ray_eva w ω q hU, dropT_self, Ob.map_id]
  have k := (KernelTheory.law h.toValid).loc p.property q.nonneg
  exact ω.len.gap_of_le (((F.eva p w D B).map_mono
    (inf_le_left.trans hX)).trans ((k.eval ..).trans (k.anti B w hP)))

end Seeded

omit [LocalTheory]
namespace Valid

variable (h : F.Valid)

include h

omit [EvalTheory] in
lemma eva_le (d B X) :
    (F.eva p w d B).map X ≤ (F.LS p w d B).full := by
  simpa only [(h.eva_on ..).2] using (F.eva p w d B).map_le_full X

lemma local_eva (hd : 0 ≤ d) (B X) :
    ω.len.Local ((F.eva p w d B).map X) :=
  (F.localLS w ω hd B).of_le (h.eva_le ..)

variable [KernelTheory]

omit [EvalTheory] in
lemma specKer_le (hd : 0 ≤ d) (P : Profile G) :
    F.specKer p w d P ≤ (F.LT p w d).full :=
  (W.extended p.val).spec_le hd ((KernelTheory.law h).host_ker ..)

lemma local_specKer (hd : 0 ≤ d) (P : Profile G) :
    ω.len.Local (F.specKer p w d P) :=
  (F.localLT w ω hd).of_le (h.specKer_le w hd P)

end Valid

omit [EvalTheory] in
lemma piece_back_rt (B : Box) (x : Z G) (n : ℤ) (hU : MeasurableSet U) :
    (B.profile.piece (back x n U)).rt (x^n) =
      (B.translate ((x^n).t)).profile.piece U := by
  classical
  have bt : (B.translate ((x^n).t)).profile = (B.profile (G := G)).rt (x^n) := by
    apply Profile.ext
    intro y
    rw [Profile.rt_apply, Box.profile_apply, Box.profile_apply, Box.h_translate]
    simp only [Set.indicator, Box.band_translate, band_mem_strip_translate]
  rw [bt]
  apply Profile.ext
  intro z
  simp only [Profile.rt_apply, Profile.piece_apply _ hU,
    Profile.piece_apply _ (measurableSet_back x n hU), Set.indicator]
  simp only [back, Set.mem_preimage, inv_mul_cancel_right]

end SeedC07.PhaseRF

lemma box_mass_translate (B : Box) (s : ℝ) :
    (B.translate s).mass = B.mass := by
  simp [Box.mass, Box.h_translate, Box.band_translate]

lemma box_vol_translate (B : Box) (s : ℝ) :
    (B.translate s).vol = B.vol * Real.exp s := by
  simp only [Box.vol, Box.h_translate, Box.band_translate, Band.dNu,
    band_nuHi_translate, Band.nuLo_translate]
  ring

open Sheet SeedC03.HeckeWeil.AR

namespace SeedC03.Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen)

/-- Specialized condition cut K with matching colength; L actual condition in a target.
Leakage through L bounds leakage through K up to cokernel. -/
lemma surcharge {f : C.Arr} {X Y : C.Ob} (hf : Arr.On f X Y)
    (hx : ℓ.Local X.full)
    {K L : C.Cut} (hK : K ≤ X.full) (hL : ℓ.Local L)
    (hm : f.map K ≤ L)
    (he : ℓ X.full - ℓ K = ℓ Y.full - ℓ L)
    {W : C.Cut} (hW : W ≤ X.full) :
    ℓ.gap W K ≤ ℓ.gap (f.map W) L + (ℓ Y.full - ℓ f.im) := by
  obtain ⟨rfl, rfl⟩ := hf

  rw [ℓ.gap_map f (hx.of_le hW) hW]
  refine (ℓ.gap_triangle (hx.of_le hW) (hx.of_le (f.comap_le_full L)) K).trans
    (add_le_add le_rfl ?_)
  rw [ℓ.gap_of_ge ((Arr.map_le_iff_le_comap hK).mp hm)]
  have H : ℓ f.im - ℓ L ≤ ℓ.gap (f.map f.src.full) L := ℓ.sub_le_gap f.im hL
  rw [ℓ.gap_map _ hx le_rfl, ℓ.gap_of_ge (f.comap_le_full _)] at H
  linarith only [H, he]

end SeedC03.Sheet.LocLen

namespace SeedC07.PhaseRF
variable [EvalTheory]
variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (p : S) (ω : (W.place p.val).Ev) (w : ℝ)

/-- Evaluated local slot cokernel length. -/
def shortfall (d : ℝ) (B : Box) : ℝ :=
  ω.len (F.LS p w d B).full - ω.len (F.eva p w d B).im

namespace Valid

variable {F p} (h : F.Valid)
include h

lemma shortfall_nonneg {d} (hd : 0 ≤ d) (B) : 0 ≤ F.shortfall p ω w d B := by
  apply sub_nonneg.mpr
  exact ω.len.mono (F.localLS w ω hd B)
    ((F.eva p w d B).im_le_full.trans (by rw [(h.eva_on ..).2]))

omit h in
private lemma len_red {d} (hd : 0 ≤ d) {A} (hA : W.Bundle A) :
    ω.len ((W.place p.val).red d A).full = d * W.r A := by
  rw [← (W.place p.val).spec_full hd hA,
    ω.len_spec hd (hA.dom_full _)]
  rfl

lemma len_LT {d} (hd : 0 ≤ d) :
    ω.len (F.LT p w d).full = d * (F.fam.ρ * max w 0) := by
  rw [LT, len_red ω hd (h.rf.bundle_T _), h.rf.rank_T]

lemma len_LS {d} (hd : 0 ≤ d) (B) :
    ω.len (F.LS p w d B).full = d * (F.fam.ρ * B.mass) := by
  rw [LS, len_red ω hd (h.rf.bundle_S ..), h.rf.rank_S]

lemma len_specKer [KernelTheory] {d} (hd : 0 ≤ d) (P) :
    ω.len (F.specKer p w d P) = d * len (F.ker w P) :=
  ω.len_spec hd ((W.extended _).dom ((KernelTheory.law h).host_ker ..))

lemma len_locSlotKer [KernelTheory] {d} (hd : 0 ≤ d) (B P) :
    ω.len (RadcomProviders2.PhaseRF.locSlotKer F p.val d B w P) = d * len (F.slotKer B w P) :=
  ω.len_spec hd ((W.extended _).dom ((KernelTheory.law h).host_slotKer ..))

lemma gap_specKer_le [KernelTheory] {d} (hd : 0 ≤ d)
    {X} (hX : X ≤ (F.LT p w d).full)
    {B : Box} (hw : B.mass ≤ w) {P : Profile G} (hP : P ≤ B.profile) :
    ω.len.gap X (F.specKer p w d P) ≤
      ω.len.gap ((F.eva p w d B).map X) (RadcomProviders2.PhaseRF.locSlotKer F p.val d B w P) +
        F.shortfall p ω w d B := by
  have k := (KernelTheory.law h).loc p.property hd
  apply ω.len.surcharge (h.eva_on p w d B) (F.localLT w ω hd) (h.specKer_le w hd P)
    ((F.localLS w ω hd B).of_le (k.le ..)) (k.eval ..) _ hX
  rw [h.len_LT ω w hd, h.len_specKer ω w hd, h.len_LS ω w hd,
    h.len_locSlotKer ω w hd, (KernelTheory.law h).len_ker_of_le_box hP hw, (KernelTheory.law h).len_slotKer,
    max_eq_left (B.mass_nonneg.trans hw), inf_eq_left.mpr hP]
  ring

end Valid

/-- Local leak in two-band kernel interpolation. -/
def twoGap (D d : ℝ) (P Q P' Q' : Profile G) :=
  ω.len.gap
    ((F.dropT p w D d).map (F.specKer p w D P ⊓ F.specKer p w D Q))
    (F.specKer p w d P' ⊓ F.specKer p w d Q')

variable {F p} in
lemma Valid.twoGap_nonneg [KernelTheory] (h : F.Valid) {D} (hD : 0 ≤ D) (d P Q P' Q') :
    0 ≤ F.twoGap p ω w D d P Q P' Q' :=
  ω.len.gap_nonneg ((h.local_specKer w ω hD P).inf_left.map _) _

namespace Seeded

variable [KernelTheory] [LocalTheory]
variable {F p} {R : Rotation (W.evalBase S) G} (h : F.Seeded R)
variable {D d : ℝ} {U : Set (Z G)}

include h

private lemma lift_pair {M A B C E : Box} {k l m n : ℤ}
    (fa : Fit p.val M D A D k) (fb : Fit p.val M D B D l)
    (fc : Fit p.val M D C d m) (fe : Fit p.val M D E d n)
    (wc : C.mass ≤ w) (we : E.mass ≤ w)
    (hU : MeasurableSet U)
    (hpair : RadcomMegaC04C06.crossKer F.fam p w M D A D ⊓ RadcomMegaC04C06.crossKer F.fam p w M D B D ≤
      RadcomMegaC04C06.crossKer F.fam p w M D C d ⊓ RadcomMegaC04C06.crossKer F.fam p w M D E d) :
    F.twoGap p ω w D d
        (A.profile.piece (back (R.α (Sigma.mk p ω)) k U))
        (B.profile.piece (back (R.α (Sigma.mk p ω)) l U))
        (C.profile.piece (back (R.α (Sigma.mk p ω)) m U))
        (E.profile.piece (back (R.α (Sigma.mk p ω)) n U)) ≤
      F.shortfall p ω w d C + F.shortfall p ω w d E := by
  let X := F.specKer p w D (A.profile.piece (back (R.α (Sigma.mk p ω)) k U)) ⊓
    F.specKer p w D (B.profile.piece (back (R.α (Sigma.mk p ω)) l U))
  let Y := (F.eva p w D M).map X
  have ly : ω.len.Local Y := h.toValid.local_eva w ω fa.nonneg M X
  have gy : ω.len.gap Y ((F.loc p D M w U).comap
      (RadcomMegaC04C06.crossKer F.fam p w M D A D ⊓ RadcomMegaC04C06.crossKer F.fam p w M D B D)) ≤ 0 := by
    rw [Arr.comap_inf]
    refine (ω.len.gap_to_inf ly ..).trans ?_
    unfold Y X
    rw [h.feed w ω fa hU le_rfl inf_le_left, h.feed w ω fb hU le_rfl inf_le_right, zero_add]

  have hx : (F.dropT p w D d).map X ≤ (F.LT p w d).full := by
    simpa only [(F.dropT_on p w fc.nonneg fc.le).2] using (F.dropT p w D d).map_le_full X
  have key (G : Box) (i) (f : Fit p.val M D G d i) (wg : G.mass ≤ w)
      (out : RadcomMegaC04C06.crossKer F.fam p w M D A D ⊓ RadcomMegaC04C06.crossKer F.fam p w M D B D ≤
        RadcomMegaC04C06.crossKer F.fam p w M D G d) :
      ω.len.gap ((F.dropT p w D d).map X)
        (F.specKer p w d (G.profile.piece (back (R.α (Sigma.mk p ω)) i U))) ≤ F.shortfall p ω w d G := by
    refine (h.toValid.gap_specKer_le ω w f.nonneg hx wg (Profile.piece_le _)).trans ?_
    rw [← h.gap_ray_eva w ω f hU X, add_le_iff_nonpos_left]
    exact (ω.len.gap_anti_right ly ((F.loc p D M w U).comap_mono out)).trans gy
  exact (ω.len.gap_to_inf ((F.localLT w ω fc.nonneg).of_le hx) ..).trans
    (add_le_add (key C _ fc wc (hpair.trans inf_le_left))
      (key E _ fe we (hpair.trans inf_le_right)))

end Seeded

/-- High piece of a box. -/
def slice (I : Band) (U : Set (Z G)) (b : ℝ) : Profile G :=
  (I.box b).profile.piece U

omit [EvalTheory] in
lemma slice_rt_eq (I : Band) {U : Set (Z G)} (hU : MeasurableSet U) (b : ℝ) (x : Z G) :
    (slice I U b).rt x⁻¹ =
      ((I.translate (-x.t)).box b).profile.piece (back x 1 U) := by
  have e := piece_back_rt ((I.translate (-x.t)).box b) x 1 hU
  have he : ((I.translate (-x.t)).box b).translate x.t = I.box b :=
    Box.ext (by simp [Band.translate_translate]) rfl
  rw [zpow_one, he] at e
  rw [slice, ← e, Profile.rt_inv_cancel]

omit [EvalTheory] in
lemma slice_eq_step (I : Band) {U : Set (Z G)} (hU : MeasurableSet U) (hI : U ⊆ I.strip)
    (b : ℝ) :
    slice I U b = Profile.step U b := by
  apply Profile.ext
  intro z
  rw [Profile.step_apply hU (I.isBounded_strip.subset hI), slice, Profile.piece_apply _ hU]
  by_cases hz : z ∈ U
  · simp [hz, Box.profile_apply, hI hz, max_comm]
  · simp [hz]

namespace Seeded

variable [KernelTheory] [LocalTheory] [W.TorComplete] [SlotTheory]
variable {F p} {R : Rotation (W.evalBase S) G} (h : F.Seeded R)

include h

/-- Hermite interpolation with masks. -/
lemma hermite (I : Band) {U : Set (Z G)} (hU : MeasurableSet U)
    {a t r B b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hB : b ≤ B) (hD : I.nuHi * (a + t) ≤ B)
    (hd : r + b / I.nuLo ≤ a + t)
    (hw : (I.box r).mass ≤ w) :
    F.twoGap p ω w (B * (pWeight p.val)) (b * (pWeight p.val))
        (slice I U a) ((slice I U t).rt (R.α (Sigma.mk p ω))⁻¹)
        (slice I U r) ((slice I U r).rt (R.α (Sigma.mk p ω))⁻¹) ≤
      F.shortfall p ω w (b * (pWeight p.val)) (I.box r) +
        F.shortfall p ω w (b * (pWeight p.val)) ((I.box r).translate (-(logPrime p))) := by
  let L := logPrime p
  let J := I.translate (-L)
  have ji : J.translate L = I := by simp [J, Band.translate_translate]
  have hp := (pWeight_pos p.val).le
  have nn := mul_nonneg hb hp
  have le := mul_le_mul_of_nonneg_right hB hp
  have NN := nn.trans le
  obtain ⟨s, f, g⟩ := ((Fit.eventually p I NN 0 (I.box (t + a)) (by simp)).and
    (Fit.eventually p I NN 1 (J.box (t + a)) (by simpa using ji.le))).exists

  have Hd : b ≤ (t + a - r) * I.nuLo :=
    (div_le_iff₀ I.nuLo_pos).mp (by linarith only [hd])
  have rta : r ≤ t + a := by
    linarith only [hd, div_nonneg hb I.nuLo_pos.le]
  have hw' : (J.box r).mass ≤ w :=
    (box_mass_translate (I.box r) (-L)).trans_le hw
  have tα : ((R.α (Sigma.mk p ω))).t = L := rfl
  rw [slice_rt_eq I hU, slice_rt_eq I hU, tα]
  have H := h.lift_pair ω w (f.thinner (le_add_of_nonneg_left ht) NN le_rfl)
    (g.thinner (le_add_of_nonneg_right ha) NN le_rfl)
    (f.thinner rta nn le) (g.thinner rta nn le) hw hw' hU
  rw [back_zero] at H
  apply H
  rw [inf_comm, inf_comm _ (RadcomMegaC04C06.crossKer F.fam _ _ _ _ (J.box r) _)]
  refine SlotTheory.pairOverlap h.rf p.property w ji.symm ht ha ?_ g.cross f.cross hr nn ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_right hD hp)
    simp only [J, L, band_nuHi_translate, Real.exp_neg, exp_logPrime, pWeight]
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_right Hd hp)
    simp only [J, L, Band.nuLo_translate, Real.exp_neg, exp_logPrime, pWeight]
    exact le_of_eq (by ring)

end Seeded

namespace Prefull
variable [KernelTheory] {F p} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)

include h

lemma gap_specKer {d} (hd : 0 ≤ d) (P Q : Profile G) :
    ω.len.gap (F.specKer p w d P) (F.specKer p w d Q) ≤
      d * (F.fam.ρ * dist P Q) := by
  have A := (W.extended p.val).dom ((KernelTheory.law h.toValid).host_ker w P)
  have B := (W.extended p.val).dom ((KernelTheory.law h.toValid).host_ker w Q)
  rw [LocLen.gap]
  refine (sub_le_sub le_rfl (ω.len.mono (h.toValid.local_specKer w ω hd P).inf_left
    (A.spec_inf_le hd B))).trans ?_
  rw [h.toValid.len_specKer ω w hd, ω.len_spec hd (A.inf B), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hd
  have := (KernelTheory.law h.toValid).dist_ker_le w P Q
  rw [show F.intensity = _ from h.haar, Intensity.δ_haar] at this
  exact (gap_le_d1 ..).trans this

lemma twoGap_le {D d} (hD : 0 ≤ D) (hd : 0 ≤ d) (P Q P' Q' U U' : Profile G) :
    F.twoGap p ω w D d P Q P' Q' ≤
      D * (F.fam.ρ * dist Q U) +
      (F.twoGap p ω w D d P U P' U' + d * (F.fam.ρ * dist Q' U')) := by
  let X V := F.specKer p w D P ⊓ F.specKer p w D V
  let Y V := F.specKer p w d P' ⊓ F.specKer p w d V
  have hx V : ω.len.Local (X V) := (h.toValid.local_specKer w ω hD P).inf_left
  have hy : ω.len.Local (Y U') := (h.toValid.local_specKer w ω hd P').inf_left
  refine (ω.len.gap_triangle ((hx Q).map _) ((hx U).map (F.dropT p w D d)) (Y Q')).trans
    (add_le_add ((ω.len.gap_map_le _ (hx Q) _).trans ?_) ?_)
  · exact (ω.len.gap_inf_left_le (h.toValid.local_specKer w ω hD Q) ..).trans
      (h.gap_specKer ω w hD Q U)
  · rw [dist_comm Q']
    exact (ω.len.gap_triangle ((hx U).map _) hy _).trans (add_le_add le_rfl
      ((ω.len.gap_inf_left_le (h.toValid.local_specKer w ω hd U') ..).trans
        (h.gap_specKer ω w hd U' Q')))

end Prefull

variable {F p}

lemma Valid.twoGap_zero [KernelTheory] (h : F.Valid) {D} (hD : 0 ≤ D)
    (hw : w ≤ 0) (d P Q P' Q') :
    F.twoGap p ω w D d P Q P' Q' = 0 := by
  apply le_antisymm _ (h.twoGap_nonneg ω w hD ..)
  have hx := h.local_specKer w ω hD P
  refine (ω.len.gap_le (hx.inf_left.map _) _).trans ((ω.len.map_le _ hx.inf_left).trans
    ((ω.len.mono (F.localLT w ω hD)
      (inf_le_left.trans (h.specKer_le w hD P))).trans ?_))
  rw [h.len_LT ω w hD, max_eq_right hw, mul_zero, mul_zero]

end SeedC07.PhaseRF

open MeasureTheory Filter Topology Sheet SeedC03.HeckeWeil.AR

namespace SeedC07.Rotation

variable {B : EvalBase} {G : QGroup} {R : Rotation B G}

lemma Haar.mass_band (h : R.Haar) (a b : ℝ) :
    ∃ C, ∀ᶠ n in atTop,
      ∑ p ∈ B.bandPrimes n a b, pWeight p ≤ C := by
  let K : Set (Z G) := Z.t ⁻¹' Set.Icc a b
  have hK : IsCompact K := Z.isProperMap_t.isCompact_preimage isCompact_Icc
  obtain ⟨c, hc, hfin⟩ := exists_between (hK.measure_lt_top (μ := kappa G))
  refine ⟨c.toReal, ?_⟩
  filter_upwards [VagueTendsto.compact_upper h hK hc] with n hn
  rw [window, Measure.map_apply (R.measurable_θ _) hK.measurableSet] at hn
  change B.β (B.band n a b) < c at hn
  rw [B.β_band, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (pWeight_pos _).le)] at hn
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hn.le

lemma Germ.tendsto_zero_of_log_bound (g : Germ R) (h : R.Haar)
    {obs : B.Site → ℝ} (hn : ∀ x, 0 ≤ obs x)
    (hi : ∀ p, Integrable (fun ω => obs ⟨p, ω⟩) (B.μ p))
    {K : ℝ} (hb : ∀ p, ∫ ω, obs ⟨p, ω⟩ ∂B.μ p ≤ K / logPrime p) :
    Tendsto (fun i => obs i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_lt g.z.t
  obtain ⟨b, hb'⟩ := exists_gt g.z.t
  obtain ⟨C, hC⟩ := h.mass_band a b
  have hband n : IntegrableOn obs (B.band n a b) B.β :=
    B.integrableOn_band fun p _ => hi p
  refine Germ.tendsto_zero g (obs := fun _ => obs) (a := a) (b := b) ⟨ha, hb'⟩ (.of_forall hband) ?_
  simp only [abs_of_nonneg (hn _)]
  refine Tendsto.mono_left ?_ g.U_le
  have t : Tendsto (fun n => C * (|K| / (n+a))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ a tendsto_id) (a := |K|)).const_mul C
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg hn) ?_ t
  filter_upwards [hC, eventually_gt_atTop (-a)] with n hn' hn''
  have hp : 0 < n+a := by linarith only [hn'']
  rw [B.integral_band (hband n)]

  apply le_trans _ (mul_le_mul_of_nonneg_right hn' (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hmem => mul_le_mul_of_nonneg_left ((hb p).trans ?_) (pWeight_pos _).le
  have hl := ((B.mem_bandPrimes).mp hmem).1
  gcongr
  · exact le_abs_self K
  · linarith only [hl]

end SeedC07.Rotation

namespace SeedC07.PhaseRF

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G}

lemma integrable_len (p : S) (X : W.C.Cut) :
    Integrable (fun ω => ω.len X) (W.place p.val).law :=
  ((W.place p.val).continuous_len X).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_shortfall (p : S) (w d : ℝ) (B : Box) :
    Integrable (fun ω => F.shortfall p ω w d B) ((W.evalBase S).μ p) :=
  (integrable_len p _).sub (integrable_len p _)

namespace Valid

variable [SlotTheory] (h : F.Valid)
include h

lemma integral_shortfall (p : S) {w : ℝ} {B : Box} (hw : B.mass ≤ w)
    {d} (hd : 0 ≤ d) :
    ∫ ω, F.shortfall p ω w d B ∂(W.evalBase S).μ p =
      (W.place p.val).defect d (F.fam.eval B w) := by
  have he : len (W.η.arr (F.fam.eval B w)) = F.fam.ρ * B.mass := by
    change len (W.η.arr _).im = _
    rw [((SlotTheory.maxEval h.rf).eval_epi hw).im, W.η.tgt_arr, (h.rf.valid.eval ..).2]
    exact h.rf.rank_S ..
  let v := W.place p.val
  have hl := v.local_red hd (F.fam.S B w)
  have hi : (F.eva p w d B).im ≤ (v.red d (F.fam.S B w)).full :=
    ((F.eva p w d B).im_le_full.trans (by rw [(h.eva_on ..).2]))
  simp only [shortfall, h.len_LS _ _ hd]
  change ∫ ω : v.Ev, _ ∂v.law = v.defect _ _
  rw [integral_sub (integrable_const _) (integrable_len p _), integral_const,
    probReal_univ, one_smul, v.integral_len hl hi, Coh.Place.defect, he,
    show v.weight = _ from W.place_weight _, div_one, one_mul]

variable {R : Rotation (W.evalBase S) G}

/-- Fixed box: shortfall vanishes on the scaled germ. -/
lemma tendsto_shortfall (g : Germ R) {w : ℝ} {B : Box} (hw : B.mass ≤ w)
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun i => F.shortfall i.2.1 i.2.2 w (b * pWeight i.2.1.val) B /
      pWeight i.2.1.val) g.u.toFilter (𝓝 0) := by
  apply Rotation.Germ.tendsto_zero_fixed g (obs := fun x =>
    F.shortfall x.1 x.2 w (b * pWeight x.1.val) B / pWeight x.1.val)
  apply (W.evalBase S).integrable
  · intro p
    exact (integrable_shortfall (F := F) p w (b * pWeight p.val) B).div_const (pWeight p.val)
  refine summable_of_sum_le (c := W.loss (F.fam.eval B w))
    (fun p => mul_nonneg (pWeight_pos _).le (integral_nonneg fun _ => norm_nonneg _)) fun s => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    (Coh.sum_defect_le s (fun p => W.place p.val) (fun p => b * pWeight p.val)
      (fun _ _ _ _ hn => W.coprime (fun e => hn (Subtype.ext (Option.some.inj e))))
      (fun _ _ => mul_nonneg hb (pWeight_pos _).le)
      (h.rf.valid.eval ..).2 (h.rf.bundle_S ..))
  intro p _
  have hd := mul_nonneg hb (pWeight_pos p.val).le
  simp only [Real.norm_of_nonneg (div_nonneg (h.shortfall_nonneg _ _ hd B) (pWeight_pos p.val).le)]
  rw [integral_div, mul_div_cancel₀ _ (pWeight_pos _).ne', h.integral_shortfall p hw hd]

/-- Translated-down box: even a crude loss bound suffices. -/
lemma tendsto_shortfall_low (g : Germ R) (hR : R.Haar)
    {w : ℝ} {B : Box} (hw : B.mass ≤ w) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun i => F.shortfall i.2.1 i.2.2 w (b * pWeight i.2.1.val)
      (B.translate (-logPrime i.2.1.val)) / pWeight i.2.1.val) g.u.toFilter (𝓝 0) := by
  obtain ⟨K, hK⟩ := h.rf.bound
  apply Rotation.Germ.tendsto_zero_of_log_bound g hR
    (obs := fun x => F.shortfall x.1 x.2 w (b * pWeight x.1.val)
      (B.translate (-logPrime x.1.val)) / pWeight x.1.val)
    (K := F.fam.ρ * B.vol * (w + K * B.allowance))
  · intro x
    exact div_nonneg (h.shortfall_nonneg _ _ (mul_nonneg hb (pWeight_pos _).le) _) (pWeight_pos _).le
  · intro p
    exact (integrable_shortfall (F := F) p w (b * pWeight p.val)
      (B.translate (-logPrime p.val))).div_const (pWeight p.val)
  · intro p
    have hd := mul_nonneg hb (pWeight_pos p.val).le
    have hw' := (box_mass_translate B (-logPrime p.val)).trans_le hw
    dsimp only
    rw [integral_div, h.integral_shortfall p hw' hd]
    apply (div_le_iff₀ (pWeight_pos _)).mpr
    apply le_trans ((W.place p.val).defect_le_loss hd (h.rf.valid.eval ..).2 (h.rf.bundle_S ..))

    have ev := h.rf.valid.eval (B.translate (-logPrime p.val)) w
    have hker := (h.rf.tape.neutral w).le
      (ClosureStCosetService.LocalAux.bundle_reg_ker (h.rf.tape.bundle w) ev.src)
    rw [W.loss_of_eta_epi ev ((SlotTheory.maxEval h.rf).eval_epi hw'),
      (h.rf.tape.neutral w).eq, sub_zero]
    apply le_trans (add_le_of_nonpos_left hker)
    apply le_trans (hK ..)
    rw [box_vol_translate, Real.exp_neg, exp_logPrime, Box.allowance_translate,
      pWeight, ← mul_div_assoc _ (logPrime _), div_mul_cancel₀ _ (logPrime_pos _).ne']
    exact le_of_eq (by ring)

end Valid

/-! ## Fusion -/

namespace Prefull

variable {R : Rotation (W.evalBase S) G}

lemma fusion_iff (g : Germ R) (w : ℝ) (P Q D : Profile G) (B b : ℝ) :
    (phaseKernel F w).Fusion (rotor R) g P Q D B b ↔
      Tendsto (fun i => F.twoGap i.2.1 i.2.2 w
          (B * pWeight i.2.1.val) (b * pWeight i.2.1.val)
          P (Q.rt (g.z⁻¹ * Z.tau (-i.1))) D (D.rt (g.z⁻¹ * Z.tau (-i.1))) /
          pWeight i.2.1.val)
        g.u.toFilter (𝓝 0) :=
  .rfl

lemma tendsto_shift_dist (g : Germ R) (Q : Profile G) :
    Tendsto (fun i => dist (Q.rt (g.z⁻¹ * Z.tau (-i.1))) (Q.rt (R.α i.2)⁻¹))
      g.u.toFilter (𝓝 0) := by
  have hc : Continuous (fun z => Q.rt z⁻¹) := Profile.continuous_rt continuous_const
    continuous_id'.inv
  have ht := (tendsto_const_nhds (x := Q.rt g.z⁻¹)).dist ((hc.tendsto g.z).comp g.tendsto)
  rw [dist_self] at ht
  refine ht.congr fun i => ?_
  have e : (R.α i.2)⁻¹ = (R.θ i.1 i.2)⁻¹ * Z.tau (-i.1) := by
    apply ClosureStCosetService.CosetTopo.z_ext
    · change -logPrime i.2.1 = -(logPrime i.2.1 - i.1) + -i.1
      ring
    · change (R.h i.2.1 i.2.2)⁻¹ = (R.h i.2.1 i.2.2)⁻¹ * (1 : G)
      exact (mul_one _).symm
  rw [e, ← Profile.rt_rt, ← Profile.rt_rt, Profile.dist_rt]
  rfl

variable [KernelTheory] (h : F.Prefull R)
include h

lemma fusion_of_nonpos (g : Germ R) (w : ℝ) (hw : w ≤ 0)
    (P Q D : Profile G) {B} (hB : 0 ≤ B) (b) :
    (phaseKernel F w).Fusion (rotor R) g P Q D B b := by
  rw [fusion_iff]
  refine tendsto_const_nhds.congr fun i => ?_
  rw [h.toValid.twoGap_zero _ _ (mul_nonneg hB (pWeight_pos _).le) hw, zero_div]

variable [LocalTheory] [W.TorComplete] [SlotTheory]

lemma fusion (g : Germ R) (w : ℝ) (I : Band) {U : Set (Z G)} (hU : MeasurableSet U)
    {a t r B b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hB : b ≤ B) (hD : I.nuHi * (a + t) ≤ B)
    (hd : r + b / I.nuLo ≤ a + t)
    (hw : (I.box r).mass ≤ w) :
    (phaseKernel F w).Fusion (rotor R) g (slice I U a) (slice I U t) (slice I U r) B b := by
  rw [fusion_iff]
  have hi := h.toValid.tendsto_shortfall g hw hb
  have lo := h.toValid.tendsto_shortfall_low g h.rotation_haar hw hb
  have e1 := ((tendsto_shift_dist g (slice I U t)).const_mul F.fam.ρ).const_mul B
  have e2 := ((tendsto_shift_dist g (slice I U r)).const_mul F.fam.ρ).const_mul b
  have tnd := e1.add ((hi.add lo).add e2)
  simp only [mul_zero, add_zero] at tnd
  refine squeeze_zero ?_ ?_ tnd

  · intro i
    exact div_nonneg (h.toValid.twoGap_nonneg _ _
      (mul_nonneg (hb.trans hB) (pWeight_pos _).le) ..) (pWeight_pos _).le
  · rintro ⟨n, p, ω⟩
    dsimp only
    have hp := pWeight_pos p.val
    rw [div_le_iff₀ hp, add_mul, add_mul, ← add_div, div_mul_cancel₀ _ hp.ne',
      mul_right_comm B _ (pWeight p.val), mul_right_comm b _ (pWeight p.val)]
    exact (h.twoGap_le ω w (mul_nonneg (hb.trans hB) hp.le)
      (mul_nonneg hb hp.le) _ _ _ _ _ _).trans (add_le_add le_rfl (add_le_add
        (h.toSeeded.hermite ω w I hU ha ht hr hb hB hD hd hw) le_rfl))

lemma interpolation (w : ℝ) : (phaseKernel F w).Interpolation (rotor R) := by
  intro g M hM
  rcases le_or_gt w 0 with hw | hw
  · refine ⟨1, zero_lt_one, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hB _ _
    exact h.fusion_of_nonpos g w hw _ _ _ (hb.le.trans hB) _
  refine ⟨min 0.54 (w / M), by positivity, ?_⟩
  intro l u hlu hlen U hU hs a t r B b ha ht hr hb hB hD hd
  let I : Band := ⟨l, u, hlu, hlen.le.trans (min_le_left ..)⟩
  have hi : U ⊆ I.strip := fun _ hz => hs _ hz
  rw [← slice_eq_step I hU hi, ← slice_eq_step I hU hi, ← slice_eq_step I hU hi]
  apply h.fusion g w I hU ha.1 ht.1 hr.1 hb.le hB hD hd
  rw [Box.mass, I.h_box_of_nonneg hr.1]
  exact (mul_le_mul_of_nonneg_right hr.2 I.ell_pos.le).trans
    ((le_div_iff₀' hM).mp (hlen.le.trans (min_le_right ..)))

lemma supply [UpgradeService] (w : ℝ) : (phaseKernel F w).Input (rotor R) where
  neutral := h.rf.tape.neutral w
  width_nonneg := le_max_right ..
  ρ_pos := h.ρ_pos
  rank := h.rf.rank_T w
  visible := (UpgradeService.law h).visible w
  ker_sup := (KernelTheory.law h.toValid).ker_sup w
  len_ker P := by
    change len (F.ker w P) = F.fam.ρ * max (max w 0 - P.mass) 0
    rw [h.interpolates, ← max_sub_sub_right, max_assoc,
      max_eq_right (sub_nonpos.mpr P.mass_nonneg)]
  interpolation := h.interpolation w
  cheap := (UpgradeService.law h).low w
  dense := (UpgradeService.law h).dense.mono (show {P | F.Test P} ⊆
      {P | P.Lsc ∧ W.Reg (F.fam.T w) (F.ker w P)} from fun P (hP : F.Test P) =>
    ⟨hP.lsc, (KernelTheory.law h.toValid).reg_ker hP.regular _⟩)
  focus hw z ε hε := by
    have pos : 0 < w := (lt_max_iff.mp hw).resolve_right (lt_irrefl 0)
    obtain ⟨P, hP, thin, plus, bd⟩ := (UpgradeService.law h).focus pos z hε
    have hr := (KernelTheory.law h.toValid).reg_ker hP.regular w
    refine ⟨P, hP.lsc, thin, plus, hr, ?_⟩
    rw [(KernelTheory.law h.toValid).h_eq hr, EReal.coe_le_coe_iff, div_le_iff₀' h.ρ_pos] at bd
    simp only [phaseKernel, max_eq_left pos.le]
    exact bd

end Prefull

end SeedC07.PhaseRF

end Conjectures.Bsd
end

open Conjectures.Bsd

theorem Conjectures.Bsd.ClosureC07InputThm : (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.RadcomMegaC07C08.InputThm) := by
  intro ev
  letI : RadcomMegaC04C06.SlotTheory := ClosureC04SlotTheory
  letI : RadcomProviders2.PhaseRF.KernelTheory := ClosureC07KernelTheory
  letI : RadcomProviders1.PhaseRF.LocalTheory := ClosureC07LocalTheory
  letI : RadcomProviders2.PhaseRF.PrSlotTheory := ClosureC07PrslotTheory
  letI : RadcomMegaC04C06.CheapService := ClosureStCheapService
  letI : RadcomMegaC04C06.UpgradeService := ClosureStUpgradeService
  constructor
  intro W _ _ S G F R h w
  exact h.supply w
