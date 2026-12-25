import Conjectures.Bsd.ClosureStFinishService.PrSlotProof
import Conjectures.Bsd.ClosureStFinishService.RotationSigma
import Conjectures.Bsd.ClosureStFinishService.CosetApprox

/-
CheapService proof: crossing bound, eval defect, window loss, cross vanish,
and cheap enlargement.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
ST/{EvalDefect,WindowLoss,CrossVanish,Low,Cheap,CheapProof}, ST/Coset/PhaseTape.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.ClosureStFinishService.CosetTopo
open Conjectures.Bsd.ClosureStFinishService.KernelBase
open Conjectures.Bsd.ClosureStFinishService.SlotAux
open Conjectures.Bsd.ClosureStFinishService.Sigma
open Conjectures.Bsd.ClosureStFinishService.CosetApprox

/-! ### Local LocLen and Coh.Place helpers -/

private lemma local_red' {W : Coh} [W.Strict] (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    v.Local (v.red h A) :=
  ⟨h, killed_red v hp A⟩

private lemma gap_nonneg' {C : Sheet} (ℓ : C.LocLen) {U : C.Cut} (hu : ℓ.Local U) (V : C.Cut) :
    0 ≤ ℓ.gap U V :=
  sub_nonneg.mpr (ℓ.mono hu inf_le_left)

private lemma gap_of_ge' {C : Sheet} (ℓ : C.LocLen) {U V : C.Cut} (h : V ≤ U) :
    ℓ.gap U V = ℓ U - ℓ V := by
  change ℓ U - ℓ (U ⊓ V) = ℓ U - ℓ V
  rw [inf_eq_right.mpr h]

private lemma gap_anti_right' {C : Sheet} (ℓ : C.LocLen) {U V W : C.Cut}
    (hu : ℓ.Local U) (h : V ≤ W) : ℓ.gap U W ≤ ℓ.gap U V :=
  sub_le_sub_left (ℓ.mono (hu.of_le inf_le_left) (inf_le_inf le_rfl h)) _

private lemma gap_eq_sup' {C : Sheet} (ℓ : C.LocLen) {U V : C.Cut}
    (hu : ℓ.Local U) (hv : ℓ.Local V) : ℓ.gap U V = ℓ (U ⊔ V) - ℓ V := by
  have hval := ℓ.val hu hv
  change ℓ U - ℓ (U ⊓ V) = ℓ (U ⊔ V) - ℓ V
  linarith

private lemma gap_map' {C : Sheet} [C.Ab] (ℓ : C.LocLen) (f : C.Arr) {U : C.Cut}
    (hu : ℓ.Local U) (hu' : U ≤ f.src.full) (V : C.Cut) :
    ℓ.gap (f.map U) V = ℓ.gap U (f.comap V) := by
  have h2 : f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
    refine le_antisymm (le_inf (f.map_mono inf_le_left)
      ((f.map_mono inf_le_right).trans ((Arr.map_comap f V).trans_le inf_le_right))) ?_
    intro y ⟨hy1, hy2⟩
    obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy1
    exact Arr.mem_map_of_mem f ⟨hx, Arr.mem_comap.mpr ⟨hu' hx, hy2⟩⟩
  have hinf : (U ⊓ f.comap V) ⊓ f.ker = U ⊓ f.ker :=
    le_antisymm (inf_le_inf_right _ inf_le_left)
      (le_inf (le_inf inf_le_left (inf_le_right.trans (f.ker_le_comap V))) inf_le_right)
  have h1 := ℓ.map f hu hu'
  have h3 := ℓ.map f (hu.of_le inf_le_left) (inf_le_left.trans hu' : U ⊓ f.comap V ≤ f.src.full)
  rw [h2, hinf] at h3
  change ℓ (f.map U) - ℓ (f.map U ⊓ V) = ℓ U - ℓ (U ⊓ f.comap V)
  linarith

private lemma gap_map_le' {C : Sheet} [C.Ab] (ℓ : C.LocLen) (f : C.Arr) {U V : C.Cut}
    (hu : ℓ.Local U) (hu' : U ≤ f.src.full) (hv' : V ≤ f.src.full) :
    ℓ.gap (f.map U) (f.map V) ≤ ℓ.gap U V := by
  rw [gap_map' ℓ f hu hu']
  exact gap_anti_right' ℓ hu ((arr_map_le_iff_le_comap f hv').mp le_rfl)

/-! ### CheapService interface (mirroring ST/Services.lean) -/

class CheapService [EvalTheory] : Prop where
  cheap {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) {w : ℝ} (hw : 0 < w) :
    rotCheap R U w (fun P => len (F.ker w P) / F.fam.ρ)
  negativeSep {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {w : ℝ} (hw : 0 < w) :
    NegativeSep w (F.h w)

/-! ### TapeLaws bridge (ST/Coset/PhaseTape) -/

theorem valid_tapeLaws [KernelTheory] {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    {F : PhaseRF W P G} (h : F.Valid) {w : ℝ} (hw : 0 < w) :
    TapeLaws w F.fam.ρ F.intensity (F.ker w) :=
  let hk := KernelTheory.law h
  { width_pos := hw
    ρ_pos := h.ρ_pos
    bot := Cut.len_bot
    sup := hk.ker_sup w
    lip := hk.dist_ker_le w
    frame := fun hB hP => hk.len_ker_of_le_box hP hB.le
    separate := fun B d => hk.separating B d hw }

/-! ### EvalDefect, WindowLoss, CrossVanish -/

private theorem mask_gap {C : Sheet} [C.Ab] {A B : C.Ob} {f g c : C.Arr} {S T : C.Cut}
    (ℓ : C.LocLen) (hc : Arr.On c A B) (hf : Arr.On f A A) (hg : Arr.On g B B)
    (l : ℓ.Local B.full) (hs : S ≤ f.ker) (ht : g.ker ≤ T) :
    ℓ.gap (c.map S) T ≤ ℓ.arr (Arr.comp g c - Arr.comp c f) := by
  have cs : ℓ.Local (c.map S) := l.of_le (hc.tgt ▸ c.map_le_full S)
  refine (gap_anti_right' ℓ cs ht).trans ?_
  rw [← Arr.comap_bot g, ← gap_map' ℓ g cs (by rw [hg.src, ← hc.tgt]; exact c.map_le_full S),
      ← Arr.map_comp, show ℓ.gap ((Arr.comp g c).map S) ⊥ = ℓ ((Arr.comp g c).map S) from by
        change ℓ _ - ℓ (_ ⊓ ⊥) = ℓ _; rw [inf_bot_eq, ℓ.zero, sub_zero]]
  have hpar : (Arr.comp g c).Par (Arr.comp c f) :=
    ⟨by rw [Arr.src_comp, Arr.src_comp, hc.src, hf.src],
     by rw [Arr.tgt_comp, Arr.tgt_comp, hg.tgt, hc.tgt]⟩
  apply ℓ.mono (l.of_le (by
    have htgt : (Arr.comp g c - Arr.comp c f).tgt = B := by
      change (Arr.comp g c).tgt = B; rw [Arr.tgt_comp, hg.tgt]
    exact htgt ▸ (Arr.comp g c - Arr.comp c f).im_le_full))
  have hm : f.map S = ⊥ := le_bot_iff.mp ((arr_map_le_iff_le_comap f (hf.src.symm ▸ hs.trans (hf.src ▸ f.ker_le_full))).mpr (by rwa [Arr.comap_bot]))
  have hpar2 : (Arr.comp g c - Arr.comp c f).Par (Arr.comp c f) :=
    ⟨by change (Arr.comp g c).src = _; exact hpar.1,
     by change (Arr.comp g c).tgt = _; exact hpar.2⟩
  have heq : Arr.comp g c = (Arr.comp g c - Arr.comp c f) + Arr.comp c f := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.add_apply hpar2, Arr.sub_apply hpar, sub_add_cancel]
  conv_lhs => rw [heq]
  have hsub : ((Arr.comp g c - Arr.comp c f) + Arr.comp c f).map S ≤
      (Arr.comp g c - Arr.comp c f).map S ⊔ (Arr.comp c f).map S := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy
    rw [Arr.add_apply hpar2]
    exact cut_add_mem_sup (Arr.mem_map_of_mem _ hx) (Arr.mem_map_of_mem _ hx)
  refine hsub.trans ?_
  rw [Arr.map_comp, hm, Arr.map_bot, sup_bot_eq]
  exact (Arr.comp g c - Arr.comp c f).map_le_im S

private theorem window_le_loss [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    (R : Rotation (W.evalBase S) G) {A B : W.C.Ob} {e : W.C.Arr} (he : Arr.On e A B)
    {X Y : W.G.Cut} (x : W.Reg A X) (y : W.Reg B Y)
    (f : Profile G) (n : ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (van : ∀ p : S, ∀ ω : (W.place (some p.val)).Ev,
      let d := ν * pWeight p.val * f (R.θ n ⟨p, ω⟩)
      0 < d → ω.len.gap (((W.place (some p.val)).redArr d e).map ((W.place (some p.val)).spec d A X))
        ((W.place (some p.val)).spec d B Y) ≤ 0) :
    ν * (∫ z, f z ∂(R.window n)) * gap ((W.η.arr e).map X) Y ≤ cohCutLoss W e X Y := by
  have hi := f.integrable' (R.window n)
  rw [Rotation.window, integral_map (measurable_θ R n).aemeasurable hi.aestronglyMeasurable]
  have hs := hasSum_integral_β (W.evalBase S) ((preserve_window R n).integrable_comp_of_integrable hi)
  let D := fun p : S => ν * pWeight p.val * f.height
  have hνp : ∀ p : S, 0 ≤ ν * pWeight p.val := fun p => mul_nonneg hν (pWeight_pos p).le
  have hD : ∀ p : S, 0 ≤ D p := fun p => mul_nonneg (hνp p) f.height_nonneg
  refine le_of_tendsto' ((hs.mul_left ν).mul_right _) fun s => ?_
  refine le_trans ?_ (sum_cutDefect_le s (fun p => W.place (some p.val)) D
    (fun _ _ _ _ h => W.coprime (fun q => h (Subtype.ext (Option.some.inj q))))
    (fun p _ => hD p) he x y)
  refine Finset.sum_le_sum fun p _ => ?_
  let v := W.place (some p.val)
  let g := fun ω : v.Ev => ν * pWeight p.val * f (R.θ n ⟨p, ω⟩)
  have ig : Integrable g v.law := by
    have ip : Integrable (fun ω => f (R.θ n ⟨p, ω⟩)) ((W.evalBase S).μ p) :=
      Integrable.of_bound ((measurable_site_iff (W.evalBase S)).mp
        (f.measurable.comp (measurable_θ R n)) p).aestronglyMeasurable f.height
        (.of_forall fun ω => (Real.norm_of_nonneg (f.nonneg _)).trans_le (f.le_height _))
    exact ip.const_mul (ν * pWeight p.val)
  have hbd : ∀ ω, g ω ≤ D p := fun ω => mul_le_mul_of_nonneg_left (f.le_height _) (hνp p)
  have hdef : (∫ ω, g ω ∂v.law) * gap ((W.η.arr e).map X) Y ≤ placeCutDefect v (D p) e X Y / v.weight := by
    have z := dom_sup (v := v) (dom_map (v := v) ⟨x.toHost, Or.inr x⟩ y.bundle he) ⟨y.toHost, Or.inr y⟩
    have le := placeCutDefect_sup_le v (hD p) he ⟨x.toHost, Or.inr x⟩ ⟨y.toHost, Or.inr y⟩
    have hl := local_red' v (hD p) B
    rw [placeCutDefect_eq_sup v (hD p) he ⟨x.toHost, Or.inr x⟩ ⟨y.toHost, Or.inr y⟩, sub_div,
        ← v.integral_len hl (dom_spec_le z (hD p)), ← v.integral_len hl (le.trans (dom_spec_le z (hD p))),
        ← integral_mul_const]
    have ci : ∀ U, Integrable (fun ω : v.Ev => ω.len U) v.law := fun U =>
      (v.continuous_len U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (ci _) (ci _)]
    refine integral_mono (ig.mul_const _) ((ci _).sub (ci _)) fun ω => ?_
    dsimp only
    rw [← gap_of_ge' ω.len le]
    have lz := (ω.local_full hl).of_le (dom_spec_le z (hD p))
    rcases le_or_gt (g ω) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (gap_nonneg _ _)).trans (gap_nonneg' ω.len lz _)
    · have hsrc_down : (v.down (D p) (g ω) B).src = v.red (D p) B := down_src v (D p) (g ω) B
      refine le_trans ?_ (gap_map_le' ω.len (v.down (D p) (g ω) B) lz
        (hsrc_down.symm ▸ dom_spec_le z (hD p)) (hsrc_down.symm ▸ le.trans (dom_spec_le z (hD p))))
      have hdm : (v.down (D p) (g ω) B).map ((v.redArr (D p) e).map (v.spec (D p) A X)) =
          (v.redArr (g ω) e).map (v.spec (g ω) A X) := by
        have t := redArr_reduce v (g ω) (redArr_on v (h := D p) he)
        rw [redArr_redArr_of_le v h.le (hbd ω)] at t
        rw [← dom_down_spec ⟨x.toHost, Or.inr x⟩ h.le (hbd ω)]
        change ((v.down (D p) (g ω) B).map _) = _
        unfold Coh.Place.down; rw [← Arr.map_comp, ← t, Arr.map_comp]
      rw [dom_down_spec z h.le (hbd ω), arr_map_sup, hdm,
          dom_down_spec ⟨y.toHost, Or.inr y⟩ h.le (hbd ω),
          gap_of_ge' ω.len (placeCutDefect_sup_le v h.le he ⟨x.toHost, Or.inr x⟩ ⟨y.toHost, Or.inr y⟩),
          ω.len_spec h.le z, gap_eq_sup, mul_sub, sub_le_sub_iff_left,
          ← ω.len_spec h.le ⟨y.toHost, Or.inr y⟩]
      have hl' := ω.local_full (local_red' v h.le B)
      rw [← sub_nonpos, ← gap_eq_sup' ω.len
            (hl'.of_le (by rw [← he.tgt, ← tgt_redArr v (g ω) e]; exact (v.redArr (g ω) e).map_le_full _))
            (hl'.of_le (dom_spec_le ⟨y.toHost, Or.inr y⟩ h.le))]
      exact van p ω h
  dsimp only [g] at hdef
  rw [integral_const_mul, W.place_weight, div_one, mul_assoc ν] at hdef
  exact hdef

private theorem cross_vanish [EvalTheory] [KernelTheory] {W : Coh} [W.Here] {S : GoodSet}
    {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Seeded R) (n w : ℝ) {P Q f : Profile G} {B : Box}
    {U : Set G} (hU : MeasurableSet U) (hb : Q ≤ B.sector U)
    (thick : ∀ y, 0 < f y → ∀ z ∈ B.strip, z.g ∈ U → f y + B.h ≤ P (z * (Z.tau n)⁻¹ / y))
    (p : S) (ω : (W.place (some p.val)).Ev) :
    let d := B.nuLo * pWeight p.val * f (R.θ n ⟨p, ω⟩)
    0 < d → ω.len.gap (((W.place (some p.val)).redArr d (F.fam.eval B w)).map
      ((W.place (some p.val)).spec d (F.fam.T w) (F.ker w P))) (locSlotKer F p.val d B w Q) ≤ 0 := by
  intro d hd
  let t := logPrime p.val
  let a := R.α ⟨p, ω⟩
  let y := R.θ n ⟨p, ω⟩
  have hy : 0 < f y := pos_of_mul_pos_right hd (mul_nonneg B.nuLo_pos.le (pWeight_pos _).le)
  let A : Box := ⟨B.band.translate (-t), f y + B.h, add_nonneg hy.le B.h_nonneg⟩
  have shift : B.translate ((-1 : ℤ) * logPrime p.val) ≤ A := by
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; exact ⟨le_rfl, le_add_of_nonneg_left hy.le⟩
  have cross : Box.Cross p.val d A B := ⟨-1, shift, fun _ => by
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Band.nuLo_translate]
    rw [min_eq_right (mul_le_of_le_one_right B.nuLo_pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (SeedC04.logPrime_pos _).le))),
        Real.exp_neg, exp_logPrime]
    change B.nuLo * (t / _) * f y ≤ t * _ * (f y + B.h - B.h)
    rw [add_sub_cancel_right, div_eq_mul_inv]; exact le_of_eq (by ring)⟩
  let M : Set (Z G) := Z.g ⁻¹' U
  have hm := Z.measurable_g hU
  let N := (· * a) ⁻¹' M
  have hn : MeasurableSet N := hm.preimage (by fun_prop)
  have ha : A.profile.piece N ≤ P := fun z => by
    rw [Profile.piece_apply _ hn]
    by_cases hz : z ∈ N
    · rw [Set.indicator_of_mem hz]
      by_cases hz' : z ∈ A.strip
      · rw [A.profile_of_mem hz']
        have hzB := (band_mem_strip_translate B.band a⁻¹ (z := z)).mp hz'
        rw [inv_inv] at hzB
        have e : y = a * (Z.tau n)⁻¹ := z_ext (sub_eq_add_neg _ _)
          (by rw [z_g_mul, z_g_inv, z_tau_g, inv_one, mul_one]; rfl)
        have r := thick y hy _ hzB hz
        rw [mul_assoc, ← e, mul_div_cancel_right] at r; exact r
      · exact (A.profile_of_notMem hz').trans_le (P.nonneg z)
    · exact (Set.indicator_of_notMem hz _).trans_le (P.nonneg z)
  have hl := (KernelTheory.law h.toValid).loc p.property hd.le
  have left := (hl.eval A w P).trans (hl.anti A w ha)
  rw [hl.piece _ _ _ hn, hl.box, Arr.comap_bot] at left
  have right := hl.anti B w (show Q ≤ B.profile.piece M from hb)
  rw [hl.piece _ _ _ hm, hl.box, Arr.comap_bot] at right
  have c := weakRF_isCross h.rf p.property hd.le cross
  have m := h.transport.loc_cross p.property hd.le ω cross shift w hm
  rw [zpow_neg_one, inv_inv] at m
  rw [← c.eval w, Arr.map_comp]
  exact (mask_gap ω.len (c.on w)
    (specializable_spec (h.specializable p.property hd.le A w hn)).on'
    (specializable_spec (h.specializable p.property hd.le B w hm)).on'
    (ω.local_full (local_red' (W.place (some p.val)) hd.le _)) left right).trans_eq m

/-! ### Cheap enlargement (ST/{SepTheory,Low,Cheap,CheapProof}) -/

private def profBelow {G : QGroup} (P Q : Profile G) : Prop :=
  closure P.hypo ⊆ Q.hypo

private def Separates' {G : QGroup} (charge : Box → Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ B : Box, B.ell = ℓ →
        ∃ P : Profile G, P.Lsc ∧ B.sector F ≤ P ∧ P ≤ B.sector U ∧
          charge B P ≤ ↑(C * B.nuLo * B.h ^ 2 : ℝ)

private structure SepData {G : QGroup} (w : ℝ) (i : Intensity G) (reg : Profile G → Prop)
    (charge : Box → Profile G → EReal) (cost : Profile G → EReal) : Prop where
  w_pos : 0 < w
  separates : Separates' charge
  reg_zero : reg 0
  reg_sup : ∀ ⦃P Q⦄, reg P → reg Q → reg (P ⊔ Q)
  reg_of_charge_lt : ∀ ⦃B : Box⦄ ⦃P⦄, P ≤ B.profile → charge B P < ⊤ → reg P
  cost_zero : cost 0 = 0
  cost_sup : ∀ P Q, cost (P ⊔ Q) ≤ cost P + cost Q
  cost_le : ∀ ⦃B : Box⦄ ⦃P⦄, P ≤ B.profile → B.mass ≤ w →
    cost P ≤ charge B P + ↑(w * i.M P : ℝ)

private structure PatchData (G : QGroup) where
  I : Band
  F : Set G
  U : Set G
  compact : IsCompact F
  isOpen : IsOpen U
  sub : F ⊆ U
  nonempty : (interior F).Nonempty

private def PatchData.core {G : QGroup} (p : PatchData G) : Set (Z G) :=
  p.I.strip ∩ Z.g ⁻¹' interior p.F

private lemma PatchData.isOpen_core {G : QGroup} (p : PatchData G) : IsOpen p.core :=
  p.I.isOpen_strip.inter (isOpen_interior.preimage Z.continuous_g)

private def PatchData.area {G : QGroup} (p : PatchData G) : Set (Z G) :=
  p.I.strip ∩ Z.g ⁻¹' p.U

private def PatchData.Works {G : QGroup} (p : PatchData G) (charge : Box → Profile G → EReal) (C : ℝ) : Prop :=
  ∀ B : Box, B.ell = p.I.ell →
    ∃ P : Profile G, P.Lsc ∧ B.sector p.F ≤ P ∧ P ≤ B.sector p.U ∧
      charge B P ≤ ↑(C * B.nuLo * B.h ^ 2 : ℝ)

private lemma patch_sector_translate {G : QGroup} (B : Box) {F : Set G} (hF : MeasurableSet F) (n : ℝ) :
    (B.translate n).sector F = (B.sector F).rt (Z.tau n) := by
  classical
  apply Profile.ext; intro z
  simp only [Profile.rt_apply, Box.sector_apply _ hF, Set.indicator, mem_inter_iff, mem_preimage,
    Box.band_translate, Box.h_translate]
  have h : z ∈ (B.band.translate n).strip ↔ z * (Z.tau n)⁻¹ ∈ B.band.strip :=
    band_mem_strip_translate B.band (Z.tau n)
  rw [h]
  have hg : z.g = (z * (Z.tau n)⁻¹).g := by rw [z_g_mul, z_g_inv, z_tau_g, inv_one, mul_one]
  rw [hg]

private lemma small_patch' {G : QGroup} {charge : Box → Profile G → EReal}
    (hs : Separates' charge) {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z)
    {ok : ℝ → Prop} (he : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ok ℓ) :
    ∃ (p : PatchData G), z ∈ p.core ∧ p.area ⊆ O ∧ ok p.I.ell ∧
      ∃ C : ℝ, 0 < C ∧ p.Works charge C := by
  obtain ⟨ε, hε, hO⟩ := Metric.mem_nhds_iff.mp hz
  let U := Metric.ball z.g ε
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨F, hF, hzF, hFU⟩ := exists_compact_subset hU (Metric.mem_ball_self hε)
  have hs' : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < ℓ ∧ ℓ ≤ 0.54 ∧ ℓ < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (show (0 : ℝ) < 0.54 by norm_num)), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with _ h h' h''
    exact ⟨h, h', h''⟩
  obtain ⟨ℓ, ⟨hl, hl', hl''⟩, hok, C, hC, hc⟩ := (hs'.and (he.and (hs hF hU hFU))).exists
  let I := Band.ofEll (z.t - ℓ / 2) ℓ hl hl'
  have hi : I.ell = ℓ := by simp [Band.ell, Band.ofEll, I]
  refine ⟨⟨I, F, U, hF, hU, hFU, ⟨_, hzF⟩⟩, ⟨?_, hzF⟩, ?_, hi.symm ▸ hok, C, hC,
    fun B h => hc B (h.trans hi)⟩
  · change z.t - ℓ / 2 < z.t ∧ z.t < z.t - ℓ / 2 + ℓ; constructor <;> linarith
  · rintro x ⟨hx, hx'⟩
    apply hO
    rw [Metric.mem_ball, show dist x z = max (dist x.t z.t) (dist x.g z.g) from rfl, max_lt_iff,
        Real.dist_eq, abs_lt]
    change z.t - ℓ / 2 < x.t ∧ x.t < z.t - ℓ / 2 + ℓ at hx
    exact ⟨by constructor <;> linarith, hx'⟩

private lemma band_freq_eq' (I : Band) : I.nuHi = I.nuLo * Real.exp I.ell := by
  unfold Band.nuHi Band.nuLo Band.ell; rw [← Real.exp_add]; ring_nf

private lemma sep_cost_bound {G : QGroup} {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
    {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
    (T : SepData w i reg charge cost) (B : Box) (hw : B.mass ≤ w) {P : Profile G} (hb : P ≤ B.profile)
    {C : ℝ} (hc : charge B P ≤ ↑(C * B.nuLo * B.h ^ 2 : ℝ)) :
    cost P ≤ ↑((C * B.h ^ 2 + Real.exp B.ell * w ^ 2) * B.nuLo : ℝ) := by
  refine (T.cost_le hb hw).trans ((add_le_add hc le_rfl).trans ?_)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hM : i.M P ≤ B.nuHi * w :=
    (intensity_M_le_nuHi_mul_m i hb).trans
      (mul_le_mul_of_nonneg_left ((intensity_m_le_mass i hb).trans hw) B.nuHi_pos.le)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM T.w_pos.le)).trans ?_
  rw [band_freq_eq']; exact le_of_eq (by ring)

private lemma sep_bump {G : QGroup} {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
    {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
    (T : SepData w i reg charge cost) {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z) {h : ℝ} (hh : 0 < h) :
    ∃ V ∈ 𝓝 z, ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ (∀ x ∈ V, h ≤ P x) ∧ (∀ x, P x ≤ h) ∧ P.support ⊆ O ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨p, hp, ha, hw, C, _, hc⟩ := small_patch' T.separates hz (ok := fun ℓ => ℓ ≤ w / h)
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos T.w_pos hh)))
  refine ⟨_, p.isOpen_core.mem_nhds hp,
    (C * h ^ 2 + Real.exp p.I.ell * w ^ 2) * p.I.nuLo, fun t => ?_⟩
  let B : Box := ⟨p.I, h, hh.le⟩
  let Bt := B.translate t
  have hi : Bt.ell = p.I.ell := p.I.ell_translate t
  obtain ⟨P, hl, hF, hU, hC⟩ := hc Bt hi
  have hb : P ≤ Bt.profile := hU.trans (Bt.sector_le_profile p.U)
  have hm : Bt.mass ≤ w :=
    (show Bt.mass = B.mass by simp [Bt, Box.mass, Box.h_translate, Box.band_translate]).le.trans
      ((le_div_iff₀' hh).mp hw)
  unfold Bt at hF hU
  rw [patch_sector_translate _ p.compact.measurableSet] at hF
  rw [patch_sector_translate _ p.isOpen.measurableSet] at hU
  have hF' : B.sector p.F ≤ P.rt (Z.tau t)⁻¹ := fun x => by
    have := hF (x * Z.tau t)
    rw [Profile.rt_apply, mul_inv_cancel_right] at this
    rw [Profile.rt_apply, inv_inv]
    exact this
  have hU' : P.rt (Z.tau t)⁻¹ ≤ B.sector p.U := fun x => by
    have := hU (x * Z.tau t)
    rw [Profile.rt_apply, mul_inv_cancel_right] at this
    rw [Profile.rt_apply, inv_inv]
    exact this
  haveI : IsTopologicalGroup (Z G) := z_isTopologicalGroup G
  refine ⟨P.rt (Z.tau t)⁻¹,
    fun x y hy => ((continuous_id.mul continuous_const).continuousAt.eventually (hl (x * (Z.tau t)⁻¹⁻¹) y hy)),
    ?_, fun x => (hU' x).trans ((B.sector_le_profile p.U x).trans (B.profile_le x)), ?_, ?_⟩
  · intro x hx
    refine le_trans ?_ (hF' x)
    have hxg : x.g ∈ interior p.F := hx.2
    have hxmem : x ∈ B.strip ∩ Z.g ⁻¹' p.F := ⟨hx.1, Set.mem_preimage.mpr (interior_subset hxg)⟩
    rw [B.sector_apply p.compact.measurableSet, Set.indicator_of_mem hxmem]
  · intro x hx
    by_contra hn
    have hn' : x ∉ B.strip ∩ Z.g ⁻¹' p.U := fun hm => hn (ha hm)
    have h0 : B.sector p.U x = 0 := by
      rw [B.sector_apply p.isOpen.measurableSet]
      exact Set.indicator_of_notMem hn' _
    have hx0 : (P.rt (Z.tau t)⁻¹) x = 0 := le_antisymm ((hU' x).trans_eq h0) ((P.rt (Z.tau t)⁻¹).nonneg x)
    exact hx hx0
  · have hrt : (P.rt (Z.tau t)⁻¹).rt (Z.tau t) = P := by
      apply Profile.ext; intro x; simp [Profile.rt_apply]
    rw [hrt]
    refine ⟨T.reg_of_charge_lt hb (hC.trans_lt (EReal.coe_lt_top _)),
      (sep_cost_bound T Bt hm hb hC).trans ?_⟩
    rw [hi, mul_assoc, show Bt.nuLo = p.I.nuLo * Real.exp t from Real.exp_add ..]
    exact le_rfl

private lemma sep_interpolate {G : QGroup} {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
    {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
    (T : SepData w i reg charge cost) {Q Q₀ : Profile G} (hl : Q.Lsc) (hc : profBelow Q₀ Q) :
    ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ Q₀ ≤ P ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  have hcov : ∀ K : Set (Z G × ℝ), IsCompact K → K ⊆ Q.hypo →
      ∃ D : ℝ, ∀ t : ℝ, ∃ P : Profile G, P.Lsc ∧ K ⊆ P.hypo ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
    intro K hK hsub
    classical
    have hpt : ∀ x : K, ∃ (U : Set (Z G × ℝ)) (D : ℝ),
        IsOpen U ∧ x.1 ∈ U ∧ ∀ t : ℝ, ∃ P : Profile G, P.Lsc ∧
          K ∩ U ⊆ P.hypo ∧ P ≤ Q ∧
          reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
      intro ⟨x, hx⟩
      obtain ⟨h, hh, hh'⟩ := exists_between (hsub hx).2
      obtain ⟨V, hV, D, hD⟩ := sep_bump T (hl x.1 h hh') ((hsub hx).1.trans_lt hh)
      obtain ⟨W', hW'_sub, hW'_open, hxW'⟩ := mem_nhds_iff.mp hV
      refine ⟨W' ×ˢ Iio h, D, hW'_open.prod isOpen_Iio, ⟨hxW', hh⟩, fun t => ?_⟩
      obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := hD t
      refine ⟨P, h1, fun y ⟨hyK, hyW, hyh⟩ => ⟨(hsub hyK).1, lt_of_lt_of_le hyh (h2 _ (hW'_sub hyW))⟩,
        fun y => by
          by_cases hy : y ∈ P.support
          · exact (h3 y).trans (le_of_lt (h4 hy))
          · exact (Function.notMem_support.mp hy).le.trans (Q.nonneg y), h5, h6⟩
    let U : K → Set (Z G × ℝ) := fun x => (hpt x).choose
    let Dc : K → ℝ := fun x => (hpt x).choose_spec.choose
    have hU : ∀ x : K, IsOpen (U x) := fun x => (hpt x).choose_spec.choose_spec.1
    have hxU : ∀ x : K, x.1 ∈ U x := fun x => (hpt x).choose_spec.choose_spec.2.1
    have hP : ∀ (x : K) (t : ℝ), ∃ P : Profile G, P.Lsc ∧ K ∩ U x ⊆ P.hypo ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(Dc x * Real.exp t : ℝ) :=
      fun x => (hpt x).choose_spec.choose_spec.2.2
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    have hfin : ∀ s : Finset K, ∃ D : ℝ, ∀ t : ℝ, ∃ P : Profile G, P.Lsc ∧
        K ∩ (⋃ x ∈ s, U x) ⊆ P.hypo ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => exact ⟨0, fun t => ⟨0, continuous_const.lowerSemicontinuous, by simp, zero_le, T.reg_zero, by
          rw [show (0 : Profile G).rt (Z.tau t) = 0 from Profile.ext fun _ => rfl, T.cost_zero, zero_mul, EReal.coe_zero]⟩⟩
      | @insert a s' _ ih =>
        obtain ⟨D1, hD1⟩ := ih
        refine ⟨Dc a + D1, fun t => ?_⟩
        obtain ⟨P1, h1, h2, h3, h4, h5⟩ := hP a t
        obtain ⟨P2, g1, g2, g3, g4, g5⟩ := hD1 t
        refine ⟨P1 ⊔ P2, h1.sup g1, ?_, sup_le h3 g3, T.reg_sup h4 g4, ?_⟩
        · intro y ⟨hyK, hyU⟩
          rw [Profile.hypo_sup]
          simp only [Finset.mem_insert, mem_iUnion, exists_prop] at hyU
          rcases hyU with ⟨x, hx, hyx⟩
          rcases hx with rfl | hx
          · exact Or.inl (h2 ⟨hyK, hyx⟩)
          · exact Or.inr (g2 ⟨hyK, mem_iUnion₂.mpr ⟨x, hx, hyx⟩⟩)
        · rw [show (P1 ⊔ P2).rt (Z.tau t) = P1.rt (Z.tau t) ⊔ P2.rt (Z.tau t) from Profile.ext fun _ => rfl,
              show (Dc a + D1) * Real.exp t = Dc a * Real.exp t + D1 * Real.exp t by ring, EReal.coe_add]
          exact (T.cost_sup ..).trans (add_le_add h5 g5)
    obtain ⟨D, hD⟩ := hfin s
    exact ⟨D, fun t => let ⟨P, h1, h2, h3⟩ := hD t;
      ⟨P, h1, (fun y hy => h2 ⟨hy, hs hy⟩), h3⟩⟩
  obtain ⟨D, hD⟩ := hcov (closure Q₀.hypo) Q₀.isCompact_closure_hypo hc
  refine ⟨D, fun t => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := hD t
  refine ⟨P, h1, fun z => ?_, h3⟩
  by_contra! hz
  exact lt_irrefl _ (h2 (subset_closure (show (z, P z) ∈ Q₀.hypo from ⟨P.nonneg _, hz⟩))).2

private lemma sep_negativeSep {G : QGroup} {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
    {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
    (T : SepData w i reg charge cost) : NegativeSep w cost := by
  intro F U hF hU hFU
  filter_upwards [T.separates hF hU hFU] with ℓ ⟨C, _, hc⟩ ε hε
  let D := C * (w / ℓ) ^ 2 + Real.exp ℓ * w ^ 2
  have hlim : Tendsto (fun t => D * Real.exp t) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul D
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with t ht B hBl hBt hm
  obtain ⟨P, _, h1, h2, h3⟩ := hc B hBl
  refine ⟨P, h1, h2, (sep_cost_bound T B hm.le (h2.trans (B.sector_le_profile _)) h3).trans ?_⟩
  rw [show B.h = w / B.ell from (eq_div_iff B.ell_pos.ne').mpr hm, hBl]
  exact EReal.coe_le_coe_iff.mpr (by rw [show B.nuLo = Real.exp t by simp [Band.nuLo, hBt]]; exact ht)

private def shave {G : QGroup} (P : Profile G) (δ : ℝ) : Profile G :=
  P.mkBelow (fun z => max (P z - max δ 0) 0) (fun _ => le_max_right _ _)
    (fun z => max_le (sub_le_self _ (le_max_right _ _)) (P.nonneg z))
    ((P.measurable.sub measurable_const).max measurable_const)

private lemma shave_apply {G : QGroup} (P : Profile G) {δ : ℝ} (hδ : 0 ≤ δ) (z : Z G) :
    shave P δ z = max (P z - δ) 0 := by change max (P z - max δ 0) 0 = _; rw [max_eq_left hδ]

private lemma shave_below {G : QGroup} {P : Profile G} (hP : Continuous P) {δ : ℝ} (hδ : 0 < δ) :
    profBelow (shave P δ) P := by
  have hc : IsClosed {x : Z G × ℝ | 0 ≤ x.2 ∧ x.2 ≤ P x.1 - δ} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd ((hP.comp continuous_fst).sub continuous_const))
  refine (closure_minimal ?_ hc).trans fun x ⟨hx, hx'⟩ => ⟨hx, hx'.trans_lt (sub_lt_self _ hδ)⟩
  rintro x ⟨hx, hx'⟩; rw [shave_apply _ hδ.le, lt_max_iff] at hx'
  exact ⟨hx, (hx'.resolve_right hx.not_gt).le⟩

private lemma tendsto_shave_integral {G : QGroup} (P : Profile G) (μ : Measure (Z G))
    [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun δ => ∫ z, shave P δ z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, P z ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence P
    (.of_forall fun δ => (shave P δ).measurable.aestronglyMeasurable)
    (.of_forall fun δ => .of_forall fun z =>
      (Real.norm_of_nonneg ((shave P δ).nonneg _)).trans_le (max_le (sub_le_self _ (le_max_right _ _)) (P.nonneg z)))
    (P.integrable' μ) (.of_forall fun z => by
      have hc : Continuous (fun δ => shave P δ z) :=
        (continuous_const.sub (continuous_id.max continuous_const)).max continuous_const
      simpa [shave_apply _ le_rfl, P.nonneg z] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)

theorem cheapProof [EvalTheory] [SlotTheory] [KernelTheory] [PrSlotTheory] : CheapService where
  cheap {W} _ {S G F R} h {u} hu {w} hw := by
    obtain ⟨p, hp⟩ := S.exists_mem
    have hk := KernelTheory.law h.toValid
    have hps := PrSlotTheory.law h.toValid
    have hρ : 0 < F.fam.ρ := h.ρ_pos
    have l := valid_tapeLaws h.toValid hw
    let r := fun P : Profile G => len (F.ker w P) / F.fam.ρ
    let k := logPrime p
    have hsep : SepData w F.intensity F.Regular (fun B => F.charge B 0) (F.h w) := {
      w_pos := hw
      separates := h.separates
      reg_zero := hk.regular_zero
      reg_sup := fun _ _ => hk.regular_sup
      reg_of_charge_lt := fun _ _ hb hc => hk.regular_of_slot hb (F.charge_ne_top.mp hc.ne)
      cost_zero := hk.h_zero w
      cost_sup := hk.h_sup w
      cost_le := fun B P hb hm => (hk.h_le_charge hb hm).trans_eq (by
        have hc := hps.charge_add B P 0 w
        rwa [zero_add, inf_eq_left.mpr hb] at hc)
    }
    -- Crossing bound
    have hcross : ∀ (P : Profile G) (a : ℝ), F.Regular P → F.h w P ≤ ↑a →
        ∀ (B : Box), B.mass ≤ w → ∀ U : Set G, MeasurableSet U →
        ∀ (Q : Profile G) (b : ℝ), F.Regular Q → Q ≤ B.sector U → F.charge B 0 Q ≤ ↑b →
        ∀ (f : Profile G) (n : ℝ),
        (∀ y : Z G, 0 < f y → ∀ z ∈ B.strip, z.g ∈ U → f y + B.h ≤ P (z * (Z.tau n)⁻¹ / y)) →
        (r P - r (P ⊔ Q)) * (B.nuLo * (∫ y, f y ∂(R.window n)) - B.nuHi * (w + B.h * k)) ≤
          a + b + B.mass * F.intensity.M Q := by
      intro P a hP ha B hm U hU Q b hQ hs hb f n thick
      have bound := hs.trans (B.sector_le_profile U)
      have x := hk.reg_ker hP w
      have y := hQ.reg B w
      have he := h.rf.valid.eval B w
      have lo := window_le_loss R he x y f n B.nuLo_pos.le (cross_vanish h n w hU hs thick)
      have ym := hQ.reg B B.mass
      have z := reg_sup (reg_map x y.bundle he) y
      have hsharp := (sharpRF_flowsIn h.rf.toSharpRF B).sharp hp hm
      have move' : (W.η.arr ((F.fam.slot B).rad p B.mass w)).map (F.slotKer B B.mass Q) = F.slotKer B w Q :=
        hk.map_slotKer_rad B hp hm Q
      let radG := W.η.arr ((F.fam.slot B).rad p B.mass w)
      let Zcut := (W.η.arr (F.fam.eval B w)).map (F.ker w P) ⊔ F.slotKer B w Q
      let X' := radG.comap Zcut
      have hx' : W.Reg (F.fam.S B B.mass) X' := reg_comap z ym.bundle hsharp.on
      have hle_X : F.slotKer B B.mass Q ≤ X' :=
        (arr_map_le_iff_le_comap radG (by rw [W.η.src_arr, hsharp.on.src]; exact ym.le)).mp
          (move'.le.trans le_sup_right)
      have hmap_X' : radG.map X' = Zcut :=
        arr_map_comap_of_le radG (by rw [hsharp.generic.2, W.η.tgt_arr, hsharp.on.tgt]; exact z.le)
      have hdeg_up := (sharp_deg_interval hsharp ym hx' hle_X move' hmap_X').2
      have epi := (SlotTheory.maxEval h.rf).eval_epi (le_refl B.mass)
      have hdeg_le_d := baseRF_deg_S_le h.rf.toBaseRF epi hx'
      have hlen_diff : len X' - len (F.slotKer B B.mass Q) =
          gap ((W.η.arr (F.fam.eval B w)).map (F.ker w P)) (F.slotKer B w Q) := by
        rw [gap_eq_sup,
            ← Arr.Mono.len_map (U := X') hsharp.generic.1 (by rw [W.η.src_arr, hsharp.on.src]; exact hx'.le),
            ← Arr.Mono.len_map (U := F.slotKer B B.mass Q) hsharp.generic.1 (by rw [W.η.src_arr, hsharp.on.src]; exact ym.le),
            hmap_X', move']
      have up : W.deg (F.fam.S B w) Zcut - W.deg (F.fam.S B w) (F.slotKer B w Q) ≤
          (W.d (F.fam.S B B.mass) - W.deg (F.fam.S B B.mass) (F.slotKer B B.mass Q)) +
          B.highDepth p (w - B.mass) * gap ((W.η.arr (F.fam.eval B w)).map (F.ker w P)) (F.slotKer B w Q) := by
        rw [W.place_weight, one_mul, hlen_diff] at hdeg_up
        linarith
      have depth : B.highDepth p (w - B.mass) ≤ B.nuHi * (w + B.h * k) := by
        rw [Box.highDepth, mul_comm]
        exact mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_self _ B.mass_nonneg) _) B.nuHi_pos.le
      have up' := up.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right depth (gap_nonneg _ _)))
      have hz := (h.rf.tape.neutral w).le (reg_inf x (reg_comap y x.bundle he))
      rw [hk.h_eq x, EReal.coe_le_coe_iff] at ha
      have e : len (F.ker w P) - len (F.ker w (P ⊔ Q)) =
          gap ((W.η.arr (F.fam.eval B w)).map (F.ker w P)) (F.slotKer B w Q) := by
        rw [hk.ker_sup, hk.ker_of_le_box bound]
        let ef := W.η.arr (F.fam.eval B w)
        have hle_ef : F.ker w P ≤ ef.src.full := by
          rw [show ef.src = W.η.ob (F.fam.T w) from (W.η.src_arr _).trans (congrArg W.η.ob he.src)]
          exact x.le
        have h2 : ef.map (F.ker w P ⊓ ef.comap (F.slotKer B w Q)) =
            ef.map (F.ker w P) ⊓ F.slotKer B w Q := by
          refine le_antisymm (le_inf (ef.map_mono inf_le_left)
            ((ef.map_mono inf_le_right).trans ((Arr.map_comap ef _).trans_le inf_le_right))) ?_
          intro t ⟨ht1, ht2⟩
          obtain ⟨s, hs', rfl⟩ := Arr.mem_map.mp ht1
          exact Arr.mem_map_of_mem ef ⟨hs', Arr.mem_comap.mpr ⟨hle_ef hs', ht2⟩⟩
        have hinf : (F.ker w P ⊓ ef.comap (F.slotKer B w Q)) ⊓ ef.ker = F.ker w P ⊓ ef.ker :=
          le_antisymm (inf_le_inf_right _ inf_le_left)
            (le_inf (le_inf inf_le_left (inf_le_right.trans (ef.ker_le_comap _))) inf_le_right)
        have h1 := Arr.len_map (f := ef) hle_ef
        have h3 := Arr.len_map (f := ef) (U := F.ker w P ⊓ ef.comap (F.slotKer B w Q))
          (inf_le_left.trans hle_ef)
        rw [gap] at h1 h3 ⊢
        rw [h2, hinf] at h3
        linarith
      dsimp only [r]
      rw [← sub_div, e, div_mul_eq_mul_div, div_le_iff₀ hρ]
      have hloss := cohCutLoss_eq W he (F.ker w P) (F.slotKer B w Q)
      have hb' : (W.d (F.fam.S B B.mass) - W.deg (F.fam.S B B.mass) (F.slotKer B B.mass Q)) / F.fam.ρ ≤
          b + B.mass * F.intensity.M Q := by
        rw [← EReal.coe_le_coe_iff, ← F.charge_of_reg ym,
            show F.charge B B.mass Q = F.charge B 0 Q + ↑(B.mass * F.intensity.M Q : ℝ) by
              simpa only [zero_add, inf_eq_left.mpr bound] using hps.charge_add B Q 0 B.mass,
            EReal.coe_add]
        exact add_le_add hb le_rfl
      linarith [(div_le_iff₀ hρ).mp ha, (div_le_iff₀ hρ).mp hb']
    -- Compactness assembly (ST/Cheap.lean)
    haveI : IsTopologicalGroup (Z G) := z_isTopologicalGroup G
    have hloc : ∀ (P : Profile G), Continuous P → ∀ z₀ ∈ rotExcess R u w P,
        ∃ S' ∈ 𝓝 z₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ h' in 𝓝[>] (0 : ℝ), ∀ᶠ n in u.toFilter,
          ∃ Q : Profile G, (∀ z ∈ S', h' ≤ Q (z * Z.tau n)) ∧ r P - r (P ⊔ Q) ≤ ε * h' := by
      intro P hP z₀ hx
      let f₀ := P.pull (Homeomorph.divLeft z₀)
      have hf₀ : Continuous f₀ := hP.comp (Homeomorph.divLeft z₀).continuous
      obtain ⟨δ, hδ, hf⟩ : ∃ δ : ℝ, 0 < δ ∧ w < ∫ y, shave f₀ δ y ∂(rotSigma R u) :=
        (eventually_mem_nhdsWithin.and ((tendsto_shave_integral f₀ _).eventually (lt_mem_nhds hx))).exists
      have hd : 0 < δ / 3 := by positivity
      obtain ⟨D, hD⟩ := sep_interpolate hsep hP.lowerSemicontinuous (shave_below hP hd)
      obtain ⟨P', _, hy, hQP, hreg, hcost⟩ := hD 0
      have htau0 : (Z.tau (G := G) 0) = 1 := z_ext rfl rfl
      have hrt1 : ∀ Q : Profile G, Q.rt (1 : Z G) = Q := fun Q => Profile.ext fun _ => by simp [Profile.rt_apply]
      rw [htau0, hrt1] at hreg hcost
      have happrox : ∀ z, P z ≤ P' z + δ / 3 := fun z =>
        sub_le_iff_le_add.mp (le_trans (by rw [shave_apply _ hd.le]; exact le_max_left _ _) (hy z))
      let f := shave f₀ δ
      have hf_cont : Continuous f := (hf₀.sub continuous_const).max continuous_const
      obtain ⟨m, hm, hm'⟩ := exists_between hf
      have hℓ : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), Real.exp ℓ * w < m :=
        mem_nhdsWithin_of_mem_nhds (((Real.continuous_exp.mul continuous_const).tendsto 0).eventually (gt_mem_nhds (by simpa using hm)))
      have hnear : ∀ᶠ z in 𝓝 z₀, ∀ y, 0 < f y → f y + δ / 3 ≤ P' (z / y) := by
        have hcdiv : Continuous (fun p : Z G × Z G => P (p.1 / p.2)) :=
          hP.comp (continuous_fst.div' continuous_snd)
        have hcomp : IsCompact (tsupport f) := by
          refine f.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
          exact subset_closure
        have hpt : ∀ y : tsupport f, ∃ (U V : Set (Z G)), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ y.1 ∈ V ∧
            ∀ z ∈ U, ∀ y' ∈ V, |P (z / y') - P (z₀ / y')| < δ / 3 := by
          intro ⟨y, _⟩
          have h1 : ∀ᶠ p : Z G × Z G in 𝓝 (z₀, y), |P (p.1 / p.2) - P (z₀ / y)| < δ / 6 := by
            have := (hcdiv.tendsto (z₀, y)).eventually (Metric.ball_mem_nhds (P (z₀ / y)) (by positivity : (0 : ℝ) < δ / 6))
            simpa only [Metric.mem_ball, Real.dist_eq] using this
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
          obtain ⟨p1, hp1, p2, hp2, hprod⟩ := h1
          obtain ⟨U, hUsub, hUo, hzU⟩ := mem_nhds_iff.mp hp1
          obtain ⟨V1, hV1sub, hV1o, hyV1⟩ := mem_nhds_iff.mp hp2
          have h2 : ∀ᶠ y' in 𝓝 y, |P (z₀ / y') - P (z₀ / y)| < δ / 6 := by
            have := ((hP.comp (continuous_const.div' continuous_id')).tendsto y).eventually
              (Metric.ball_mem_nhds (P (z₀ / y)) (by positivity : (0 : ℝ) < δ / 6))
            simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply, Pi.div_apply] using this
          obtain ⟨V2, hV2sub, hV2o, hyV2⟩ := mem_nhds_iff.mp h2
          refine ⟨U, V1 ∩ V2, hUo, hV1o.inter hV2o, hzU, ⟨hyV1, hyV2⟩, fun z hz y' ⟨hy1, hy2⟩ => ?_⟩
          have a := hprod (hUsub hz) (hV1sub hy1)
          have b : |P (z₀ / y') - P (z₀ / y)| < δ / 6 := hV2sub hy2
          rw [abs_lt] at a b ⊢; constructor <;> linarith
        let Us : tsupport f → Set (Z G) := fun y => (hpt y).choose
        let Vs : tsupport f → Set (Z G) := fun y => (hpt y).choose_spec.choose
        obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover Vs (fun y => (hpt y).choose_spec.choose_spec.2.1)
          (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, (hpt ⟨y, hy⟩).choose_spec.choose_spec.2.2.2.1⟩)
        have hUmem : (⋂ y ∈ s, Us y) ∈ 𝓝 z₀ :=
          (Filter.biInter_finset_mem s).mpr fun y _ =>
            (hpt y).choose_spec.choose_spec.1.mem_nhds (hpt y).choose_spec.choose_spec.2.2.1
        filter_upwards [hUmem] with z hz y hy'
        have hy_supp : y ∈ tsupport f := subset_closure hy'.ne'
        have hyU := hs hy_supp
        simp only [mem_iUnion, exists_prop] at hyU
        obtain ⟨i, hi, hyi⟩ := hyU
        have hlt := (hpt i).choose_spec.choose_spec.2.2.2.2 z (Set.mem_iInter₂.mp hz i hi) y hyi
        rw [abs_lt] at hlt
        change 0 < shave f₀ δ y at hy'
        change shave f₀ δ y + δ / 3 ≤ P' (z / y)
        rw [shave_apply _ hδ.le] at hy' ⊢
        rw [lt_max_iff] at hy'; rw [max_eq_left (hy'.resolve_right (lt_irrefl _)).le]
        change P (z₀ / y) - δ + δ / 3 ≤ P' (z / y)
        linarith [happrox (z / y)]
      obtain ⟨pt, hpt, ha, hpm, C, _, hwt⟩ := small_patch' hsep.separates
        (O := {z | ∀ y, 0 < f y → f y + δ / 3 ≤ P' (z / y)}) hnear hℓ
      refine ⟨pt.core, pt.isOpen_core.mem_nhds hpt, fun ε he => ?_⟩
      let D' := C + Real.exp pt.I.ell * pt.I.ell ^ 2
      let g := fun h' : ℝ => m - Real.exp pt.I.ell * (w + h' * k)
      have hg : Continuous g := by unfold g; fun_prop
      have hg0 : 0 < g 0 := by simpa [g] using sub_pos.mpr hpm
      have hgap : ∀ᶠ h' in 𝓝 (0 : ℝ), D' * h' < ε * g h' :=
        (isOpen_lt (continuous_const.mul continuous_id') (continuous_const.mul hg)).mem_nhds
          (show D' * 0 < ε * g 0 from by simpa using mul_pos he hg0)
      filter_upwards [hgap.filter_mono nhdsWithin_le_nhds,
        ((hg.tendsto 0).eventually (lt_mem_nhds hg0)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd),
        mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos hw pt.I.ell_pos))]
        with h' hgap' hgh hh hd' hmss
      change 0 < h' at hh
      have hlim : Tendsto (fun n => (ε * g h' - D' * h') * h' * (pt.I.translate n).nuLo) u.toFilter atTop := by
        simp only [show ∀ n, (pt.I.translate n).nuLo = pt.I.nuLo * Real.exp n from fun n => Real.exp_add ..]
        exact Tendsto.const_mul_atTop (mul_pos (sub_pos.mpr hgap') hh)
          (Tendsto.const_mul_atTop pt.I.nuLo_pos (Real.tendsto_exp_atTop.mono_left hu))
      filter_upwards [hlim.eventually (eventually_ge_atTop (D * Real.exp 0)),
        (vague_rotSigma R hu _ hf_cont f.hasCompactSupport).eventually (lt_mem_nhds hm')]
        with n hn hn'
      let B : Box := ⟨pt.I.translate n, h', hh.le⟩
      have hb : B.ell = pt.I.ell := pt.I.ell_translate n
      have hmB : B.mass ≤ w := by rw [Box.mass, hb]; exact (le_div_iff₀ pt.I.ell_pos).mp hmss
      obtain ⟨Q, _, hF, hU, hC⟩ := hwt B hb
      have hQ := hU.trans (B.sector_le_profile _)
      have hrQ := hsep.reg_of_charge_lt hQ (hC.trans_lt (EReal.coe_lt_top _))
      have strip : ∀ z : Z G, z ∈ B.strip ↔ z * (Z.tau n)⁻¹ ∈ pt.I.strip :=
        fun z => band_mem_strip_translate pt.I (Z.tau n)
      refine ⟨Q, fun z hz => le_trans ?_ (hF _), ?_⟩
      · have : z * Z.tau n ∈ B.strip ∩ Z.g ⁻¹' pt.F :=
          ⟨(strip _).mpr (by simpa using hz.1),
           by change (z * Z.tau n).g ∈ pt.F; rw [z_g_mul, z_tau_g, mul_one]; exact interior_subset hz.2⟩
        rw [B.sector_apply pt.compact.measurableSet, Set.indicator_of_mem this]
      · have hsub := l.r_subadd P' P (P' ⊔ Q) hQP le_sup_left
        rw [← sup_assoc, sup_eq_left.mpr hQP] at hsub
        have hcr := hcross P' (D * Real.exp 0) hreg hcost B hmB pt.U pt.isOpen.measurableSet Q _ hrQ hU hC f n
          fun y hy' z hz hu' => (add_le_add le_rfl hd').trans
            (ha ⟨(strip z).mp hz,
              by change (z * (Z.tau n)⁻¹).g ∈ pt.U; rw [z_g_mul, z_g_inv, z_tau_g, inv_one, mul_one]; exact hu'⟩ y hy')
        have hdrop : r P - r (P ⊔ Q) ≤ r P' - r (P' ⊔ Q) := by linarith
        have hbd1 : (r P - r (P ⊔ Q)) * (B.nuLo * g h') ≤
            D * Real.exp 0 + C * B.nuLo * B.h ^ 2 + B.mass * (B.nuHi * B.mass) := by
          have heq : B.nuLo * m - B.nuHi * (w + B.h * k) = B.nuLo * g h' := by
            rw [show B.nuHi = Real.exp B.ell * B.nuLo from by simp [Band.nuHi, Band.nuLo, Band.ell, ← Real.exp_add],
                hb]; unfold g; ring
          have hpos_g : 0 < B.nuLo * g h' := mul_pos B.nuLo_pos hgh
          have hle_int : B.nuLo * g h' ≤ B.nuLo * (∫ y, f y ∂(R.window n)) - B.nuHi * (w + B.h * k) := by
            linarith [mul_le_mul_of_nonneg_left hn'.le B.nuLo_pos.le, heq]
          refine le_trans (mul_le_mul_of_nonneg_left hle_int
            (sub_nonneg.mpr (l.r_anti le_sup_left))) ?_
          exact le_trans (mul_le_mul_of_nonneg_right hdrop (by linarith))
            (hcr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
              have := intensity_M_le_nuHi_mul_m F.intensity hQ
              exact this.trans (mul_le_mul_of_nonneg_left (intensity_m_le_mass F.intensity hQ) B.nuHi_pos.le)) B.mass_nonneg)))
        apply le_of_mul_le_mul_right _ (mul_pos B.nuLo_pos hgh)
        refine hbd1.trans ((add_le_add (add_le_add hn le_rfl) le_rfl).trans ?_)
        rw [Box.mass, show B.nuHi = Real.exp B.ell * B.nuLo from by simp [Band.nuHi, Band.nuLo, Band.ell, ← Real.exp_add], hb]
        exact le_of_eq (by dsimp [D', B]; ring)
    -- Final compact induction
    intro P hP b hb hsub ε he
    have hc : ∀ (S' : Set (Z G)), IsCompact S' → S' ⊆ rotExcess R u w P →
        ∀ ε' : ℝ, 0 < ε' → ∀ᶠ h' in 𝓝[>] (0 : ℝ), ∀ᶠ n in u.toFilter,
          ∃ Q : Profile G, (∀ z ∈ S', h' ≤ Q (z * Z.tau n)) ∧ r P - r (P ⊔ Q) ≤ ε' * h' :=
      fun S' hS' hsub' => hS'.induction_on
        (fun ε' he' => by filter_upwards [self_mem_nhdsWithin] with h' hh; exact .of_forall fun _ => ⟨P, by simp, by simpa using (mul_pos he' hh).le⟩)
        (fun S1 S2 h12 ih ε' he' => by filter_upwards [ih ε' he'] with h' hh; filter_upwards [hh] with n ⟨Q, hQ, hl⟩; exact ⟨Q, fun z hz => hQ z (h12 hz), hl⟩)
        (fun S1 S2 ih1 ih2 ε' he' => by
          filter_upwards [ih1 _ (half_pos he'), ih2 _ (half_pos he')] with h' hs ht
          filter_upwards [hs, ht] with n ⟨Q1, hQ1, hl1⟩ ⟨Q2, hQ2, hl2⟩
          refine ⟨Q1 ⊔ Q2, fun z hz => by rw [Profile.sup_apply]; exact hz.elim (fun h1 => (hQ1 z h1).trans le_sup_left) (fun h2 => (hQ2 z h2).trans le_sup_right), ?_⟩
          rw [← sup_idem P, ← sup_sup_sup_comm P Q1 P Q2, sup_idem]
          exact (l.r_subadd P (P ⊔ Q1) (P ⊔ Q2) le_sup_left le_sup_left).trans (by linarith))
        (fun z hz => let ⟨S', hs, hch⟩ := hloc P hP z (hsub' hz); ⟨S', mem_nhdsWithin_of_mem_nhds hs, hch⟩)
    filter_upwards [hc (closure b.support) b.isCompact_closure_support hsub ε he, self_mem_nhdsWithin]
      with h' hh hpos
    change 0 < h' at hpos
    filter_upwards [hh] with n ⟨Q, hQ, hl⟩
    refine le_trans (sub_le_sub le_rfl (l.r_anti (sup_le_sup le_rfl fun z => ?_))) hl
    rw [Profile.rt_apply, Profile.scale_apply_of_nonneg _ hpos.le]
    by_cases hz : b (z * (Z.tau n)⁻¹) = 0
    · rw [hz, mul_zero]; exact Q.nonneg _
    · have hqz := hQ (z * (Z.tau n)⁻¹) (subset_closure hz)
      rw [inv_mul_cancel_right] at hqz
      exact (mul_le_of_le_one_right hpos.le (hb _)).trans hqz
  negativeSep {W} _ {S G F R} h {w} hw := by
    have hk := KernelTheory.law h.toValid
    have hps := PrSlotTheory.law h.toValid
    exact sep_negativeSep (i := F.intensity) (reg := F.Regular)
      (charge := fun B => F.charge B 0) (cost := F.h w) {
      w_pos := hw
      separates := h.separates
      reg_zero := hk.regular_zero
      reg_sup := fun _ _ => hk.regular_sup
      reg_of_charge_lt := fun _ _ hb hc => hk.regular_of_slot hb (F.charge_ne_top.mp hc.ne)
      cost_zero := hk.h_zero w
      cost_sup := hk.h_sup w
      cost_le := fun B P hb hm => (hk.h_le_charge hb hm).trans_eq (by
        have hc := hps.charge_add B P 0 w
        rwa [zero_add, inf_eq_left.mpr hb] at hc)
    }

end Conjectures.Bsd.ClosureStFinishService.LocalAux
