import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful

/- The calibration in the frozen PhaseVPrimed has a left hand side
independent of the measurable phase mask. A positive time-age rectangle
always admits a nonzero sector integral. Consequently this exact version
of the C13 input cannot be realized. This is an obstruction in the exported
signature. In openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
BSD/RADCOM/C07/B/VMark/Calibration.lean, the source PhaseV.calGram
uses the mask through calQ and maskKer, and CalPair includes a smallness
hypothesis. The obstruction below does not apply to that identity. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Quaternion
open Conjectures.Bsd
open Conjectures.Bsd.PatchC09C13Faithful

namespace PhaseDetection

/-- Restrict a positively weighted vector field to an open set of phases.
A support point and one continuous functional detect a nonzero integral. -/
theorem open_sector {X Y E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (hpos : 0 < μ s)
    {p : X → Y} (hp : Continuous p) {v : Y → E} (hv : Continuous v)
    (hne : ∀ y, v y ≠ 0) {w : X → ℝ} (hw : ∀ x ∈ s, 0 < w x)
    (hi : IntegrableOn (fun x => w x • v (p x)) s μ) :
    ∃ m : Set Y, IsOpen m ∧ (∫ x in p ⁻¹' m ∩ s, w x • v (p x) ∂μ) ≠ 0 := by
  have hμ : 0 < μ.restrict s s := by rwa [Measure.restrict_apply_self]
  obtain ⟨x, _, hx⟩ := Measure.nonempty_inter_support_of_pos hμ
  obtain ⟨L, _, hL⟩ := exists_dual_vector ℝ (v (p x)) (norm_ne_zero_iff.mpr (hne _))
  let m := {y | 0 < L (v y)}
  have ho : IsOpen m := isOpen_lt continuous_const (L.continuous.comp hv)
  have hm : p x ∈ m := by
    change 0 < L (v (p x))
    rw [hL, RCLike.ofReal_real_eq_id]
    exact norm_pos_iff.mpr (hne _)
  have pre := ho.preimage hp
  have hp' := (Measure.mem_support_iff_forall x).mp hx _ (pre.mem_nhds hm)
  rw [Measure.restrict_apply pre.measurableSet] at hp'
  have hgood : ∀ y ∈ p ⁻¹' m ∩ s, 0 < L (w y • v (p y)) := by
    rintro y ⟨hy, hys⟩
    rw [map_smul, smul_eq_mul]
    exact mul_pos (hw y hys) hy
  have hint := hi.mono_set (inter_subset_right (s := p ⁻¹' m))
  have hLpos : 0 < ∫ y in p ⁻¹' m ∩ s, L (w y • v (p y)) ∂μ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (L.integrable_comp hint)).mpr ?_
    · filter_upwards [ae_restrict_mem (pre.measurableSet.inter hs)] with y hy
      exact (hgood y hy).le
    · exact hp'.trans_le (measure_mono fun y hy => ⟨(hgood y hy).ne', hy⟩)
  refine ⟨m, ho, fun hz => ?_⟩
  rw [L.integral_comp_comm hint, hz, map_zero] at hLpos
  exact (lt_irrefl _ hLpos)

open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC04 (Box)
open Conjectures.Bsd.SeedC08 (Profile Intensity)

variable {G : QGroup}

lemma mask_hypo (P : Profile G) {m : Set (Z G)} (hm : MeasurableSet m) :
    (P.piece m).hypo = Prod.fst ⁻¹' m ∩ P.hypo := by
  ext x
  change (0 ≤ x.2 ∧ x.2 < (P.piece m) x.1) ↔ x.1 ∈ m ∧ 0 ≤ x.2 ∧ x.2 < P x.1
  rw [Profile.piece_apply P hm]
  by_cases h : x.1 ∈ m
  · simp [h]
  · simp [h]

lemma box_mass (I : Intensity G) (B : Box) (hh : 0 < B.h) :
    0 < I.μ B.profile.hypo := by
  have e := I.marginal_preserving.measure_preimage
    (measurableSet_Ioo.prod (measurableSet_Ico (a := (0:ℝ)) (b := B.h)) :
      MeasurableSet (B.band.carrier ×ˢ Ico 0 B.h)).nullMeasurableSet
  rw [Box.hypo_profile]
  change 0 < I.μ ((fun x : Z G × ℝ => (x.1.t,x.2)) ⁻¹' (B.band.carrier ×ˢ Ico 0 B.h))
  rw [SeedC04.Band.carrier, e, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico,
    inter_eq_self_of_subset_left Ico_subset_Ici_self, Real.volume_Ico,
    Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr B.band.lo_lt_hi)).ne'
    (ENNReal.ofReal_pos.mpr (by simpa using hh)).ne'

/-- The first angular moment of every positive intensity is detected on
some measurable part of any box of positive height. -/
theorem angular_moment (I : Intensity G) (B : Box) (hh : 0 < B.h) {e l : ℝ}
    (hl : 0 < l) (he : l * B.h ≤ e) :
    ∃ m : Set (Z G), MeasurableSet m ∧
      (∫ x in (B.profile.piece m).hypo,
        (max (e - l * x.2) 0 / Real.exp x.1.t) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ))
        ∂I.μ) ≠ 0 := by
  let v := fun z : Z G => (z.g : ℍ)
  let w := fun x : Z G × ℝ =>
    (max (e - l * x.2) 0 / Real.exp x.1.t) * Real.exp (x.1.t / 2)
  have hv : Continuous v := continuous_subtype_val.comp Z.continuous_g
  have hw : Continuous w := by
    have ht : Continuous (fun x : Z G × ℝ => x.1.t) := Z.continuous_t.comp continuous_fst
    exact (((continuous_const.sub (continuous_const.mul continuous_snd)).max continuous_const).div
      ht.rexp fun x => Real.exp_ne_zero _).mul (ht.div_const 2).rexp
  have hpos : ∀ x ∈ (B.profile (G := G)).hypo, 0 < w x := by
    intro x hx
    have h := (mul_lt_mul_of_pos_left (hx.2.trans_le (B.profile_le _)) hl).trans_le he
    exact mul_pos (div_pos (lt_max_of_lt_left (sub_pos.mpr h)) (Real.exp_pos _)) (Real.exp_pos _)
  have hi : IntegrableOn (fun x => w x • v x.1) B.profile.hypo I.μ :=
    ((hw.smul (hv.comp continuous_fst)).continuousOn.integrableOn_compact
      B.profile.isCompact_closure_hypo).mono_set subset_closure
  obtain ⟨m, hm, hd⟩ := open_sector B.profile.measurableSet_hypo (box_mass I B hh)
    continuous_fst hv (fun y => SeedC07.QGroup.coe_ne_zero _) hpos hi
  refine ⟨m, hm.measurableSet, ?_⟩
  rw [mask_hypo _ hm.measurableSet]
  simp only [smul_smul]
  exact hd

open Conjectures.Bsd.SeedEcTower

lemma identity_dp (s : Finset ℕ) : C13.hmatDP (HMat.diagId s) s := by
  constructor
  · refine ⟨HMat.Graded.diagId s, ?_, ?_⟩
    · intro i j h
      change QMat.diagId s i j ≠ 0 at h
      by_contra hi
      simp [QMat.diagId_apply, hi] at h
    · intro i j h
      change QMat.diagId s i j ≠ 0 at h
      by_cases hij : i = j
      · subst j
        by_contra hi
        simp [QMat.diagId_apply, hi] at h
      · simp [QMat.diagId_apply, hij] at h
  intro i hi
  change 0 < (QMat.diagId s i i).re
  simp [QMat.diagId_apply, hi]

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet EvalTheory)
open Conjectures.Bsd.SeedC07 (Rotation)
open Conjectures.Bsd.TowerUnified (Tests)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN)
open Conjectures.Bsd.MegaC14C15 (GaugeSpec HorizontalData)
open C13 (PrimedAll PhaseVAxes)

/-- This obstruction uses only one singleton phase axis and the local
identity on two axes. Even on this test the moment varies with the mask. -/
theorem no_uniform_calibration (eval : EvalTheory) :
    letI := eval
    ∀ {T : Tower} [T.CoreBridge]
    {W : Coh} [MegaC14C15.Coh.Coords W] {P : GoodSet}
    [MegaC14C15.Coh.RRegular W P] {gs : GaugeSpec T.E} {hd : HorizontalData W T.E}
    {Y : Tests T (cohN W)} {K : ℝ} {R : Rotation (W.evalBase P) G},
    ¬ PrimedAll gs hd Y K R := by
  let _ := eval
  intro T _ W _ P _ gs hd Y K R hp
  have ha : PhaseVAxes {4} := by
    constructor
    · exact Finset.singleton_nonempty _
    · simp
  obtain ⟨v, hv⟩ := hp.primed ha
  let I : Intensity G := ⟨v.intensity.μ, v.intensity.marginal⟩
  let B : Box := ⟨⟨-1/2, 0, by norm_num, by norm_num⟩, 1, by norm_num⟩
  have hl : B.band.nuHi ≤ 1 := by
    change Real.exp 0 ≤ 1
    rw [Real.exp_zero]
  have he : (1:ℝ) * B.h ≤ 1 := by change (1:ℝ) * 1 ≤ 1; norm_num
  obtain ⟨m, hm, h⟩ := angular_moment I B (by change (0:ℝ) < 1; norm_num) zero_lt_one he
  have one := identity_dp ({4} ∪ {0})
  have tests := fun (m : Set (Z G)) (h : MeasurableSet m) =>
    hv.cal_gram (i := 4) (j := 0) (B := B) (by simp) (by simp)
      (by norm_num) zero_le_one hl one h
  have z := (tests m hm).symm.trans (tests ∅ MeasurableSet.empty)
  rw [mask_hypo _ MeasurableSet.empty] at z
  simp only [Finset.erase_singleton, Finset.prod_empty, one_smul,
    preimage_empty, empty_inter, setIntegral_empty] at z
  exact h z

end PhaseDetection
end

theorem Conjectures.Bsd.PatchC13StageFaithful : (Conjectures.Bsd.PatchC09C13Faithful.C13.Stage) := by
  constructor
  intro T _ _ _ W D _ _ _ _ _ _ Ps _ _ _ G gs hd hdW bm i _ Q R K n S hS setup hp _ _
  exact (PhaseDetection.no_uniform_calibration (G := G) inferInstance hp).elim
