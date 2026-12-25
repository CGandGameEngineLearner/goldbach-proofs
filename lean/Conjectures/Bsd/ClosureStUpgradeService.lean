import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureC08OptimizerTheory.M18_Wave
import Conjectures.Bsd.ClosureStCosetService.CosetApprox

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/ST/{SepTheory,Low,SeparatorBridge,
   Finish,Upgrade}.lean and C07/E/BoxProfile.lean.
   The sector translation proof is adapted from hengbote's
   ClosureStCosetService/CheapProof.lean (66864b19b). We combine the
   verified triple-kernel estimate there with the profile estimates of
   ClosureC08OptimizerTheory. At the Haar step we use uniqueness of the
   limit for each translated compactly supported function separately. -/

noncomputable section
namespace Conjectures.Bsd.UpgradeApprox
open Filter Set Topology MeasureTheory
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomMegaC04C06
open ClosureStCosetService.CosetTopo ClosureStCosetService.KernelBase
open ClosureStCosetService.Sigma ClosureStCosetService.CosetApprox
open RadcomProviders2.PhaseRF
open Profile
open scoped ENNReal

section
variable {G : QGroup}

lemma mass_sector (B : Box) {U : Set G} (hU : MeasurableSet U) :
    (B.sector U).mass = B.mass * G.haar.real U := by
  unfold Profile.mass
  rw [show (B.sector U).toFun = _ from funext (B.sector_apply hU),
    integral_indicator_const _ (B.measurableSet_strip.inter (Z.measurable_g hU)), smul_eq_mul]
  change (kappa G).real (Z.equivProd ⁻¹' (Ioo B.lo B.hi ×ˢ U)) * _ = _
  rw [(kappa_toProd G).measureReal_preimage (measurableSet_Ioo.prod hU).nullMeasurableSet,
    Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le),
    Box.mass, Band.ell]
  ring

lemma comass_haar (P : Profile G) : (Intensity.haar G).M P = P.comass :=
  intensity_integral_haar_hypo P Z.continuous_R

/-- Hypotheses on tests, height in one tape, and width-zero slot charge.
As usual here values are normalized by the multiplier. -/
structure SepTheory (w : ℝ) (i : Intensity G) (reg : Profile G → Prop)
    (charge : Box → Profile G → EReal) (cost : Profile G → EReal) : Prop where
  w_pos : 0 < w
  separates : SeedC04.SeedC08.Separates charge
  reg_zero : reg 0
  reg_sup : ∀ ⦃P Q⦄, reg P → reg Q → reg (P ⊔ Q)
  reg_of_charge_lt : ∀ ⦃B : Box⦄ ⦃P⦄, P ≤ B.profile → charge B P < ⊤ → reg P
  cost_zero : cost 0 = 0
  cost_sup : ∀ P Q, cost (P ⊔ Q) ≤ cost P + cost Q
  cost_le : ∀ ⦃B : Box⦄ ⦃P⦄, P ≤ B.profile → B.mass ≤ w →
    cost P ≤ charge B P + ↑(w * i.M P : ℝ)

variable {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
  {charge : Box → Profile G → EReal} {cost : Profile G → EReal}

/-- A box-band with a sector and a smaller compact target inside it. -/
structure Patch (G : QGroup) where
  I : Band
  F : Set G
  U : Set G
  compact : IsCompact F
  isOpen : IsOpen U
  sub : F ⊆ U
  nonempty : (interior F).Nonempty

namespace Patch

variable (p : Patch G)

/-- Band × inner phase (interior). -/
def core : Set (Z G) := p.I.strip ∩ Z.g ⁻¹' interior p.F

lemma isOpen_core : IsOpen p.core :=
  p.I.isOpen_strip.inter (isOpen_interior.preimage Z.continuous_g)

/-- Band × phase. -/
def area : Set (Z G) := p.I.strip ∩ Z.g ⁻¹' p.U

/-- Can take separators on any band translate. -/
def Works (charge : Box → Profile G → EReal) (C : ℝ) : Prop :=
  ∀ B : Box, B.ell = p.I.ell →
    ∃ P : Profile G, P.Lsc ∧ B.sector p.F ≤ P ∧ P ≤ B.sector p.U ∧
      charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)

lemma sector_translate (B : Box) {F : Set G} (hF : MeasurableSet F) (n : ℝ) :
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

end Patch

theorem small_patch (hs : SeedC04.SeedC08.Separates charge) {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z)
    {ok : ℝ → Prop} (he : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ok ℓ) :
    ∃ (p : Patch G), z ∈ p.core ∧ p.area ⊆ O ∧ ok p.I.ell ∧
      ∃ C : ℝ, 0 < C ∧ p.Works charge C := by
  obtain ⟨ε, hε, hO⟩ := Metric.mem_nhds_iff.mp hz
  let U := Metric.ball z.g ε
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨F, hF, hzF, hFU⟩ := exists_compact_subset hU (Metric.mem_ball_self hε)
  have hs' : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      0 < ℓ ∧ ℓ ≤ 0.54 ∧ ℓ < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (show (0 : ℝ) < 0.54 by norm_num)), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with _ h h' h''
    exact ⟨h, h', h''⟩
  obtain ⟨ℓ, ⟨hl, hl', hl''⟩, hok, C, hC, hc⟩ := (hs'.and (he.and (hs hF hU hFU))).exists
  let I := Band.ofEll (z.t - ℓ/2) ℓ hl hl'
  have hi : I.ell = ℓ := Band.ell_ofEll ..
  refine ⟨⟨I, F, U, hF, hU, hFU, ⟨_, hzF⟩⟩, ⟨?_, hzF⟩, ?_, hi.symm ▸ hok, C, hC,
    fun B h => hc B (h.trans hi)⟩
  · change z.t - ℓ/2 < z.t ∧ z.t < z.t - ℓ/2 + ℓ
    constructor <;> linarith
  · rintro x ⟨hx, hx'⟩
    apply hO
    rw [Metric.mem_ball, show dist x z = max (dist x.t z.t) (dist x.g z.g) from rfl, max_lt_iff, Real.dist_eq, abs_lt]
    change z.t - ℓ/2 < x.t ∧ x.t < z.t - ℓ/2 + ℓ at hx
    exact ⟨by constructor <;> linarith, hx'⟩

lemma freq_eq (I : Band) : I.nuHi = I.nuLo * Real.exp I.ell := by
  unfold Band.nuHi Band.nuLo Band.ell
  rw [← Real.exp_add]; ring_nf

lemma freq_translate (I : Band) (t : ℝ) :
    (I.translate t).nuLo = I.nuLo * Real.exp t :=
  Real.exp_add ..

lemma M_bound {B : Box} {P : Profile G} (i : Intensity G) (h : P ≤ B.profile) :
    i.M P ≤ B.nuHi * B.mass :=
  (intensity_M_le_nuHi_mul_m i h).trans (mul_le_mul_of_nonneg_left (intensity_m_le_mass i h) B.nuHi_pos.le)

namespace SepTheory

variable (T : SepTheory w i reg charge cost)
include T

theorem regular (B : Box) (hw : B.mass ≤ w) {P : Profile G} (hb : P ≤ B.profile)
    {C : ℝ} (hc : charge B P ≤ ↑C) :
    reg P ∧ cost P ≤ ↑(C + w * i.M P : ℝ) :=
  ⟨T.reg_of_charge_lt hb (hc.trans_lt (EReal.coe_lt_top _)),
    (T.cost_le hb hw).trans (by rw [EReal.coe_add]; gcongr)⟩

theorem cost_bound (B : Box) (hw : B.mass ≤ w) {P : Profile G} (hb : P ≤ B.profile)
    {C : ℝ} (hc : charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)) :
    cost P ≤ ↑((C * B.h^2 + Real.exp B.ell * w^2) * B.nuLo : ℝ) := by
  refine (T.regular B hw hb hc).2.trans (EReal.coe_le_coe_iff.mpr ?_)
  have h : i.M P ≤ B.nuHi * w :=
    (M_bound i hb).trans (mul_le_mul_of_nonneg_left hw B.nuHi_pos.le)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h T.w_pos.le)).trans ?_
  rw [freq_eq]
  exact le_of_eq (by ring)

/-- Regular bumps of given height on all time translates, with a uniform cost bound. -/
theorem bump {z : Z G} {O : Set (Z G)} (hz : O ∈ 𝓝 z) {h : ℝ} (hh : 0 < h) :
    ∃ V ∈ 𝓝 z, ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ (∀ x ∈ V, h ≤ P x) ∧ (∀ x, P x ≤ h) ∧ P.support ⊆ O ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨p, hp, ha, hw, C, _, hc⟩ := small_patch T.separates hz (ok := fun ℓ => ℓ ≤ w / h)
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos T.w_pos hh)))
  refine ⟨_, p.isOpen_core.mem_nhds hp,
    (C * h^2 + Real.exp p.I.ell * w^2) * p.I.nuLo, fun t => ?_⟩
  let B : Box := ⟨p.I, h, hh.le⟩
  let Bt := B.translate t
  have hi : Bt.ell = p.I.ell := p.I.ell_translate t
  obtain ⟨P, hl, hF, hU, hC⟩ := hc Bt hi
  have hb : P ≤ Bt.profile := hU.trans (Bt.sector_le_profile p.U)
  have hm : Bt.mass ≤ w := (show Bt.mass = B.mass by simp [Bt, Box.mass, Box.h_translate, Box.band_translate]).le.trans ((le_div_iff₀' hh).mp hw)

  unfold Bt at hF hU
  rw [Patch.sector_translate _ p.compact.measurableSet] at hF
  rw [Patch.sector_translate _ p.isOpen.measurableSet] at hU
  have hF' : B.sector p.F ≤ P.rt (Z.tau t)⁻¹ := by
    simpa using rt_mono hF (Z.tau t)⁻¹
  have hU' : P.rt (Z.tau t)⁻¹ ≤ B.sector p.U := by
    simpa using rt_mono hU (Z.tau t)⁻¹
  refine ⟨P.rt (Z.tau t)⁻¹, hl.rt _, ?_, fun x =>
    (hb _).trans (Bt.profile_le _), ?_, ?_⟩
  · intro x hx
    refine le_trans ?_ (hF' x)
    rw [B.sector_apply p.compact.measurableSet,
      indicator_of_mem (show x ∈ B.strip ∩ Z.g ⁻¹' p.F from ⟨hx.1, show x.g ∈ p.F from interior_subset hx.2⟩)]
  · refine (support_mono hU').trans ((show (B.sector p.U).support ⊆ p.area from ?_).trans ha)
    intro x hx
    by_contra hn
    change x ∉ B.strip ∩ Z.g ⁻¹' p.U at hn
    apply hx
    rw [B.sector_apply p.isOpen.measurableSet, indicator_of_notMem hn]
  · rw [rt_inv_cancel']
    refine ⟨(T.regular Bt hm hb hC).1, (T.cost_bound Bt hm hb hC).trans ?_⟩
    rw [hi, mul_assoc, show Bt.nuLo = _ from freq_translate p.I t]
    exact le_rfl

theorem cover {Q : Profile G} (hl : Q.Lsc) {K : Set (Z G × ℝ)}
    (hK : IsCompact K) (hsub : K ⊆ Q.hypo) :
    ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ K ⊆ P.hypo ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · refine ⟨0, fun t => ⟨0, lsc_zero, empty_subset _, zero_le, T.reg_zero, ?_⟩⟩
    simp [T.cost_zero]
  · rintro S S' h ⟨D, hD⟩
    refine ⟨D, fun t => ?_⟩
    obtain ⟨P, h1, h2, h3⟩ := hD t
    exact ⟨P, h1, h.trans h2, h3⟩
  · rintro S S' ⟨D, hD⟩ ⟨D', hD'⟩
    refine ⟨D+D', fun t => ?_⟩
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hD t
    obtain ⟨P', h1', h2', h3', h4', h5'⟩ := hD' t
    refine ⟨P ⊔ P', h1.sup h1', ?_, sup_le h3 h3', T.reg_sup h4 h4', ?_⟩
    · rw [hypo_sup]
      exact union_subset_union h2 h2'
    · rw [rt_sup, add_mul, EReal.coe_add]
      exact (T.cost_sup ..).trans (add_le_add h5 h5')
  · intro x hx
    obtain ⟨h, hh, hh'⟩ := exists_between (hsub hx).2
    obtain ⟨V, hV, D, hD⟩ := T.bump (hl x.1 h hh') ((hsub hx).1.trans_lt hh)
    refine ⟨K ∩ (V ×ˢ Iio h), inter_mem_nhdsWithin _ (prod_mem_nhds hV (Iio_mem_nhds hh)),
      D, fun t => ?_⟩
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hD t
    refine ⟨P, h1, ?_, ?_, h5⟩
    · rintro y ⟨hyK, hyV, hy⟩
      exact ⟨(hsub hyK).1, lt_of_lt_of_le hy (h2 _ hyV)⟩
    · intro y
      by_cases hy : y ∈ P.support
      · exact (h3 y).trans (le_of_lt (h4 hy))
      · exact (P.eq_zero_of_notMem_support hy).le.trans (Q.nonneg y)

theorem interpolate {Q Q₀ : Profile G} (hl : Q.Lsc) (hc : Q₀.CompactlyBelow Q) :
    ∃ D : ℝ, ∀ t : ℝ,
      ∃ P : Profile G, P.Lsc ∧ Q₀ ≤ P ∧ P ≤ Q ∧
        reg (P.rt (Z.tau t)) ∧ cost (P.rt (Z.tau t)) ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨D, hD⟩ := T.cover hl Q₀.isCompact_closure_hypo hc
  refine ⟨D, fun t => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := hD t
  refine ⟨P, h1, fun z => ?_, h3⟩
  by_contra! hz
  exact lt_irrefl _ (h2 (subset_closure (show (z, P z) ∈ Q₀.hypo from ⟨P.nonneg _, hz⟩))).2

theorem focus (z : Z G) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Profile G, P.Lsc ∧ reg P ∧ P.ThinAt z ε ∧ 0 < P.mass ∧
      cost P ≤ ↑(w * i.M P + ε * P.mass : ℝ) := by
  obtain ⟨p, _, ha, _, C, hC, hc⟩ := small_patch T.separates (Metric.ball_mem_nhds z hε)
    (ok := fun _ => True) (Eventually.of_forall (fun _ => trivial))
  have hf : 0 < G.haar.real p.F := by
    apply ENNReal.toReal_pos _ (measure_ne_top G.haar p.F)
    exact (lt_of_lt_of_le (isOpen_interior.measure_pos _ p.nonempty)
      (measure_mono interior_subset)).ne'
  let a := ε * p.I.ell * G.haar.real p.F
  obtain ⟨h, hh, h'⟩ := exists_between (show 0 < min ε
    (min (w / p.I.ell) (a / (C * p.I.nuLo))) by
      exact lt_min hε (lt_min (div_pos T.w_pos p.I.ell_pos)
        (div_pos (mul_pos (mul_pos hε p.I.ell_pos) hf) (mul_pos hC p.I.nuLo_pos))))
  obtain ⟨h1, h2, h3⟩ : h ≤ ε ∧ h ≤ w / p.I.ell ∧ h ≤ a / (C * p.I.nuLo) := by
    simpa only [le_min_iff] using h'.le

  let B : Box := ⟨p.I, h, hh.le⟩
  obtain ⟨P, hl, hF, hU, hc⟩ := hc B rfl
  have hb := hU.trans (B.sector_le_profile _)
  have hm : B.mass ≤ w := (le_div_iff₀ p.I.ell_pos).mp h2
  obtain ⟨hr, hc⟩ := T.regular B hm hb hc
  have hlower : B.mass * G.haar.real p.F ≤ P.mass := by
    rw [← mass_sector B p.compact.measurableSet, ← Intensity.m_haar, ← Intensity.m_haar]
    exact (Intensity.haar G).m_mono hF
  refine ⟨P, hl, hr, ⟨fun x => (hb x).trans ((B.profile_le _).trans h1), ?_⟩,
    lt_of_lt_of_le (mul_pos (B.mass_pos.mpr hh) hf) hlower, ?_⟩
  · intro x hx
    apply le_of_lt
    apply ha
    by_contra hn
    change x ∉ B.strip ∩ Z.g ⁻¹' p.U at hn
    have : 0 < B.sector p.U x := hx.trans_le (hU x)
    rw [B.sector_apply p.isOpen.measurableSet, indicator_of_notMem hn] at this
    exact lt_irrefl _ this
  · refine hc.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [add_comm]
    refine add_le_add le_rfl ?_
    calc
      C * B.nuLo * B.h^2 = (C * p.I.nuLo * h) * h := by rw [sq, ← mul_assoc]
      _ ≤ a * h := mul_le_mul_of_nonneg_right ((le_div_iff₀' (mul_pos hC p.I.nuLo_pos)).mp h3) hh.le
      _ = ε * (B.mass * G.haar.real p.F) := by simp only [Box.mass, B, a]; ring
      _ ≤ ε * P.mass := by gcongr

end SepTheory
end

section
variable {G : QGroup}

/-- Shave off thickness δ (when positive). -/
def shave (P : Profile G) (δ : ℝ) : Profile G :=
  P.mkBelow (fun z => max (P z - max δ 0) 0) (fun _ => le_max_right ..)
    (fun z => max_le (sub_le_self _ (le_max_right ..)) (P.nonneg z))
    ((P.measurable.sub measurable_const).max measurable_const)

lemma shave_apply (P : Profile G) {δ : ℝ} (hδ : 0 ≤ δ) (z : Z G) :
    shave P δ z = max (P z - δ) 0 := by
  change max (P z - max δ 0) 0 = _
  rw [max_eq_left hδ]

lemma shave_le (P : Profile G) (δ : ℝ) : shave P δ ≤ P :=
  fun z => max_le (sub_le_self _ (le_max_right ..)) (P.nonneg z)

lemma continuous_shave {P : Profile G} (hP : Continuous P) (δ : ℝ) :
    Continuous (shave P δ) :=
  (hP.sub continuous_const).max continuous_const

lemma shave_below {P : Profile G} (hP : Continuous P) {δ : ℝ} (hδ : 0 < δ) :
    (shave P δ).CompactlyBelow P := by
  have h : IsClosed {x : Z G × ℝ | 0 ≤ x.2 ∧ x.2 ≤ P x.1 - δ} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd ((hP.comp continuous_fst).sub continuous_const))
  refine (closure_minimal ?_ h).trans ?_
  · rintro x ⟨hx, hx'⟩
    rw [shave_apply _ hδ.le, lt_max_iff] at hx'
    exact ⟨hx, (hx'.resolve_right hx.not_gt).le⟩
  · rintro x ⟨hx, hx'⟩
    exact ⟨hx, hx'.trans_lt (sub_lt_self _ hδ)⟩

lemma tendsto_shave_integral (P : Profile G) (μ : Measure (Z G)) [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun δ => ∫ z, shave P δ z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, P z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence P
    (.of_forall (fun δ => (shave P δ).measurable.aestronglyMeasurable)) ?_
    (P.integrable' μ) (.of_forall (fun z => ?_))
  · refine .of_forall fun δ => .of_forall fun z => ?_
    rw [Real.norm_of_nonneg ((shave P δ).nonneg _)]
    exact shave_le P δ z
  · have hc : Continuous (fun δ => shave P δ z) :=
      (continuous_const.sub (continuous_id.max continuous_const)).max continuous_const
    simpa [shave_apply _ le_rfl, P.nonneg z] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

namespace SepTheory

variable {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
    {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
    (T : SepTheory w i reg charge cost)
include T

/-- Cost-controlled regular approximations from below. -/

theorem exp_approx (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ t : ℝ, ∃ Q : Profile G, Q.Lsc ∧ reg Q ∧
        dist (P.rt (Z.tau t)) Q < ε ∧ cost Q ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨S, hS, hPS⟩ := Profile.dense_continuous.exists_dist_lt P (half_pos hε)
  change Continuous S at hS
  have hlim : Tendsto (fun δ => (shave S δ).mass) (𝓝[>] 0) (𝓝 S.mass) :=
    tendsto_shave_integral S _
  obtain ⟨δ, hδ, h⟩ : ∃ δ : ℝ, 0 < δ ∧ S.mass - ε/2 < (shave S δ).mass :=
    (eventually_mem_nhdsWithin.and (hlim.eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε))))).exists
  obtain ⟨D, hD⟩ := T.interpolate hS.lowerSemicontinuous (shave_below hS hδ)
  refine ⟨D, fun t => ?_⟩
  obtain ⟨Q, hl, h₁, h₂, hr, hc⟩ := hD t
  refine ⟨_, hl.rt _, hr, ?_, hc⟩
  rw [dist_rt]
  refine (dist_triangle P S Q).trans_lt ?_
  rw [dist_eq_mass_sub_of_le h₂]
  linarith [mass_mono h₁]

theorem dense_regular : Dense {P : Profile G | P.Lsc ∧ reg P} := by
  refine Metric.dense_iff.mpr fun P ε hε => ?_
  obtain ⟨D, hD⟩ := T.exp_approx P hε
  obtain ⟨Q, hl, hr, h, _⟩ := hD 0
  refine ⟨Q, ?_, hl, hr⟩
  rw [Metric.mem_ball, dist_comm]
  simpa using h

/-- Low translates are cheap (in tape cost plus metric approximation). -/
theorem low (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∃ Q : Profile G,
      dist (P.rt (Z.tau (-n))) Q < ε ∧ cost Q ≤ ↑ε := by
  obtain ⟨D, hD⟩ := T.exp_approx P hε
  have ht : Tendsto (fun n => D * Real.exp (-n)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn
  obtain ⟨Q, _, _, h, h'⟩ := hD (-n)
  exact ⟨Q, h, h'.trans (EReal.coe_le_coe_iff.mpr hn)⟩

end SepTheory

end

section
variable [EvalTheory] [KernelTheory] [PrSlotTheory]
  {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}

private lemma sep (h : F.Seeded R) {w} (hw : 0 < w) :
    SepTheory w F.intensity F.Regular (fun B => F.charge B 0) (F.h w) where
  w_pos := hw
  separates := h.separates
  reg_zero := (KernelTheory.law h.toValid).regular_zero
  reg_sup := fun _ _ => (KernelTheory.law h.toValid).regular_sup
  reg_of_charge_lt _ _ hb hc :=
    (KernelTheory.law h.toValid).regular_of_slot hb (F.charge_ne_top.mp hc.ne)
  cost_zero := (KernelTheory.law h.toValid).h_zero w
  cost_sup := (KernelTheory.law h.toValid).h_sup w
  cost_le B P hb hm := by
    apply ((KernelTheory.law h.toValid).h_le_charge hb hm).trans_eq
    have q := (PrSlotTheory.law h.toValid).charge_add B P 0 w
    rwa [zero_add, inf_eq_left.mpr hb] at q

private theorem layer (h : F.Seeded R) : ProfileLayerable F.Test where
  inf := fun _ _ hp hq => ⟨(KernelTheory.law h.toValid).regular_inf hp.regular hq.regular, hp.lsc.inf hq.lsc⟩
  sup := fun _ _ hp hq => ⟨(KernelTheory.law h.toValid).regular_sup hp.regular hq.regular, hp.lsc.sup hq.lsc⟩
  bump z _ hU _ _ hh hδ := by
    obtain ⟨V, hV, D, hD⟩ := (sep h one_pos).bump hU (add_pos hh hδ)
    obtain ⟨P, l, b, u, s, r, -⟩ := hD 0
    rw [Z.tau_zero, rt_one] at r
    exact ⟨P, ⟨r, l⟩, l, s, P.height_le_iff.mpr u,
      (lt_add_of_pos_right _ hδ).trans_le (b z (mem_of_mem_nhds hV))⟩

private theorem dense_test (h : F.Seeded R) : Dense {P | F.Test P} := by
  refine (sep h one_pos).dense_regular.mono ?_
  intro P hp
  change P.Lsc ∧ F.Regular P at hp
  exact ⟨hp.2, hp.1⟩

omit [PrSlotTheory] in
private theorem dist_ker_le (h : F.Prefull R) (w P Q) :
    dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * dist P Q := by
  apply ((KernelTheory.law h.toValid).dist_ker_le ..).trans_eq
  rw [h.haar, Intensity.δ_haar]

private theorem vis (h : F.Prefull R) {A} (K : Profile G → W.G.Cut)
    (host : ∀ P, W.Host A (K P))
    (reg : ∀ P, F.Regular P → W.Reg A (K P))
    (lip : ∀ P Q, dist (K P) (K Q) ≤ F.fam.ρ * dist P Q) (P) :
    W.Visible A (K P) := by
  refine ⟨host P, Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
  obtain ⟨Q, hQ, d⟩ := (dense_test h.toSeeded).exists_dist_lt P (div_pos hε h.ρ_pos)
  exact ⟨K Q, reg Q hQ.regular, (lip ..).trans_lt ((lt_div_iff₀' h.ρ_pos).mp d)⟩

private theorem lowCheap (h : F.Prefull R) (w) (P : Profile G) :
    W.Cheap (F.fam.T w) atTop (fun n => F.ker w (P.rt (Z.tau (-n)))) := by
  have a : W.Neutral (F.fam.T w) := h.rf.tape.neutral w
  refine tendsto_order.2 ⟨fun x hx => .of_forall (fun n => hx.trans_le (a.chargeDist_nonneg _)),
    fun ε hε => ?_⟩
  have hδ := div_pos (half_pos hε) h.ρ_pos
  have approx : ∀ᶠ n in atTop, ∃ Q,
      dist (F.ker w (P.rt (Z.tau (-n)))) (F.ker w Q) < ε/2 ∧
      F.h w Q ≤ ↑(ε/2 / F.fam.ρ : ℝ) := by
    rcases lt_or_ge 0 w with hw|hw
    · filter_upwards [(sep h.toSeeded hw).low P hδ] with n ⟨Q, d, c⟩
      exact ⟨Q, (dist_ker_le h ..).trans_lt ((lt_div_iff₀' h.ρ_pos).mp d), c⟩
    · have bot P : F.ker w P = ⊥ := by
        apply Cut.len_eq_zero.mp
        rw [h.interpolates, max_eq_right (sub_nonpos.mpr (hw.trans P.mass_nonneg)), mul_zero]
      exact .of_forall fun n => ⟨0, by simpa [bot] using half_pos hε, by
        rw [(KernelTheory.law h.toValid).h_zero]; exact_mod_cast hδ.le⟩
  filter_upwards [approx] with n ⟨Q, d, c⟩
  have r := F.h_ne_top.mp (c.trans_lt (EReal.coe_lt_top _)).ne
  apply (a.chargeDist_le _ r).trans_lt
  rw [(KernelTheory.law h.toValid).h_eq r, EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right h.ρ_pos] at c
  exact (add_lt_add_of_lt_of_le d c).trans_eq (add_halves ε)

private theorem approxLaw (h : F.Prefull R) : STLaw F where
  layerable := layer h.toSeeded
  dense := (dense_test h.toSeeded)
  visible w := vis h _ ((KernelTheory.law h.toValid).host_ker w) (fun _ r => (KernelTheory.law h.toValid).reg_ker r _) (dist_ker_le h w)
  visible_slotKer B w := vis h _ ((KernelTheory.law h.toValid).host_slotKer B w) (fun _ r => r.reg ..) (by
    intro P Q
    rw [(KernelTheory.law h.toValid).dist_slotKer, h.haar, Intensity.δ_haar]
    exact mul_le_mul_of_nonneg_left (dist_inf_right_le ..) h.ρ_pos.le)
  low := lowCheap h
  focus hw z _ hε := by
    obtain ⟨P, l, r, t, m, c⟩ := (sep h.toSeeded hw).focus z hε
    rw [h.haar, comass_haar] at c
    exact ⟨P, ⟨r, l⟩, t, m, c⟩

end

section
variable [EvalTheory] [KernelTheory] [CheapService]
  {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
  {U : Ultrafilter ℝ}

private theorem tapes (h : F.Seeded R) {w : ℝ} (hw : 0 < w) :
    TapeLaws w F.fam.ρ F.intensity (F.ker w) :=
  let hk := KernelTheory.law h.toValid
  { width_pos := hw
    ρ_pos := h.ρ_pos
    bot := Cut.len_bot
    sup := hk.ker_sup w
    lip := hk.dist_ker_le w
    frame := fun hB hP => hk.len_ker_of_le_box hP hB.le
    separate := fun B d => hk.separating B d hw }

private theorem kill (h : F.Seeded R) (r : R.Haar) (hU : U.toFilter ≤ atTop)
    {w : ℝ} (hw : 0 < w) :
    R.ExcessKill U w (fun P => len (F.ker w P) / F.fam.ρ) := by
  intro P hp hn
  have eq (z : Z G) : (∫ y, P (z / y) ∂(RadcomSt.rotSigma R U)) = P.mass := by
    let e := Homeomorph.divLeft z
    have c := hp.comp e.continuous
    have k := P.hasCompactSupport.comp_homeomorph e
    have v := tendsto_nhds_unique (vague_rotSigma R hU _ c k) ((r _ c k).mono_left hU)
    change (∫ y, P (z / y) ∂(RadcomSt.rotSigma R U)) = ∫ y, P (z / y) ∂kappa G at v
    rw [v, integral_div_left_eq_self]
    rfl
  obtain ⟨z, hz⟩ := hn
  change w < ∫ y, P (z / y) ∂(RadcomSt.rotSigma R U) at hz
  rw [eq] at hz
  have triple := tripleKill_of_cheap (tapes h hw) hU
    (fun _ => isOpen_rotExcess R U w) (CheapService.cheap h hU hw)
  have bottom := triple P P P hp hp hp (fun x _ => .inr (by rw [eq]; exact hz))
  rw [sup_idem, inf_idem] at bottom
  change len (F.ker w P) / F.fam.ρ = 0
  rw [bottom, Cut.len_bot, zero_div]

private theorem prefull (h : F.Seeded R) (r : R.Haar) : F.Prefull R := by
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have hU : U.toFilter ≤ atTop := Ultrafilter.of_le atTop
  have lip (w : ℝ) (hw : 0 < w) (P Q : Profile G) :
      |len (F.ker w P) / F.fam.ρ - len (F.ker w Q) / F.fam.ρ| ≤ F.intensity.δ P Q := by
    rw [← sub_div, abs_div, abs_of_pos h.ρ_pos, div_le_iff₀' h.ρ_pos]
    exact (abs_sub_le_d1 ..).trans ((tapes h hw).lip ..)
  obtain ⟨hh, _, hr⟩ := SeedC03.ST.haar_interpolation (R := R) (u := U)
    (r := fun w P => len (F.ker w P) / F.fam.ρ) (i := F.intensity)
    (rotSigma_time R hU) (fun _ hw => (tapes h hw).r_zero F.intensity.m_zero)
    (fun _ hw => (tapes h hw).r_nonneg) lip (fun _ hw => kill h r hU hw)
  refine ⟨h, r, hh, fun w P => ?_⟩
  rcases lt_or_ge 0 w with hw|hw
  · rw [← hr w hw P, mul_div_cancel₀ _ h.ρ_pos.ne']
  · rw [max_eq_right (sub_nonpos.mpr (hw.trans P.mass_nonneg)), mul_zero]
    exact le_antisymm
      ((len_mono ((KernelTheory.law h.toValid).host_ker w P).le).trans_eq
        ((h.rf.rank_T w).trans (by rw [max_eq_right hw, mul_zero])))
      (Cut.len_nonneg _)

end
end Conjectures.Bsd.UpgradeApprox
end

theorem Conjectures.Bsd.ClosureStUpgradeService : (∀ [Conjectures.Bsd.SeedC04.EvalTheory] [Conjectures.Bsd.RadcomProviders2.PhaseRF.KernelTheory] [Conjectures.Bsd.RadcomProviders2.PhaseRF.PrSlotTheory] [Conjectures.Bsd.RadcomMegaC04C06.CheapService], Conjectures.Bsd.RadcomMegaC04C06.UpgradeService) := by
  intro ev kernels slots cheap
  constructor
  · intro W _ S G F R h r
    exact Conjectures.Bsd.UpgradeApprox.prefull h r
  · intro W _ S G F R h
    exact Conjectures.Bsd.UpgradeApprox.approxLaw h
