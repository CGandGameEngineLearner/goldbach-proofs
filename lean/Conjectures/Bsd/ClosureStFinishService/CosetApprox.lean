import Conjectures.Bsd.ClosureStFinishService.KernelBase
import Conjectures.Bsd.ClosureStFinishService.RotationSigma

/-!
Factor measure, excess tapers, triple cover approximations, and frame independence.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
ST/Coset/{Approx, Frame}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.CosetApprox

open Set Function MeasureTheory Filter Topology
open scoped ENNReal symmDiff
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.ClosureStFinishService.CosetTopo
open Conjectures.Bsd.ClosureStFinishService.KernelBase
open Conjectures.Bsd.ClosureStFinishService.Sigma

variable {G : QGroup}

section Measure
variable {X : Type*} [MeasurableSpace X]

def factorMeasure (i : Intensity G) (c : Z G → X) (P : Profile G) : Measure X :=
  (i.μ.restrict P.hypo).map (fun y => c y.1)

instance (i : Intensity G) (c : Z G → X) (P : Profile G) :
    IsFiniteMeasure (factorMeasure i c P) := by
  have : IsFiniteMeasure (i.μ.restrict P.hypo) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (i.finite P)⟩
  unfold factorMeasure
  infer_instance

lemma factor_real (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    (P : Profile G) {A : Set X} (hA : MeasurableSet A) :
    (factorMeasure i c P).real A = i.m (P.piece (c ⁻¹' A)) := by
  have hm : Measurable (fun x : Z G × ℝ => c x.1) := hc.comp measurable_fst
  rw [factorMeasure, Measure.real, Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA), Intensity.m, Measure.real]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, Profile.mem_hypo, P.piece_apply (hc hA)]
  by_cases h : c x.1 ∈ A
  · simp [indicator, h]
  · simp [indicator, h]

lemma mass_two (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    (P : Profile G) {A : Set X} (hA : MeasurableSet A) :
    i.m (P.piece (c ⁻¹' A)) + i.m (P.piece (c ⁻¹' Aᶜ)) = i.m P := by
  rw [← factor_real i hc P hA, ← factor_real i hc P hA.compl,
    measureReal_add_measureReal_compl hA, factor_real i hc P MeasurableSet.univ]
  congr 1
  apply Profile.ext; intro x
  simp [P.piece_apply MeasurableSet.univ]

lemma δ_on (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    {P Q V : Profile G} (hp : P ≤ V) (hq : Q ≤ V) {F : Set X} (hF : MeasurableSet F)
    (he : ∀ z, c z ∈ F → P z = Q z) :
    i.δ P Q ≤ (factorMeasure i c V).real Fᶜ := by
  let W := V.piece (c ⁻¹' Fᶜ)
  have hj : P ⊔ Q ≤ P ⊓ Q ⊔ W := by
    intro z
    simp only [Profile.sup_apply, Profile.inf_apply]
    by_cases hz : c z ∈ F
    · simp [he z hz]
    · refine le_sup_of_le_right ?_
      rw [show W z = V z by
        unfold W
        rw [V.piece_apply (hc hF.compl), indicator_of_mem (show _ from hz)]]
      exact sup_le (hp z) (hq z)
  rw [intensity_δ_eq, factor_real i hc V hF.compl]
  change _ ≤ i.m W
  linarith [i.m_mono hj, i.m_sup_add_m_inf (P ⊓ Q) W, i.m_nonneg ((P ⊓ Q) ⊓ W)]

lemma extra_on (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    {P Q V W : Profile G} (hp : P ≤ V) (hq : Q ≤ W) (hvw : V ≤ W)
    {F : Set X} (hF : MeasurableSet F)
    (he : ∀ z, c z ∈ F → Q z ⊓ V z ≤ P z) :
    i.m (P ⊔ Q) - i.m P ≤ (factorMeasure i c V).real Fᶜ + (i.m W - i.m V) := by
  have h₁ : P ≤ (P ⊔ Q) ⊓ V := le_inf le_sup_left hp
  have h₂ : (P ⊔ Q) ⊔ V ≤ W := sup_le (sup_le (hp.trans hvw) hq) hvw
  have he' : i.δ P ((P ⊔ Q) ⊓ V) ≤ _ :=
    δ_on i hc hp inf_le_right hF (fun z hz =>
      le_antisymm (h₁ z) (by
        rw [Profile.inf_apply, Profile.sup_apply, inf_sup_right]
        exact sup_le inf_le_left (he z hz)))
  rw [intensity_δ_of_le i h₁] at he'
  linarith [i.m_mono h₂, i.m_sup_add_m_inf (P ⊔ Q) V]

end Measure

lemma slab_excess {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
    (marginal : MeasurePreserving Z.t σ volume)
    (P : Profile G) (z : Z G)
    {a b h w : ℝ} (hab : a ≤ b) (hw : w < (b - a) * h)
    (slab : ∀ y ∈ σ.support, (z / y).t ∈ Icc a b → P (z / y) = h) :
    w < ∫ y, P (z / y) ∂σ := by
  haveI : IsTopologicalGroup (Z G) := z_isTopologicalGroup G
  have hi : Integrable (fun y => P (z / y)) σ :=
    (P.pull (Homeomorph.divLeft z)).integrable' σ
  let S : Set (Z G) := Z.t ⁻¹' Icc (z.t - b) (z.t - a)
  have hm : MeasurableSet S := marginal.measurable measurableSet_Icc
  refine lt_of_lt_of_le ?_ (setIntegral_le_integral (s := S) hi
    (.of_forall fun y => P.nonneg _))
  have he : (fun y => P (z / y)) =ᵐ[σ.restrict S] fun _ => h := by
    filter_upwards [ae_restrict_of_ae Measure.support_mem_ae, ae_restrict_mem hm] with y hy hy'
    apply slab _ hy
    rw [z_t_div]
    exact ⟨le_sub_comm.mpr hy'.2, sub_le_comm.mpr hy'.1⟩
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul,
    marginal.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_real_Icc, sub_sub_sub_cancel_left, max_eq_left (sub_nonneg.mpr hab)]
  exact hw

lemma profile_taper {K S : Set (Z G)} (hK : IsCompact K) (hS : IsOpen S)
    (sub : K ⊆ S) {h : ℝ} (hh : 0 ≤ h) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧ tsupport P ⊆ S ∧ ∀ z ∈ K, P z = h := by
  obtain ⟨b, h1, hc, hs, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hS sub
  let f : Z G → ℝ := fun z => h * b z
  have cont : Continuous f := continuous_const.mul b.continuous
  have bound (z) : f z ≤ h := mul_le_of_le_one_right hh (hr z).2
  have supp : support f ⊆ support b := fun z hz bz => hz (by simp [f, bz])
  let P : Profile G :=
    ⟨f, fun z => mul_nonneg hh (hr z).1, cont.measurable, Profile.bddAbove_of_le _ bound,
      HasCompactSupport.mono hc supp⟩
  exact ⟨P, cont, bound, (closure_mono supp).trans hs, fun z hz => by
    change h * b z = h
    rw [show b z = 1 from h1 hz, mul_one]⟩

lemma inner_slab (B : Box) {h : ℝ} (hh : B.h < h) :
    ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ B.carrier ∧ B.mass < (b - a) * h := by
  have hpos : B.mass < (B.hi - 0 - (B.lo + 0)) * h := by
    rw [sub_zero, add_zero, mul_comm]
    exact mul_lt_mul_of_pos_right hh B.ell_pos
  have hlt : B.lo + 0 < B.hi - 0 := by simpa using B.lo_lt_hi
  have h₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B.lo + δ < B.hi - δ := mem_nhdsWithin_of_mem_nhds <|
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hlt
  have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B.mass < (B.hi - δ - (B.lo + δ)) * h :=
    mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hpos
  obtain ⟨δ, ⟨h₁, h₂⟩, hδ⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  exact ⟨_, _, h₁.le, Icc_subset_Ioo (lt_add_of_pos_right _ hδ) (sub_lt_self _ hδ), h₂⟩

lemma excess_taper {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
    (marginal : MeasurePreserving Z.t σ volume)
    {X : Type*} [TopologicalSpace X] {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z / y) = c z)
    (B : Box) {h : ℝ} (hh : B.h < h)
    {J U : Set X} (hJ : IsClosed J) (hU : IsOpen U) (sub : J ⊆ U) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧
      (∀ z, P z ≠ 0 → z.t ∈ B.carrier ∧ c z ∈ U) ∧
      (∀ z, c z ∈ J → B.mass < ∫ y, P (z / y) ∂σ) := by
  obtain ⟨a, b, hab, hs, hw⟩ := inner_slab B hh
  have hK := (z_isCompact_t (G := G) (isCompact_Icc (a := a) (b := b))).inter_right (hJ.preimage hc)
  have hS : IsOpen (Z.t ⁻¹' B.carrier ∩ c ⁻¹' U) :=
    (isOpen_Ioo.preimage Z.continuous_t).inter (hU.preimage hc)
  obtain ⟨P, hp, bound, supp, full⟩ := profile_taper hK hS
    (fun _ hz => ⟨hs hz.1, sub hz.2⟩) (B.h_nonneg.trans hh.le)
  refine ⟨P, hp, bound, fun _ hz => supp (subset_closure hz), ?_⟩
  exact fun z hz => slab_excess marginal P z hab hw fun y hy hy' =>
    full _ ⟨hy', show c (z / y) ∈ J by rw [inv y hy]; exact hz⟩

def TripleCover (σ : Measure (Z G)) (w : ℝ) (P Q R : Profile G) (S : Set (Z G)) : Prop :=
  ∀ z ∈ S,
    ((w < ∫ y, P (z / y) ∂σ) ∧ (w < ∫ y, Q (z / y) ∂σ)) ∨
    (w < ∫ y, R (z / y) ∂σ)

section Approx
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]

lemma mask_approx (marginal : MeasurePreserving Z.t σ volume)
    (i : Intensity G) {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z / y) = c z)
    (B : Box) {A J U : Set X} (hA : MeasurableSet A)
    (hJ : IsClosed J) (hU : IsOpen U) (sub : J ⊆ U) {ε : ℝ} (hε : 0 < ε)
    (loss : (factorMeasure i c B.profile).real (U \ A) ≤ ε / 2) :
    ∃ Q : Profile G, Continuous Q ∧
      i.m (B.profile.piece (c ⁻¹' A) ⊔ Q) - i.m (B.profile.piece (c ⁻¹' A)) ≤ ε ∧
      ∀ z, c z ∈ J → B.mass < ∫ y, Q (z / y) ∂σ := by
  let h := B.h + (ε / 2) / B.ell
  have hh : B.h < h := lt_add_of_pos_right _ (div_pos (half_pos hε) B.ell_pos)
  let D : Box := ⟨B.band, h, B.h_nonneg.trans hh.le⟩
  have growth : i.m D.profile - i.m B.profile = ε / 2 := by
    rw [intensity_m_profile, intensity_m_profile]
    change h * B.ell - B.h * B.ell = _
    rw [← sub_mul, show h - B.h = _ from add_sub_cancel_left ..,
      div_mul_cancel₀ _ B.ell_pos.ne']
  obtain ⟨Q, hQ, bound, supp, excess⟩ := excess_taper marginal hc inv B hh hJ hU sub
  have hle : Q ≤ D.profile := by
    intro z
    by_cases hz : Q z = 0
    · rw [hz]; exact D.profile.nonneg _
    · rw [D.profile_of_mem (supp z hz).1]; exact bound z
  refine ⟨Q, hQ, ?_, excess⟩
  have hm := hc.measurable hA
  refine (extra_on i hc.measurable (profile_piece_le B.profile) hle
    (Box.profile_mono (show B ≤ D from ⟨le_rfl, hh.le⟩))
    (hU.measurableSet.diff hA).compl ?_).trans ?_
  · intro z hz
    by_cases hq : Q z = 0
    · exact inf_le_left.trans (hq.le.trans (Profile.nonneg _ _))
    have ha : z ∈ c ⁻¹' A := by
      by_contra hn
      exact hz ⟨(supp z hq).2, hn⟩
    rw [Profile.piece_apply _ hm, indicator_of_mem ha]
    exact inf_le_right
  · rw [compl_compl, growth]; linarith

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]

private lemma open_pair (ν ν' : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ⊇ A, IsOpen U ∧ ν.real (U \ A) ≤ ε ∧ ν'.real (U \ A) ≤ ε := by
  obtain ⟨U, hUA, hU, -, h⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top (ν + ν') _)
    (ENNReal.ofReal_pos.mpr hε).ne'
  rw [add_apply] at h
  refine ⟨U, hUA, hU, ?_, ?_⟩ <;>
    rw [Measure.real, ← ENNReal.toReal_ofReal hε.le] <;>
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  · exact le_self_add.trans h.le
  · exact le_add_self.trans h.le

lemma cover_approx (marginal : MeasurePreserving Z.t σ volume)
    (i : Intensity G) {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z / y) = c z)
    {B D : Box} {w : ℝ} (hB : B.mass = w) (hD : D.mass = w)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := B.profile.piece (c ⁻¹' A)
    let Q₀ := D.profile.piece (c ⁻¹' A)
    let R₀ := B.profile.piece (c ⁻¹' Aᶜ)
    ∃ P Q R : Profile G, Continuous P ∧ Continuous Q ∧ Continuous R ∧
      i.m (P₀ ⊔ P) - i.m P₀ ≤ ε ∧
      i.m (Q₀ ⊔ Q) - i.m Q₀ ≤ ε ∧
      i.m (R₀ ⊔ R) - i.m R₀ ≤ ε ∧
      TripleCover σ w P Q R univ := by
  let ν := factorMeasure i c B.profile
  let ν' := factorMeasure i c D.profile
  obtain ⟨U, sU, hU, p, q⟩ := open_pair ν ν' hA (half_pos hε)
  obtain ⟨V, sV, hV, r, -⟩ := open_pair ν ν' hA.compl (half_pos hε)
  have cover : univ ⊆ U ∪ V := by simpa using union_subset_union sU sV
  obtain ⟨J, T, hJ, hT, sJ, sT, he⟩ := isCompact_univ.binary_compact_cover hU hV cover
  obtain ⟨P, hP, mP, xP⟩ := mask_approx marginal i hc inv B hA hJ.isClosed hU sJ hε p
  obtain ⟨Q, hQ, mQ, xQ⟩ := mask_approx marginal i hc inv D hA hJ.isClosed hU sJ hε q
  obtain ⟨R, hR, mR, xR⟩ := mask_approx marginal i hc inv B hA.compl hT.isClosed hV sT hε r
  refine ⟨P, Q, R, hP, hQ, hR, mP, mQ, mR, fun z _ => ?_⟩
  rcases he.subset (mem_univ (c z)) with hj | ht
  · exact .inl ⟨hB.symm.trans_lt (xP z hj), hD.symm.trans_lt (xQ z hj)⟩
  · exact .inr (hB.symm.trans_lt (xR z ht))

end Approx

/-! ### Frame independence & TripleKill -/

def TripleKill {L : Type*} [ValLat L] [OrderBot L]
    (σ : Measure (Z G)) (w : ℝ) (K : Profile G → L) : Prop :=
  ∀ (P Q R : Profile G), Continuous P → Continuous Q → Continuous R →
    TripleCover σ w P Q R (Z.t ⁻¹' Icc 0 1) → (K P ⊔ K Q) ⊓ K R = ⊥

def NegativeSep (w : ℝ) (cost : Profile G → EReal) : Prop :=
  ∀ ⦃J U : Set G⦄, IsCompact J → IsOpen U → J ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atBot, ∀ D : Box, D.ell = ℓ → D.lo = t → D.mass = w →
        ∃ P : Profile G, D.sector J ≤ P ∧ P ≤ D.sector U ∧ cost P ≤ ε

section Factor
variable {L : Type*} [ValLat L] [OrderBot L] [Strict L]
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
  (marginal : MeasurePreserving Z.t σ volume)
  {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
  (kill : TripleKill σ w K)
  {c : Z G → X} (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z / y) = c z)

include marginal laws kill hc inv

private lemma frame_le {A : Set X} (hA : MeasurableSet A)
    {B D : Box} (hB : B.mass = w) (hD : D.mass = w) :
    K (D.profile.piece (c ⁻¹' A)) ≤ K (B.profile.piece (c ⁻¹' A)) := by
  refine le_of_triple (laws.le_total _) (laws.le_total _)
    (laws.le_total (B.profile.piece (c ⁻¹' Aᶜ))) ?_ ?_
  · rw [laws.total i.m_zero, laws.bot,
      laws.frame hB (profile_piece_le _),
      laws.frame hB (profile_piece_le _)]
    have h := mass_two i hc.measurable B.profile hA
    rw [intensity_m_profile, hB] at h
    rw [← mul_add, add_zero]
    exact le_of_eq (congrArg (ρ * ·) (by linarith))
  · refine triple_limit _ _ _ (fun ε hε => ?_)
    obtain ⟨P, Q, R, hP, hQ, hR, mP, mQ, mR, cover⟩ :=
      cover_approx marginal i hc inv hB hD hA (div_pos hε laws.ρ_pos)
    exact ⟨K P, K Q, K R,
      (laws.gap_le (intensity_δ_of_le i) ..).trans ((le_div_iff₀' laws.ρ_pos).mp mP),
      (laws.gap_le (intensity_δ_of_le i) ..).trans ((le_div_iff₀' laws.ρ_pos).mp mQ),
      (laws.gap_le (intensity_δ_of_le i) ..).trans ((le_div_iff₀' laws.ρ_pos).mp mR),
      kill P Q R hP hQ hR (fun z _ => cover z trivial)⟩

lemma frame_eq {A : Set X} (hA : MeasurableSet A)
    {B D : Box} (hB : B.mass = w) (hD : D.mass = w) :
    K (B.profile.piece (c ⁻¹' A)) = K (D.profile.piece (c ⁻¹' A)) :=
  le_antisymm
    (frame_le marginal laws kill hc inv hA hD hB)
    (frame_le marginal laws kill hc inv hA hB hD)

lemma factorMeasure_eq {B D : Box} (hB : B.mass = w) (hD : D.mass = w) :
    factorMeasure i c B.profile = factorMeasure i c D.profile := by
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← Measure.real_def, ← Measure.real_def,
    factor_real i hc.measurable _ hA, factor_real i hc.measurable _ hA]
  have e := congrArg len (frame_eq marginal laws kill hc inv hA hB hD)
  rw [laws.frame hB (profile_piece_le _),
    laws.frame hD (profile_piece_le _)] at e
  exact sub_right_injective (mul_left_cancel₀ laws.ρ_pos.ne' e)

lemma cheap_approx {cost : Profile G → EReal} (sep : NegativeSep w cost)
    {A : Set X} (hA : MeasurableSet A) {B : Box} (hB : B.mass = w) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, d1 (K (B.profile.piece (c ⁻¹' A))) (K P) < ε ∧ cost P ≤ ε := by
  obtain ⟨F, sF, F', sF', hF, hF', loss⟩ :=
    two_cores (factorMeasure i c B.profile) hA (div_pos hε laws.ρ_pos)
  obtain ⟨J, U, hJ, hU, sJ, δ, hδ, freq⟩ :=
    negative_collar marginal hc inv hF hF' (disjoint_compl_right.mono sF sF')
  obtain ⟨ℓ, hℓ, narrow, small, low⟩ :
      ∃ ℓ, 0 < ℓ ∧ ℓ ≤ δ ∧ ℓ ≤ 0.54 ∧
        (∀ᶠ t in atBot, ∀ D : Box, D.ell = ℓ → D.lo = t → D.mass = w →
          ∃ P, D.sector J ≤ P ∧ P ≤ D.sector U ∧ cost P ≤ ε) := by
    apply Eventually.exists (f := 𝓝[>] 0)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show (0 : ℝ) < 0.54 by norm_num)),
      sep hJ hU sJ] with ℓ a b d h
    exact ⟨a, b, d, h ε hε⟩
  obtain ⟨t, collar, low⟩ := (freq.and_eventually low).exists
  let D : Box := ⟨Band.ofEll t ℓ hℓ small, w / ℓ, (div_pos laws.width_pos hℓ).le⟩
  have hell : D.ell = ℓ := Band.ell_ofEll t ℓ hℓ small
  have hD : D.mass = w := by
    rw [Box.mass, hell]
    exact div_mul_cancel₀ _ hℓ.ne'
  obtain ⟨P, lo, hi, cheap⟩ := low D hell rfl hD
  refine ⟨P, ?_, cheap⟩
  rw [frame_eq marginal laws kill hc inv hA hB hD]
  refine (laws.lip ..).trans_lt ((lt_div_iff₀' laws.ρ_pos).mp ?_)
  rw [factorMeasure_eq marginal laws kill hc inv hB hD] at loss
  have hm := hc.measurable hA
  have hp := hi.trans (D.sector_le_profile U)
  have hq := profile_piece_le D.profile (S := c ⁻¹' A)
  refine (δ_on i hc.measurable hq hp (hF.union hF').measurableSet ?_).trans_lt loss
  intro z hz
  by_cases hd : z ∈ D.strip
  swap
  · have e := D.profile_of_notMem hd
    exact le_antisymm ((hq z).trans (e.trans_le (P.nonneg z)))
      ((hp z).trans (e.trans_le (Profile.nonneg _ _)))
  obtain ⟨h₁, h₂⟩ := collar z ⟨hd.1, hd.2.trans_le (add_le_add_right narrow _)⟩
  rw [Profile.piece_apply _ hm]
  rcases hz with hf | hf
  · rw [indicator_of_mem (show z ∈ c ⁻¹' A from sF hf)]
    refine le_antisymm (le_trans ?_ (lo z)) (hp z)
    rw [D.profile_of_mem hd, D.sector_apply hJ.measurableSet,
      indicator_of_mem (show z ∈ D.strip ∩ Z.g ⁻¹' J from ⟨hd, h₁ hf⟩)]
  · rw [indicator_of_notMem (show z ∉ c ⁻¹' A from sF' hf)]
    refine le_antisymm (P.nonneg z) ((hi z).trans ?_)
    rw [D.sector_apply hU.measurableSet,
      indicator_of_notMem (show z ∉ D.strip ∩ Z.g ⁻¹' U from fun h => h₂ hf h.2)]

end Factor

private lemma box_le (I : Band) (b d : Profile G)
    (cover : ∀ z ∈ I.strip, b z = 1 ∨ d z = 1) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ((I.translate t).box r).profile ≤
      (b.rt (Z.tau t)).scale r ⊔ (d.rt (Z.tau t)).scale r := by
  intro z
  by_cases hz : z ∈ ((I.translate t).box r).strip
  · rw [Box.profile_of_mem _ hz, Band.h_box_of_nonneg _ hr.le, Profile.sup_apply,
      Profile.scale_apply_of_nonneg _ hr.le, Profile.scale_apply_of_nonneg _ hr.le,
      Profile.rt_apply, Profile.rt_apply]
    have h : z * (Z.tau t)⁻¹ ∈ I.strip := by
      change (z * (Z.tau t)⁻¹).t ∈ Ioo I.lo I.hi
      change z.t ∈ Ioo (I.lo + t) (I.hi + t) at hz
      rw [z_t_mul, z_t_inv]
      exact ⟨lt_sub_iff_add_lt.mpr hz.1, sub_lt_iff_lt_add.mpr hz.2⟩
    rcases cover _ h with e | e
    · rw [e, mul_one]; exact le_sup_left
    · rw [e, mul_one]; exact le_sup_right
  · exact (Box.profile_of_notMem _ hz).trans_le (Profile.nonneg _ _)

lemma tripleKill_of_cheap {L : Type*} [ValLat L] [OrderBot L] [Strict L]
    {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
    {B : EvalBase} {R : Rotation B G} {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
    (hopen : ∀ P : Profile G, Continuous P → IsOpen (rotExcess R U w P))
    (cheap : rotCheap R U w (fun P => len (K P) / ρ)) :
    TripleKill (rotSigma R U) w K := by
  intro P Q S hP hQ hS cover
  have compact : IsCompact ((Z.t : Z G → ℝ) ⁻¹' Icc 0 1) := z_isCompact_t isCompact_Icc
  have ho := (hopen _ hP).inter (hopen _ hQ)
  obtain ⟨C, D, hC, hD, sC, sD, eq⟩ :=
    compact.binary_compact_cover ho (hopen _ hS) (fun z hz => cover z hz)
  obtain ⟨b, -, hb, sb, b1⟩ := profile_taper hC ho sC zero_le_one
  obtain ⟨d, -, hd, sd, d1⟩ := profile_taper hD (hopen _ hS) sD zero_le_one
  let I : Band := ⟨0, 0.5, by norm_num, by norm_num⟩
  have full : ∀ z ∈ I.strip, b z = 1 ∨ d z = 1 := by
    intro z hz
    have hm : z.t ∈ Icc 0 1 := ⟨hz.1.le, hz.2.le.trans (by norm_num [I])⟩
    exact (eq.subset (mem_preimage.mpr hm)).imp (b1 z) (d1 z)
  refine thin_exhaust ((K P ⊔ K Q) ⊓ K S)
    (fun r t => K ((I.translate t).box r).profile)
    I.ell_pos (div_pos laws.width_pos I.ell_pos) ?_ ?_
  · intro n r hr hnr t ht
    refine laws.separate (fun j => (I.translate (t j)).box r) ?_ ?_
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hij | hji
      · left
        change I.hi + t i ≤ I.lo + t j
        linarith [show t i + (I.hi - I.lo) ≤ t j from ht i j hij]
      · right
        change I.hi + t j ≤ I.lo + t i
        linarith [show t j + (I.hi - I.lo) ≤ t i from ht j i hji]
    · simp [Box.mass, hr.le, ← mul_assoc, hnr, I.ell_pos.ne']
  · intro ε hε
    have hδ : 0 < ε / ρ / 3 := div_pos (div_pos hε laws.ρ_pos) (by norm_num)
    filter_upwards [self_mem_nhdsWithin,
      cheap P hP b hb (sb.trans inter_subset_left) _ hδ,
      cheap Q hQ b hb (sb.trans inter_subset_right) _ hδ,
      cheap S hS d hd sd _ hδ] with r hr gp gq gs
    refine Frequently.filter_mono ?_ hU
    apply Eventually.frequently
    filter_upwards [gp, gq, gs] with t hp hq hs
    refine (gap_anti_right _ (laws.anti (box_le I b d full t hr))).trans ?_
    rw [laws.sup]
    refine (triple_gap ..).trans ?_
    rw [← div_le_div_iff_of_pos_right laws.ρ_pos, add_div, add_div,
      laws.gap_div, laws.gap_div, laws.gap_div]
    refine (add_le_add (add_le_add hp hq) hs).trans ?_
    exact le_of_eq (by ring)

end Conjectures.Bsd.ClosureStFinishService.CosetApprox
