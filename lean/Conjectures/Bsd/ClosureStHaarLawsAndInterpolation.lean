import Mathlib
import Conjectures.Bsd.ClosureExportRadcomStFoundation

noncomputable section

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology symmDiff

namespace Conjectures.Bsd.StHaarAux

open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomSt

private lemma continuous_z_mk {G : QGroup} {ι : Type*} [TopologicalSpace ι]
    {t : ι → ℝ} {g : ι → G} (ht : Continuous t) (hg : Continuous g) :
    Continuous (fun x => (Z.mk (t x) (g x) : Z G)) :=
  (Z.equivProd (G := G)).symm.continuous.comp (ht.prodMk hg)

private lemma z_t_inv {G : QGroup} (z : Z G) : z⁻¹.t = -z.t := rfl
private lemma z_g_inv {G : QGroup} (z : Z G) : z⁻¹.g = z.g⁻¹ := rfl

private lemma z_ext {G : QGroup} {z w : Z G} (ht : z.t = w.t) (hg : z.g = w.g) : z = w := by
  cases z; cases w; congr

private lemma isTopologicalGroup_Z (G : QGroup) : IsTopologicalGroup (Z G) where
  continuous_mul := continuous_z_mk
    ((Z.continuous_t.comp continuous_fst).add (Z.continuous_t.comp continuous_snd))
    ((Z.continuous_g.comp continuous_fst).mul (Z.continuous_g.comp continuous_snd))
  continuous_inv := continuous_z_mk Z.continuous_t.neg Z.continuous_g.inv

private lemma qgroup_haar_isMulRightInvariant (G : QGroup) :
    (QGroup.haar G).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  let μ := QGroup.haar G
  let ν := μ.map (· * g)
  have : ν.IsMulLeftInvariant := ⟨fun h => by
    change (μ.map (· * g)).map (h * ·) = μ.map (· * g)
    rw [map_map (measurable_const_mul h) (measurable_mul_const g)]
    have hc : ((h * ·) ∘ (· * g)) = (· * g) ∘ (h * ·) := funext fun x => (mul_assoc h x g).symm
    rw [hc, ← map_map (measurable_mul_const g) (measurable_const_mul h),
      (measurePreserving_mul_left μ h).map_eq]⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let c := ν.haarScalarFactor μ
  have h : ν = c • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have hc : (1 : NNReal) = c := by
    have hu := congrArg (fun ρ : Measure G => ρ univ) h
    simp only [ν, map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      measure_univ, smul_apply] at hu
    simpa [NNReal.smul_def] using hu
  exact h.trans (by rw [← hc, one_smul])

private lemma qgroup_haar_isInvInvariant (G : QGroup) :
    (QGroup.haar G).IsInvInvariant := by
  let := qgroup_haar_isMulRightInvariant G
  refine ⟨?_⟩
  let μ := QGroup.haar G
  let ν := μ.inv
  have : ν.IsMulLeftInvariant := ⟨fun h => by
    change (μ.map Inv.inv).map (h * ·) = μ.map Inv.inv
    rw [map_map (measurable_const_mul h) measurable_inv]
    have hc : ((h * ·) ∘ Inv.inv) = Inv.inv ∘ (· * h⁻¹) :=
      funext fun x => by simp [mul_inv_rev]
    rw [hc, ← map_map measurable_inv (measurable_mul_const h⁻¹),
      (measurePreserving_mul_right μ h⁻¹).map_eq]⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let c := ν.haarScalarFactor μ
  have h : ν = c • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have hc : (1 : NNReal) = c := by
    have hu := congrArg (fun ρ : Measure G => ρ univ) h
    simp only [ν, Measure.inv_apply, inv_univ, measure_univ, smul_apply] at hu
    simpa [NNReal.smul_def] using hu
  exact h.trans (by rw [← hc, one_smul])

private lemma kappa_isHaar (G : QGroup) : (kappa G).IsHaarMeasure := by
  let := isTopologicalGroup_Z G
  refine
    { toIsOpenPosMeasure :=
        (Z.equivProd (G := G)).symm.continuous.isOpenPosMeasure_map
          (Z.equivProd (G := G)).symm.surjective
      lt_top_of_isCompact := fun K hK => hK.measure_lt_top
      map_mul_left_eq_self := fun z => ?_ }
  have h := ((kappa_fromProd G).comp
    (((measurePreserving_add_left (volume : Measure ℝ) z.t).prod
      (measurePreserving_mul_left (QGroup.haar G) z.g)).comp (kappa_toProd G))).map_eq
  convert h using 2
  funext x
  cases x
  rfl

private lemma kappa_isInvInvariant (G : QGroup) : (kappa G).IsInvInvariant := by
  let := isTopologicalGroup_Z G
  let := qgroup_haar_isInvInvariant G
  refine ⟨?_⟩
  have h := ((kappa_fromProd G).comp
    (((volume : Measure ℝ).measurePreserving_neg.prod
      (QGroup.haar G).measurePreserving_inv).comp (kappa_toProd G))).map_eq
  change (kappa G).map Inv.inv = kappa G
  convert h using 2
  funext x
  cases x
  rfl

private lemma eq_of_le_of_marginal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {ρ : Measure β} {f : α → β} [SigmaFinite ρ]
    (hm : MeasurePreserving f μ ρ) (hn : MeasurePreserving f ν ρ) (h : μ ≤ ν) : μ = ν := by
  let s i := f ⁻¹' spanningSets ρ i
  have hs : ⋃ i, s i = univ := by simp [s, ← preimage_iUnion]
  rw [← restrict_univ (μ := μ), ← restrict_univ (μ := ν), ← hs, restrict_iUnion_congr]
  intro i
  have ht := (measurableSet_spanningSets ρ i).nullMeasurableSet (μ := ρ)
  have : IsFiniteMeasure (μ.restrict (s i)) := ⟨by
    rw [restrict_apply_univ, hm.measure_preimage ht]
    exact measure_spanningSets_lt_top ..⟩
  exact Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono (Subset.refl _) h)
    (by rw [restrict_apply_univ, restrict_apply_univ, hm.measure_preimage ht, hn.measure_preimage ht])

private lemma locallyFinite_of_marginal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β] {μ : Measure α} {ρ : Measure β} {f : α → β}
    [IsLocallyFiniteMeasure ρ] (hf : Continuous f) (hm : MeasurePreserving f μ ρ) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  obtain ⟨s, hs, hs'⟩ := ρ.finiteAt_nhds (f x)
  exact ⟨_, hf.continuousAt hs, lt_of_le_of_lt (hm.measure_preimage_le s) hs'⟩

private abbrev age : Measure ℝ := volume.restrict (Ici 0)

private lemma age_Iio (a : ℝ) : age (Iio a) = ENNReal.ofReal a := by
  rw [age, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ici, Real.volume_Ico, sub_zero]

private def under {G : QGroup} (L : Measure (Z G × ℝ)) (a : ℝ) : Measure (Z G) :=
  (L.restrict (Prod.snd ⁻¹' Iio a)).map Prod.fst

private lemma under_apply {G : QGroup} (L : Measure (Z G × ℝ)) (a : ℝ)
    {s : Set (Z G)} (hs : MeasurableSet s) :
    under L a s = L (s ×ˢ Iio a) := by
  rw [under, map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  rfl

private lemma under_marginal {G : QGroup} {L : Measure (Z G × ℝ)}
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2)) L (volume.prod age)) (a : ℝ) :
    MeasurePreserving Z.t (under L a) (ENNReal.ofReal a • volume) := by
  refine ⟨Z.measurable_t, ?_⟩
  ext s hs
  rw [map_apply Z.measurable_t hs, under_apply L a (Z.measurable_t hs)]
  change L ((fun p : Z G × ℝ => (p.1.t, p.2)) ⁻¹' (s ×ˢ Iio a)) = _
  rw [hL.measure_preimage (hs.prod measurableSet_Iio).nullMeasurableSet, prod_prod,
    age_Iio, smul_apply, smul_eq_mul, mul_comm]

private lemma under_eq {G : QGroup} {θ : Measure (Z G)} {L : Measure (Z G × ℝ)}
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2)) L (volume.prod age))
    (hθ : MeasurePreserving Z.t θ volume)
    (hdom : ∀ f : Z G → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      (∫⁻ z, ENNReal.ofReal (f z) ∂θ) ≤ L {p | p.2 ∈ Ico 0 (f p.1)})
    (a : ℝ) : ENNReal.ofReal a • θ = under L a := by
  let := isTopologicalGroup_Z G
  let b := Real.toNNReal a
  have hL' : MeasurePreserving Z.t (under L a) (b • volume) := under_marginal hL a
  have hθ' := hθ.smul_measure b
  let := locallyFinite_of_marginal Z.continuous_t hL'
  let := locallyFinite_of_marginal Z.continuous_t hθ'
  apply eq_of_le_of_marginal hθ' hL'
  intro s
  rw [s.measure_eq_iInf_isOpen (under L a)]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => (measure_mono hs).trans ?_
  rcases le_or_gt a 0 with ha | ha
  · have hb : b = 0 := Real.toNNReal_of_nonpos ha
    simp [hb]
  rw [under_apply L a hU.measurableSet, hU.measure_eq_iSup_isCompact (b • θ)]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨p, hpK, hpU, hpC, hp⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right.mono_left hKU)
  let f : Z G → ℝ := fun z => a * p z
  calc
    (b • θ) K = ENNReal.ofReal a * θ K := rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂θ := by
      rw [← lintegral_indicator_const hK.measurableSet]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ K
      · simp [f, hz, show p z = 1 from hpK hz]
      · simp [hz]
    _ ≤ L {w | w.2 ∈ Ico 0 (f w.1)} :=
      hdom f (continuous_const.mul p.continuous) hpC.mul_left
        (fun z => mul_nonneg ha.le (hp z).1)
    _ ≤ L (U ×ˢ Iio a) := by
      apply measure_mono
      rintro ⟨z, u⟩ ⟨hu, hlt⟩
      change u < a * p z at hlt
      refine ⟨?_, hlt.trans_le (mul_le_of_le_one_right ha.le (hp z).2)⟩
      by_contra hn
      rw [show p z = 0 from hpU hn, mul_zero] at hlt
      exact hlt.not_ge hu

private lemma joint_eq {G : QGroup} {θ : Measure (Z G)} {L : Measure (Z G × ℝ)}
    (hθ : MeasurePreserving Z.t θ volume)
    (h : ∀ a : ℝ, ENNReal.ofReal a • θ = under L a) :
    L = θ.prod age := by
  let := hθ.sigmaFinite
  let s : age.FiniteSpanningSetsIn (range Iio) := {
    set := fun n => Iio (n : ℝ)
    set_mem := fun _ => mem_range_self _
    finite := fun _ => by rw [age_Iio]; finiteness
    spanning := eq_univ_of_forall fun x => by
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hn⟩
  }
  symm
  refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    (borel_eq_generateFrom_Iio ℝ).symm MeasurableSpace.isPiSystem_measurableSet isPiSystem_Iio
    θ.toFiniteSpanningSetsIn s ?_
  rintro U hU _ ⟨a, rfl⟩
  rw [← under_apply L a hU, ← h, age_Iio, mul_comm]
  rfl

private lemma kappa_unique {G : QGroup} {θ : Measure (Z G)}
    (hθ_inv : θ.IsMulLeftInvariant) (hθ : MeasurePreserving Z.t θ volume) :
    θ = kappa G := by
  let := isTopologicalGroup_Z G
  let := kappa_isHaar G
  let := hθ_inv
  let := locallyFinite_of_marginal Z.continuous_t hθ
  let c := θ.haarScalarFactor (kappa G)
  have h : θ = c • kappa G := Measure.isMulLeftInvariant_eq_smul θ (kappa G)
  have hscale : (volume : Measure ℝ) = c • volume := by
    calc
      (volume : Measure ℝ) = θ.map Z.t := hθ.map_eq.symm
      _ = (c • kappa G).map Z.t := by rw [← h]
      _ = c • volume := by rw [Measure.map_smul _ Z.measurable_t.aemeasurable, (kappa_time G).map_eq]
  have hc : (1 : ℝ≥0∞) = c := by
    simpa using congrArg (fun μ : Measure ℝ => μ (Ico 0 1)) hscale
  have hc' : (1 : NNReal) = c := by exact_mod_cast hc
  exact h.trans (by rw [← hc', one_smul])

private theorem haar_laws_proof : HaarLaws := by
  intro G L hL σ hm hdom
  let := isTopologicalGroup_Z G
  let := kappa_isInvInvariant G
  let Θ : Z G → Measure (Z G) := fun z => σ.map (fun y => z * y⁻¹)
  have htime : ∀ z, MeasurePreserving Z.t (Θ z) volume := by
    intro z
    refine ⟨Z.measurable_t, ?_⟩
    dsimp only [Θ]
    rw [map_map Z.measurable_t (by fun_prop)]
    exact ((measurePreserving_add_left (volume : Measure ℝ) z.t).comp
      ((volume : Measure ℝ).measurePreserving_neg.comp hm)).map_eq
  have hslice : ∀ z a, ENNReal.ofReal a • Θ z = under L a := by
    intro z a
    apply under_eq hL (htime z)
    intro f hf hfc hfn
    dsimp only [Θ]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    exact hdom f hf hfc hfn z
  have hone : ∀ z, Θ z = under L 1 := fun z => by simpa using hslice z 1
  have hinv : (Θ 1).IsMulLeftInvariant := by
    constructor
    intro z
    calc
      (Θ 1).map (z * ·) = Θ z := by
        simp [Θ, map_map (measurable_const_mul z) measurable_inv, Function.comp_def]
      _ = Θ 1 := (hone z).trans (hone 1).symm
  have hk : Θ 1 = kappa G := kappa_unique hinv (htime 1)
  refine ⟨hk ▸ joint_eq (htime 1) (hslice 1), ?_⟩
  calc
    σ = (Θ 1).map (·⁻¹) := by simp [Θ, map_map measurable_inv measurable_inv]
    _ = kappa G := by rw [hk, (kappa G).measurePreserving_inv.map_eq]

private lemma intensity_ext {G : QGroup} {i j : Intensity G} (h : i.μ = j.μ) : i = j := by
  cases i; cases j; congr

private lemma intensity_δ_eq {G : QGroup} (i : Intensity G) (P Q : Profile G) :
    i.δ P Q = i.m (P ⊔ Q) - i.m (P ⊓ Q) := by
  unfold Intensity.δ Intensity.m
  rw [symmDiff_eq_sup_sdiff_inf]
  change i.μ.real ((P.hypo ∪ Q.hypo) \ (P.hypo ∩ Q.hypo)) = _
  rw [← Profile.hypo_sup, ← Profile.hypo_inf,
    measureReal_sdiff (Profile.hypo_mono (inf_le_left.trans le_sup_left))
      (Profile.measurableSet_hypo _) (i.finite _)]

private lemma intensity_δ_of_le {G : QGroup} (i : Intensity G) {P Q : Profile G} (h : P ≤ Q) :
    i.δ P Q = i.m Q - i.m P := by
  rw [intensity_δ_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]

private lemma integral_haar_hypo_one {G : QGroup} (P : Profile G) :
    (Intensity.haar G).m P = P.mass := by
  classical
  have hi : Integrable (P.hypo.indicator (fun _ => (1 : ℝ)))
      ((kappa G).prod (volume.restrict (Ici 0))) :=
    ((Intensity.haar G).integrableOn_hypo P continuous_const).integrable_indicator
      P.measurableSet_hypo
  unfold Intensity.m Profile.mass
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator P.measurableSet_hypo,
    Intensity.μ_haar, integral_prod _ hi]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he : (fun u => P.hypo.indicator (fun _ => (1 : ℝ)) (z, u)) =
      (Ico 0 (P z)).indicator (fun _ => (1 : ℝ)) := by
    funext u; simp [indicator]
  dsimp only
  rw [he, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr Ico_subset_Ici_self, ← Measure.real_def, Real.volume_real_Ico,
    sub_zero, max_eq_left (P.nonneg z)]

private lemma dist_eq_mass_sup_sub_mass_inf {G : QGroup} (P Q : Profile G) :
    dist P Q = (P ⊔ Q).mass - (P ⊓ Q).mass := by
  rw [dist_comm, Profile.dist_eq, Profile.mass, Profile.mass,
    ← integral_sub (P ⊔ Q).integrable (P ⊓ Q).integrable]
  simp only [Profile.sup_apply, Profile.inf_apply, max_sub_min_eq_abs]

private lemma intensity_δ_haar {G : QGroup} (P Q : Profile G) :
    (Intensity.haar G).δ P Q = dist P Q := by
  rw [intensity_δ_eq, integral_haar_hypo_one, integral_haar_hypo_one,
    dist_eq_mass_sup_sub_mass_inf]

private lemma mass_zero {G : QGroup} : (0 : Profile G).mass = 0 := integral_zero _ _

private lemma mass_add {G : QGroup} (P Q : Profile G) : (P + Q).mass = P.mass + Q.mass :=
  integral_add P.integrable Q.integrable

private lemma mass_sub {G : QGroup} {P Q : Profile G} (h : Q ≤ P) :
    (P - Q).mass = P.mass - Q.mass :=
  eq_sub_of_add_eq (by rw [← mass_add, tsub_add_cancel_of_le h])

private lemma mass_scale_of_nonneg {G : QGroup} (P : Profile G) {a : ℝ} (ha : 0 ≤ a) :
    (P.scale a).mass = a * P.mass := by
  change ∫ z, max 0 a * P z ∂kappa G = a * ∫ z, P z ∂kappa G
  rw [max_eq_right ha, integral_const_mul]

private lemma dist_eq_mass_sub_of_le {G : QGroup} {P Q : Profile G} (h : Q ≤ P) :
    dist P Q = P.mass - Q.mass := by
  rw [dist_eq_mass_sup_sub_mass_inf, sup_eq_left.mpr h, inf_eq_right.mpr h]

private lemma dist_zero {G : QGroup} (P : Profile G) : dist P 0 = P.mass := by
  rw [dist_eq_mass_sub_of_le zero_le, mass_zero, sub_zero]

private lemma continuous_mass {G : QGroup} : Continuous (Profile.mass (G := G)) := by
  simpa only [dist_zero, id_eq] using
    (continuous_id.dist (continuous_const (y := (0 : Profile G))))

private lemma dense_continuous {G : QGroup} : Dense {P : Profile G | Continuous P} := by
  rw [Metric.dense_iff]
  intro P ε hε
  obtain ⟨f, hf, hPf, hc, hi⟩ :=
    P.integrable.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let Q : Profile G :=
    ⟨fun z => |f z|, fun _ => abs_nonneg _, hc.abs.measurable,
      hc.abs.bddAbove_range_of_hasCompactSupport hf.abs, hf.abs⟩
  refine ⟨Q, ?_, hc.abs⟩
  rw [Metric.mem_ball, dist_comm, Profile.dist_eq]
  refine lt_of_le_of_lt (le_trans ?_ hPf) (half_lt_self hε)
  refine integral_mono (P.integrable.sub Q.integrable).abs (P.integrable.sub hi).norm (fun z => ?_)
  simpa only [abs_of_nonneg (P.nonneg z), Real.norm_eq_abs] using
    abs_abs_sub_abs_le_abs_sub (P z) (f z)

private lemma mass_pos_of_continuous {G : QGroup} {P : Profile G} (h : Continuous P)
    (hne : P ≠ 0) : 0 < P.mass := by
  let := isTopologicalGroup_Z G
  let := kappa_isHaar G
  apply (integral_pos_iff_support_of_nonneg P.nonneg P.integrable).mpr
  have ho : IsOpen (Function.support P) := by
    have hs : Function.support P = P.toFun ⁻¹' Ioi 0 := Set.ext fun _ => P.mem_support
    rw [hs]
    exact isOpen_Ioi.preimage h
  apply ho.measure_pos (kappa G)
  by_contra h'
  exact hne (Profile.ext fun z => not_not.mp (fun hz => h' ⟨z, hz⟩))

private lemma exists_profile_mass (G : QGroup) {a : ℝ} (ha : 0 ≤ a) :
    ∃ P : Profile G, Continuous P ∧ P.mass = a := by
  obtain ⟨p, h1, _, hc, hb⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z G)))
      isClosed_empty (by simp)
  let P : Profile G := ⟨p, fun z => (hb z).1, p.continuous.measurable,
    Profile.bddAbove_of_le _ (fun z => (hb z).2), hc⟩
  have hp : Continuous P := p.continuous
  have hne : P ≠ 0 := by
    have h1' : P 1 = 1 := h1 rfl
    intro h0
    simp [h0] at h1'
  have hm : 0 < P.mass := mass_pos_of_continuous hp hne
  exact ⟨P.scale (a / P.mass), continuous_const.mul hp, by
    rw [mass_scale_of_nonneg _ (div_nonneg ha hm.le), div_mul_cancel₀ _ hm.ne']⟩

private lemma rotSigma_locallyFinite {B : EvalBase} {G : QGroup}
    (R : Rotation B G) (U : Ultrafilter ℝ) :
    IsFiniteMeasureOnCompacts (rotSigma R U) := by
  unfold rotSigma
  split
  · next h => exact h.choose_spec.1
  · infer_instance

private def pullProfile {G : QGroup} (P : Profile G) (e : Z G ≃ₜ Z G) : Profile G where
  toFun z := P (e z)
  nonneg _ := P.nonneg _
  measurable := P.measurable.comp e.continuous.measurable
  bddAbove := Profile.bddAbove_of_le P.height (fun _ => P.le_height _)
  hasCompactSupport := P.hasCompactSupport.comp_homeomorph e

private theorem haar_interpolation_proof : HaarInterpolation.{0} := by
  intro B G R U i r marginal zero nonneg lip kill
  let := isTopologicalGroup_Z G
  let := kappa_isHaar G
  let := kappa_isInvInvariant G
  let := rotSigma_locallyFinite R U
  have lower : ∀ w, 0 < w → ∀ P, w - i.m P ≤ r w P := by
    intro w hw P
    have hl := lip w hw 0 P
    rw [intensity_δ_of_le i zero_le, i.m_zero, zero w hw, abs_le] at hl
    linarith
  have bound : ∀ (P : Profile G), Continuous P → ∀ z : Z G,
      (∫ y, P (z / y) ∂(rotSigma R U)) ≤ i.m P := by
    intro P hp z
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := exists_between h
    have hw0 := (i.m_nonneg _).trans_lt hw
    exact (kill w hw0 P hp ⟨z, hw'⟩).not_gt
      ((sub_pos.mpr hw).trans_le (lower w hw0 P))
  have laws : i = Intensity.haar G ∧ rotSigma R U = kappa G := by
    refine And.imp (fun h => intensity_ext h) id
      (haar_laws_proof i.marginal_preserving marginal ?_)
    intro f hf hc hn z
    let P : Profile G := ⟨f, hn, hf.measurable, (hc.isCompact_range hf).bddAbove, hc⟩
    simp_rw [← div_eq_mul_inv]
    change (∫⁻ y, ENNReal.ofReal (P (z / y)) ∂(rotSigma R U)) ≤ i.μ P.hypo
    have hInt : Integrable (fun y => P (z / y)) (rotSigma R U) :=
      (pullProfile P (Homeomorph.divLeft z)).integrable' _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall (fun y => P.nonneg _))]
    exact (ENNReal.ofReal_le_ofReal (bound P hf z)).trans ENNReal.ofReal_toReal_le
  obtain ⟨rfl, hσ⟩ := laws
  refine ⟨rfl, hσ, ?_⟩
  simp only [intensity_δ_haar] at lip
  simp only [integral_haar_hypo_one] at lower
  intro w hw
  have hcont : Continuous (r w) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun P Q => by
      simpa [Real.dist_eq] using lip w hw P Q)).continuous
  change ∀ P, P ∈ {P | r w P = max (w - P.mass) 0}
  suffices {P : Profile G | Continuous P} ⊆ {P | r w P = max (w - P.mass) 0} from
    fun P => closure_minimal this (isClosed_eq hcont
      ((continuous_const.sub continuous_mass).max continuous_const))
      (dense_continuous P)
  intro P hP
  change Continuous P at hP
  refine le_antisymm ?_ (max_le (lower w hw P) (nonneg w hw P))
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨ham, ha0⟩ := max_lt_iff.mp ha
  obtain ⟨Q, hQ, hm⟩ := exists_profile_mass G ha0.le
  have hexcess : 1 ∈ rotExcess R U w (P + Q) := by
    change w < ∫ y, (P + Q) (1 / y) ∂(rotSigma R U)
    rw [hσ]
    have hinv_int : (∫ y, (P + Q) (1 / y) ∂(kappa G)) = (P + Q).mass := by
      simp only [one_div]
      exact integral_inv_eq_self (fun y => (P + Q) y) (kappa G)
    rw [hinv_int, mass_add, hm]
    linarith
  have hl := lip w hw (P + Q) P
  rw [kill w hw (P + Q) (hP.add hQ) ⟨1, hexcess⟩,
    dist_eq_mass_sub_of_le le_self_add, mass_add, hm, abs_le] at hl
  linarith

end Conjectures.Bsd.StHaarAux

theorem Conjectures.Bsd.ClosureStHaarLawsAndInterpolation :
    Conjectures.Bsd.RadcomSt.HaarLaws ∧ Conjectures.Bsd.RadcomSt.HaarInterpolation.{0} := by
  exact ⟨Conjectures.Bsd.StHaarAux.haar_laws_proof,
    Conjectures.Bsd.StHaarAux.haar_interpolation_proof⟩
