import Conjectures.Bsd.ClosureStFinishService.CosetTopo

/-!
Profile, Intensity, BoxProfile, Cover, and Rectangle helpers.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C08/Profile/{Basic, Mass, Dense} and C07/E/{Intensity, BoxProfile, Cover, Rectangle}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.KernelBase

open Set Function MeasureTheory Filter Topology
open scoped ENNReal symmDiff
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.ClosureStFinishService.CosetTopo

variable {G : QGroup}

/-! ### Profile basics -/

lemma z_R_pos (z : Z G) : 0 < z.R := Real.exp_pos _
lemma z_R_ne_zero (z : Z G) : z.R ≠ 0 := (z_R_pos z).ne'
lemma z_R_mul (z w : Z G) : (z * w).R = z.R * w.R := Real.exp_add ..
lemma z_R_inv (z : Z G) : z⁻¹.R = z.R⁻¹ := Real.exp_neg ..
lemma z_R_div (z w : Z G) : (z / w).R = z.R / w.R := Real.exp_sub ..
lemma z_continuous_R : Continuous (Z.R : Z G → ℝ) := Z.continuous_t.rexp

lemma profile_support_mono {P Q : Profile G} (h : P ≤ Q) : P.support ⊆ Q.support :=
  fun z hz => Q.mem_support.mpr ((P.mem_support.mp hz).trans_le (h z))

lemma profile_eq_zero_of_notMem_support (P : Profile G) {z : Z G} (hz : z ∉ P.support) :
    P z = 0 := not_not.mp hz

lemma profile_support_inf (P Q : Profile G) : (P ⊓ Q).support = P.support ∩ Q.support := by
  ext; simp

lemma profile_disjoint_iff_support_disjoint (P Q : Profile G) :
    Disjoint P Q ↔ Disjoint P.support Q.support := by
  rw [disjoint_iff_inf_le, Profile.le_def, Set.disjoint_left]
  simp [← not_lt, not_and, bot_eq_zero]

lemma profile_piece_le (P : Profile G) {S : Set (Z G)} : P.piece S ≤ P := by
  by_cases h : MeasurableSet S
  · intro x; rw [P.piece_apply h]; exact indicator_le_self' (fun y _ => P.nonneg y) x
  · rw [Profile.piece, dite_eq_right h]; exact bot_le

lemma profile_piece_apply_of_mem (P : Profile G) {S : Set (Z G)} (h : MeasurableSet S)
    {z : Z G} (hz : z ∈ S) : P.piece S z = P z := by
  rw [P.piece_apply h, indicator_of_mem hz]

lemma profile_piece_apply_of_notMem (P : Profile G) {S : Set (Z G)} {z : Z G} (hz : z ∉ S) :
    P.piece S z = 0 := by
  by_cases h : MeasurableSet S
  · rw [P.piece_apply h, indicator_of_notMem hz]
  · rw [Profile.piece, dite_eq_right h]; rfl

lemma profile_support_piece (P : Profile G) {S : Set (Z G)} (h : MeasurableSet S) :
    (P.piece S).support = S ∩ P.support := by
  ext x; by_cases hx : x ∈ S <;> simp [P.piece_apply h, hx]

lemma profile_step_apply_of_mem {S : Set (Z G)} (hm : MeasurableSet S)
    (hs : Bornology.IsBounded S) {b : ℝ} (hb : 0 ≤ b) {z : Z G} (hz : z ∈ S) :
    Profile.step S b z = b := by
  rw [Profile.step_apply_of_nonneg hm hs hb, indicator_of_mem hz]

lemma profile_step_apply_of_notMem {S : Set (Z G)} {z : Z G} (hz : z ∉ S) (b : ℝ) :
    Profile.step S b z = 0 := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [Profile.step_apply h.1 h.2, indicator_of_notMem hz]
  · rw [Profile.step, dite_eq_right h]; rfl

lemma profile_step_zero (S : Set (Z G)) : Profile.step S 0 = 0 := by
  apply Profile.ext; intro z
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [Profile.step_apply_of_nonneg h.1 h.2 le_rfl]; simp
  · rw [Profile.step, dite_eq_right h]

lemma profile_step_le {S : Set (Z G)} {b : ℝ} {P : Profile G} (h : ∀ z ∈ S, b ≤ P z) :
    Profile.step S b ≤ P := by
  by_cases hs : MeasurableSet S ∧ Bornology.IsBounded S
  · intro z
    rw [Profile.step_apply hs.1 hs.2]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact max_le (P.nonneg z) (h z hz)
    · rw [indicator_of_notMem hz]; exact P.nonneg z
  · rw [Profile.step, dite_eq_right hs]; exact bot_le

lemma profile_mass_zero : (0 : Profile G).mass = 0 := integral_zero _ _

lemma profile_mass_sub {P Q : Profile G} (h : Q ≤ P) : (P - Q).mass = P.mass - Q.mass :=
  eq_sub_of_add_eq (by
    change ∫ z, (P - Q) z ∂kappa G + ∫ z, Q z ∂kappa G = ∫ z, P z ∂kappa G
    rw [← integral_add (P - Q).integrable Q.integrable]
    exact integral_congr_ae (.of_forall fun z => by
      dsimp only
      rw [Profile.sub_apply_of_le h, sub_add_cancel]))

lemma profile_dist_eq_mass_sub_of_le {P Q : Profile G} (h : Q ≤ P) :
    dist P Q = P.mass - Q.mass := by
  rw [Profile.dist_eq, ← profile_mass_sub h, Profile.mass]
  exact integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [Profile.sub_apply_of_le h, abs_of_nonneg (sub_nonneg.mpr (h z))])

private lemma qgroup_haar_isMulRightInvariant (G : QGroup) :
    (QGroup.haar G).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  let μ := QGroup.haar G
  let ν := μ.map (· * g)
  have : ν.IsMulLeftInvariant := ⟨fun h => by
    change (μ.map (· * g)).map (h * ·) = μ.map (· * g)
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have hc : ((h * ·) ∘ (· * g)) = (· * g) ∘ (h * ·) := funext fun x => (mul_assoc h x g).symm
    rw [hc, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      (measurePreserving_mul_left μ h).map_eq]⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let c := ν.haarScalarFactor μ
  have h : ν = c • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  have hc : (1 : NNReal) = c := by
    have hu := congrArg (fun ρ : Measure G => ρ univ) h
    simp only [ν, Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      measure_univ, smul_apply] at hu
    simpa [NNReal.smul_def] using hu
  exact h.trans (by rw [← hc, one_smul])

lemma kappa_isMulRightInvariant (G : QGroup) :
    (kappa G).IsMulRightInvariant := by
  have := qgroup_haar_isMulRightInvariant G
  have := z_isTopologicalGroup G
  refine ⟨fun y => ?_⟩
  rw [kappa, Measure.map_map (measurable_mul_const y)
    (Z.equivProd (G := G)).symm.continuous.measurable]
  have hcomm : ((· * y) ∘ (Z.equivProd (G := G)).symm) =
      (Z.equivProd (G := G)).symm ∘ Prod.map (· + y.t) (· * y.g) := by
    funext ⟨t, g⟩; exact z_ext rfl rfl
  rw [hcomm, ← Measure.map_map (Z.equivProd (G := G)).symm.continuous.measurable
    ((measurable_add_const y.t).prodMap (measurable_mul_const y.g)),
    ← Measure.map_prod_map volume (QGroup.haar G) (measurable_add_const y.t) (measurable_mul_const y.g),
    (measurePreserving_add_right volume y.t).map_eq,
    (measurePreserving_mul_right (QGroup.haar G) y.g).map_eq]

lemma profile_dist_rt (P Q : Profile G) (x : Z G) :
    dist (P.rt x) (Q.rt x) = dist P Q := by
  have := z_isTopologicalGroup G
  have := kappa_isMulRightInvariant G
  rw [Profile.dist_eq, Profile.dist_eq]
  exact integral_mul_right_eq_self (fun z => |P z - Q z|) x⁻¹

lemma profile_dist_sup_right_le (P Q T : Profile G) :
    dist (P ⊔ T) (Q ⊔ T) ≤ dist P Q := by
  rw [Profile.dist_eq, Profile.dist_eq]
  exact integral_mono ((P ⊔ T).integrable.sub (Q ⊔ T).integrable).abs
    (P.integrable.sub Q.integrable).abs (fun _ => abs_sup_sub_sup_le_abs ..)

lemma profile_dist_sup_left_le (P Q T : Profile G) :
    dist (T ⊔ P) (T ⊔ Q) ≤ dist P Q := by
  rw [sup_comm T P, sup_comm T Q]; exact profile_dist_sup_right_le ..

lemma profile_mass_sup_add_mass_inf (P Q : Profile G) :
    (P ⊔ Q).mass + (P ⊓ Q).mass = P.mass + Q.mass := by
  have h1 := integral_add (P ⊔ Q).integrable (P ⊓ Q).integrable
  have h2 := integral_add P.integrable Q.integrable
  rw [Profile.mass, Profile.mass, Profile.mass, Profile.mass, ← h1, ← h2]
  exact integral_congr_ae (.of_forall fun z => max_add_min (P z) (Q z))

lemma profile_dense_continuous : Dense {P : Profile G | Continuous P} := by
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

/-! ### Intensity lemmas -/

lemma intensity_δ_eq (i : Intensity G) (P Q : Profile G) :
    i.δ P Q = i.m (P ⊔ Q) - i.m (P ⊓ Q) := by
  rw [Intensity.δ, symmDiff_eq_sup_sdiff_inf]
  change i.μ.real ((P.hypo ∪ Q.hypo) \ (P.hypo ∩ Q.hypo)) = _
  rw [← Profile.hypo_sup, ← Profile.hypo_inf,
    measureReal_sdiff (Profile.hypo_mono (inf_le_left.trans le_sup_left))
      (Profile.measurableSet_hypo _) (i.finite _)]
  rfl

lemma intensity_δ_of_le (i : Intensity G) {P Q : Profile G} (h : P ≤ Q) :
    i.δ P Q = i.m Q - i.m P := by
  rw [intensity_δ_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]

lemma intensity_δ_self (i : Intensity G) (P : Profile G) : i.δ P P = 0 := by
  simp [intensity_δ_eq]

lemma intensity_finite_symmDiff (i : Intensity G) (P Q : Profile G) :
    i.μ (symmDiff P.hypo Q.hypo) ≠ ⊤ :=
  ((P.isBounded_hypo.union Q.isBounded_hypo).subset symmDiff_subset_union).measure_lt_top.ne

lemma intensity_δ_triangle (i : Intensity G) (P Q R : Profile G) :
    i.δ P R ≤ i.δ P Q + i.δ Q R :=
  measureReal_symmDiff_le _ (i.finite _) (i.finite _)

lemma intensity_δ_inf_right (i : Intensity G) (P Q R : Profile G) :
    i.δ (P ⊓ R) (Q ⊓ R) ≤ i.δ P Q := by
  unfold Intensity.δ
  rw [Profile.hypo_inf, Profile.hypo_inf, ← inter_symmDiff_distrib_right]
  exact measureReal_mono inter_subset_left (intensity_finite_symmDiff i _ _)

lemma intensity_δ_inf_left (i : Intensity G) (P Q R : Profile G) :
    i.δ (P ⊓ Q) (P ⊓ R) ≤ i.δ Q R := by
  rw [inf_comm P, inf_comm P]
  exact intensity_δ_inf_right i ..

lemma intensity_δ_eq_zero (i : Intensity G) (P Q : Profile G) :
    i.δ P Q = 0 ↔ P.hypo =ᵐ[i.μ] Q.hypo := by
  rw [Intensity.δ, measureReal_eq_zero_iff (intensity_finite_symmDiff i _ _),
    measure_symmDiff_eq_zero_iff]

lemma intensity_m_congr (i : Intensity G) {P Q : Profile G} (h : i.δ P Q = 0) :
    i.m P = i.m Q :=
  measureReal_congr ((intensity_δ_eq_zero i ..).mp h)

lemma intensity_M_congr (i : Intensity G) {P Q : Profile G} (h : i.δ P Q = 0) :
    i.M P = i.M Q :=
  setIntegral_congr_set ((intensity_δ_eq_zero i ..).mp h)

lemma intensity_m_sup_of_disjoint (i : Intensity G) {P Q : Profile G} (h : Disjoint P Q) :
    i.m (P ⊔ Q) = i.m P + i.m Q := by
  rw [← i.m_sup_add_m_inf, h.eq_bot, bot_eq_zero, i.m_zero, add_zero]

lemma intensity_M_sup_of_disjoint (i : Intensity G) {P Q : Profile G} (h : Disjoint P Q) :
    i.M (P ⊔ Q) = i.M P + i.M Q := by
  rw [← i.M_sup_add_M_inf, h.eq_bot, bot_eq_zero, i.M_zero, add_zero]

lemma intensity_integral_profile (i : Intensity G) (B : Box) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x in (B.profile (G := G)).hypo, f x.1.t ∂i.μ = B.h * ∫ t in Ioo B.lo B.hi, f t := by
  rw [B.hypo_profile]
  calc
    _ = ∫ y in Ioo B.lo B.hi ×ˢ Ico 0 B.h, f y.1
        ∂(i.μ.map (fun x => (x.1.t, x.2))) :=
      (setIntegral_map (measurableSet_Ioo.prod measurableSet_Ico)
        (hf.comp measurable_fst).aestronglyMeasurable
        i.marginal_preserving.measurable.aemeasurable).symm
    _ = _ := by
      rw [i.marginal]
      simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr Ico_subset_Ici_self, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal B.h_nonneg, mul_comm] using
        setIntegral_prod_mul (μ := volume) (ν := volume.restrict (Ici (0 : ℝ)))
          f (fun _ => 1) (Ioo B.lo B.hi) (Ico 0 B.h)

lemma intensity_m_profile (i : Intensity G) (B : Box) : i.m B.profile = B.mass := by
  simpa only [Intensity.m, Box.mass, Band.ell, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le)] using
    intensity_integral_profile i B (f := fun _ => 1) measurable_const

lemma intensity_M_profile (i : Intensity G) (B : Box) : i.M B.profile = B.vol := by
  unfold Intensity.M Z.R
  rw [intensity_integral_profile i B Real.measurable_exp,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le B.lo_lt_hi.le, integral_exp]
  rfl

lemma intensity_m_le_mass (i : Intensity G) {B : Box} {P : Profile G} (h : P ≤ B.profile) :
    i.m P ≤ B.mass := (i.m_mono h).trans (intensity_m_profile i B).le

lemma intensity_nuLo_mul_m_le_M (i : Intensity G) {B : Box} {P : Profile G} (h : P ≤ B.profile) :
    B.nuLo * i.m P ≤ i.M P := by
  rw [mul_comm, Intensity.m, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (i.integrableOn_hypo P continuous_const)
    (i.integrableOn_R P) P.measurableSet_hypo (fun x hx => ?_)
  have h' := Profile.hypo_mono h hx
  rw [B.hypo_profile] at h'
  exact (B.nuLo_lt_R h'.1).le

lemma intensity_M_le_nuHi_mul_m (i : Intensity G) {B : Box} {P : Profile G} (h : P ≤ B.profile) :
    i.M P ≤ B.nuHi * i.m P := by
  rw [mul_comm, Intensity.m, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (i.integrableOn_R P)
    (i.integrableOn_hypo P continuous_const) P.measurableSet_hypo (fun x hx => ?_)
  have h' := Profile.hypo_mono h hx
  rw [B.hypo_profile] at h'
  exact (B.R_lt_nuHi h'.1).le

lemma intensity_integral_haar_hypo (P : Profile G) {f : Z G → ℝ} (hf : Continuous f) :
    ∫ x in P.hypo, f x.1 ∂(Intensity.haar G).μ = ∫ z, f z * P z ∂kappa G := by
  classical
  have hi : Integrable (P.hypo.indicator (fun x => f x.1))
      ((kappa G).prod (volume.restrict (Ici 0))) :=
    ((Intensity.haar G).integrableOn_hypo P (hf.comp continuous_fst)).integrable_indicator
      P.measurableSet_hypo
  rw [← integral_indicator P.measurableSet_hypo, Intensity.μ_haar, integral_prod _ hi]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he : (fun u => P.hypo.indicator (fun x => f x.1) (z, u)) =
      (Ico 0 (P z)).indicator (fun _ => f z) := by
    funext u; simp [indicator]
  dsimp only
  rw [he, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Measure.real,
    Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr Ico_subset_Ici_self, ← Measure.real_def, Real.volume_real_Ico,
    sub_zero, max_eq_left (P.nonneg z), mul_comm]

lemma intensity_m_haar (P : Profile G) : (Intensity.haar G).m P = P.mass := by
  simpa only [Intensity.m, Profile.mass, setIntegral_const, smul_eq_mul, mul_one, one_mul] using
    intensity_integral_haar_hypo P (f := fun _ => 1) continuous_const

lemma box_mass_profile (B : Box) : (B.profile (G := G)).mass = B.mass := by
  rw [← intensity_m_haar, intensity_m_profile]

lemma box_lsc_sector (B : Box) {U : Set G} (hU : IsOpen U) : (B.sector U).Lsc := by
  intro z b hb
  by_cases hb' : b < 0
  · exact .of_forall fun y => hb'.trans_le ((B.sector U).nonneg y)
  rw [B.sector_apply hU.measurableSet] at hb
  classical
  simp only [indicator] at hb
  split at hb
  · rename_i hz
    filter_upwards [(B.isOpen_strip.inter (hU.preimage Z.continuous_g)).mem_nhds hz] with y hy
    rwa [B.sector_apply hU.measurableSet, indicator_of_mem hy]
  · contradiction

lemma box_sector_univ (B : Box) : B.sector (univ : Set G) = B.profile := by
  apply Profile.ext; intro z
  rw [B.sector_apply MeasurableSet.univ, B.profile_apply, preimage_univ, inter_univ]

lemma box_lsc_profile (B : Box) : (B.profile (G := G)).Lsc := by
  rw [← box_sector_univ]
  exact box_lsc_sector B isOpen_univ

lemma band_mem_strip_translate (I : Band) {z : Z G} (w : Z G) :
    z ∈ (I.translate w.t).strip ↔ z * w⁻¹ ∈ I.strip := by
  simp [Band.carrier, ← sub_eq_add_neg, sub_lt_iff_lt_add, lt_sub_iff_add_lt, z_t_inv]

/-! ### Disjoint profile sums & box covers -/

lemma map_sup_disjoint {ι : Type*} {M : Type*} [AddCommMonoid M]
    (m : Profile G → M) (h0 : m 0 = 0)
    (hdisj : ∀ {P Q}, Disjoint P Q → m (P ⊔ Q) = m P + m Q)
    {F : ι → Profile G} (h : Pairwise (fun a b => Disjoint (F a) (F b)))
    (s : Finset ι) : m (s.sup F) = ∑ a ∈ s, m (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty]; exact h0
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, hdisj, ih]
    exact Finset.disjoint_sup_right.mpr fun _ hb => h (ne_of_mem_of_not_mem hb ha).symm

lemma intensity_m_sup_disjoint {ι : Type*} (i : Intensity G) {F : ι → Profile G}
    (h : Pairwise (fun a b => Disjoint (F a) (F b))) (s : Finset ι) :
    i.m (s.sup F) = ∑ a ∈ s, i.m (F a) :=
  map_sup_disjoint i.m i.m_zero (fun hd => intensity_m_sup_of_disjoint i hd) h s

lemma intensity_M_sup_disjoint {ι : Type*} (i : Intensity G) {F : ι → Profile G}
    (h : Pairwise (fun a b => Disjoint (F a) (F b))) (s : Finset ι) :
    i.M (s.sup F) = ∑ a ∈ s, i.M (F a) :=
  map_sup_disjoint i.M i.M_zero (fun hd => intensity_M_sup_of_disjoint i hd) h s

lemma box_disjoint_profile {A B : Box} (h : A.Disj B.band) :
    Disjoint (A.profile (G := G)) B.profile :=
  (profile_disjoint_iff_support_disjoint ..).mpr
    (h.disjoint_strip.mono A.support_profile_subset B.support_profile_subset)

lemma box_exists_or_disjoint_profile (A B : Box) :
    Disjoint (A.profile (G := G)) B.profile ∨
      ∃ C : Box, C ≤ A ∧ C ≤ B ∧ A.profile (G := G) ⊓ B.profile = C.profile := by
  by_cases h : A.Disj B.band
  · exact .inl (box_disjoint_profile h)
  let C : Box := ⟨A.band.inter B.band h, A.h ⊓ B.h, le_inf A.h_nonneg B.h_nonneg⟩
  have ha : C ≤ A := ⟨Band.inter_le_left h, inf_le_left⟩
  have hb : C ≤ B := ⟨Band.inter_le_right h, inf_le_right⟩
  refine .inr ⟨C, ha, hb, le_antisymm ?_ (le_inf (Box.profile_mono ha) (Box.profile_mono hb))⟩
  refine C.le_profile_iff.mpr ⟨?_, fun z => min_le_min (A.profile_le z) (B.profile_le z)⟩
  rw [profile_support_inf]
  have : (C.strip (G := G)) = A.strip ∩ B.strip := by
    simp only [Band.strip, C, Band.carrier_inter, preimage_inter]
  rw [this]
  exact inter_subset_inter A.support_profile_subset B.support_profile_subset

lemma intensity_m_box_sup {ι : Type*} (i : Intensity G) {B : ι → Box}
    (hd : Pairwise (fun a b => (B a).Disj (B b).band)) (s : Finset ι) :
    i.m (s.sup fun a => (B a).profile) = ∑ a ∈ s, (B a).mass := by
  rw [intensity_m_sup_disjoint _ (fun _ _ h => box_disjoint_profile (hd h))]
  simp only [intensity_m_profile]

lemma exists_box_cover (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Box, (∀ B ∈ s, B.mass < ε) ∧ P ≤ s.sup Box.profile := by
  classical
  have hp : 0 < P.height + 1 := add_pos_of_nonneg_of_pos P.height_nonneg one_pos
  let e := min 0.54 (ε / (P.height + 1))
  have he : 0 < e := lt_min (by norm_num) (div_pos hε hp)
  let B (x : ℝ) : Box :=
    ⟨Band.ofEll (x - e / 2) e he (min_le_left ..), P.height, P.height_nonneg⟩
  have hcover : closure P.support ⊆ ⋃ x, (B x).strip := by
    intro z _
    refine mem_iUnion.mpr ⟨z.t, ?_⟩
    change _ - _ < _ ∧ _ < _ - _ + _
    constructor <;> linarith
  obtain ⟨s, hs⟩ := P.isCompact_closure_support.elim_finite_subcover _
    (fun x => (B x).isOpen_strip) hcover
  refine ⟨s.image B, ?_, ?_⟩
  · intro C h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h
    simp only [Box.mass, B, Band.ell_ofEll]
    have := (le_div_iff₀ hp).mp (min_le_right 0.54 (ε / (P.height + 1)))
    change e * _ ≤ _ at this
    linarith
  · intro z
    by_cases hz : P z = 0
    · rw [hz]; exact Profile.nonneg _ z
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (hs (subset_closure hz))
    refine le_trans ?_ (Finset.le_sup (f := Box.profile) (Finset.mem_image_of_mem B hx) z)
    rw [Box.profile_of_mem _ hz]
    exact P.le_height z

lemma profile_induction_sup_clip {P Q : Profile G} (h : P ≤ Q)
    {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop} (hp : C P)
    (step : ∀ S, P ≤ S → S ≤ Q → C S → ∀ B : Box, B.mass < ε →
      C (S ⊔ Q ⊓ B.profile)) :
    C Q := by
  classical
  obtain ⟨s, he, hs⟩ := exists_box_cover Q hε
  suffices C (P ⊔ Q ⊓ s.sup Box.profile) by
    rwa [inf_eq_left.mpr hs, sup_eq_right.mpr h] at this
  clear hs
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sup_empty, inf_bot_eq, sup_bot_eq]
  | @insert B s _ ih =>
    rw [Finset.sup_insert, sup_comm (Box.profile B), inf_sup_left, ← sup_assoc]
    exact step _ le_sup_left (sup_le h inf_le_left)
      (ih (fun _ h' => he _ (Finset.mem_insert_of_mem h'))) B (he B (Finset.mem_insert_self ..))

lemma profile_of_clip (P : Profile G) {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop}
    (zero : C 0) (sup : ∀ {S T}, C S → C T → C (S ⊔ T))
    (clip : ∀ B : Box, B.mass < ε → C (P ⊓ B.profile)) :
    C P :=
  profile_induction_sup_clip (C := C) (bot_le : (⊥ : Profile G) ≤ P) hε zero
    (fun _ _ _ h B hB => sup h (clip B hB))

/-! ### Rectangle approximation -/

lemma box_measurableSet_zone (B : Box) (P : Profile G) (s : ℝ) : MeasurableSet (B.zone P s) :=
  B.measurableSet_strip.inter (measurableSet_le measurable_const P.measurable)

lemma box_zone_subset_strip (B : Box) (P : Profile G) (s : ℝ) : B.zone P s ⊆ B.strip :=
  inter_subset_left

lemma box_isBounded_zone (B : Box) (P : Profile G) (s : ℝ) : Bornology.IsBounded (B.zone P s) :=
  B.isBounded_strip.subset (box_zone_subset_strip ..)

lemma box_zone_clip (B : Box) (P : Profile G) {s : ℝ} (hs : s ≤ B.h) :
    B.zone (P ⊓ B.profile) s = B.zone P s := by
  ext z
  simp only [Box.zone, mem_inter_iff, mem_ofPred, Profile.inf_apply, le_min_iff]
  refine and_congr_right (fun hz => ?_)
  rw [B.profile_of_mem hz, and_iff_left hs]

lemma box_zone_piece (B : Box) (P : Profile G) {M : Set (Z G)} (hm : MeasurableSet M)
    {s : ℝ} (hs : 0 < s) : B.zone (P.piece M) s = B.zone P s ∩ M := by
  ext z
  simp only [Box.zone, mem_inter_iff, mem_ofPred]
  by_cases hz : z ∈ M
  · rw [profile_piece_apply_of_mem P hm hz, and_iff_left hz]
  · rw [profile_piece_apply_of_notMem P hz]
    simp only [hz, hs.not_ge, and_false]

def boxLayer (B : Box) (P : Profile G) (s : ℝ) : Profile G :=
  Profile.step (B.zone P s) s

def boxStairs (B : Box) (P : Profile G) (s : Finset (Icc 0 B.h)) : Profile G :=
  s.sup (fun x => boxLayer B P x)

lemma boxLayer_le (B : Box) (P : Profile G) (s : ℝ) : boxLayer B P s ≤ P :=
  profile_step_le (fun _ hz => hz.2)

lemma boxLayer_le_profile (B : Box) (P : Profile G) {s : ℝ} (hs : s ≤ B.h) :
    boxLayer B P s ≤ B.profile :=
  profile_step_le (fun _ hz => hs.trans (B.profile_of_mem hz.1).ge)

lemma boxStairs_mono (B : Box) (P : Profile G) : Monotone (boxStairs B P) :=
  fun _ _ h => Finset.sup_mono h

lemma boxStairs_le (B : Box) (P : Profile G) (s) : boxStairs B P s ≤ P :=
  Finset.sup_le (fun _ _ => boxLayer_le B P _)

lemma boxExists_stairs (B : Box) {P : Profile G} (hp : P ≤ B.profile) :
    ∃ s : ℕ → Finset (Icc 0 B.h), Monotone s ∧
      ∀ z, Tendsto (fun n => boxStairs B P (s n) z) atTop (𝓝 (P z)) := by
  classical
  let f (x : {q : ℚ // (q : ℝ) ∈ Icc 0 B.h}) : Icc 0 B.h := ⟨x.val, x.property⟩
  obtain ⟨t, hm, ht⟩ := exists_seq_monotone_tendsto_atTop_atTop
    (Finset {q : ℚ // (q : ℝ) ∈ Icc 0 B.h})
  refine ⟨fun n => (t n).image f, fun i j h => Finset.image_subset_image (hm h), ?_⟩
  intro z
  refine tendsto_order.mpr ⟨?_, fun b hb => .of_forall (fun n =>
    (boxStairs_le B P _ z).trans_lt hb)⟩
  intro b hb
  rcases lt_or_ge b 0 with hb' | hb'
  · exact .of_forall fun _ => hb'.trans_le (Profile.nonneg _ _)
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn hb
  obtain ⟨hsupp, hbound⟩ := B.le_profile_iff.mp hp
  let x : {q : ℚ // (q : ℝ) ∈ Icc 0 B.h} :=
    ⟨q, hb'.trans hl.le, hu.le.trans (hbound z)⟩
  filter_upwards [ht.eventually (eventually_ge_atTop {x})] with n hn
  have hx : z ∈ B.zone P (f x) :=
    ⟨hsupp (P.mem_support.mpr (hb'.trans_lt hb)), hu.le⟩
  have he : boxLayer B P (f x) z = f x :=
    profile_step_apply_of_mem (box_measurableSet_zone ..) (box_isBounded_zone ..)
      (f x).2.1 hx
  exact (hl.trans_le he.ge).trans_le
    ((Finset.le_sup (f := fun y : Icc 0 B.h => boxLayer B P y)
      (Finset.mem_image_of_mem f (Finset.singleton_subset_iff.mp hn))) z)

private lemma piece_boxLayer (B : Box) (P : Profile G) {M : Set (Z G)}
    (hm : MeasurableSet M) (x : ℝ) :
    (boxLayer B P x).piece M = Profile.step (M ∩ B.zone P x) x := by
  classical
  have hz := box_measurableSet_zone B P x
  have hb := box_isBounded_zone B P x
  apply Profile.ext; intro z
  rw [Profile.piece_apply _ hm, Profile.step_apply (hm.inter hz)
    (hb.subset inter_subset_right)]
  simp only [indicator, mem_inter_iff, boxLayer, Profile.step_apply hz hb, ite_and]

private lemma sup_piece {M : Set (Z G)} (hm : MeasurableSet M) (X Y : Profile G) :
    ∃ M₁ M₂ : Set (Z G), MeasurableSet M₁ ∧ MeasurableSet M₂ ∧
      (X ⊔ Y).piece M = X.piece M₁ ⊔ Y.piece M₂ ∧ Disjoint (X.piece M₁) (Y.piece M₂) := by
  classical
  let A := {z | Y z ≤ X z}
  have ha : MeasurableSet A := measurableSet_le Y.measurable X.measurable
  refine ⟨M ∩ A, M ∩ Aᶜ, hm.inter ha, hm.inter ha.compl, ?_, ?_⟩
  · apply Profile.ext; intro z
    rw [Profile.piece_apply _ hm, Profile.sup_apply,
      Profile.piece_apply _ (hm.inter ha), Profile.piece_apply _ (hm.inter ha.compl)]
    simp only [indicator, Profile.sup_apply, mem_inter_iff, A, mem_compl_iff,
      mem_ofPred, ite_and, ite_not]
    split_ifs with _ h
    · rw [max_eq_left h, max_eq_left (X.nonneg _)]
    · rw [max_eq_right (le_of_not_ge h), max_eq_right (Y.nonneg _)]
    · rw [max_self]
  · rw [profile_disjoint_iff_support_disjoint, profile_support_piece _ (hm.inter ha),
      profile_support_piece _ (hm.inter ha.compl)]
    exact Set.disjoint_left.mpr fun _ h h' => h'.1.2 h.1.2

lemma box_induction_stairs (B : Box) (P : Profile G) {C : Profile G → Prop}
    (step : ∀ {x : ℝ} {M : Set (Z G)}, 0 ≤ x → x ≤ B.h →
      MeasurableSet M → M ⊆ B.strip → Profile.step M x ≤ P → C (Profile.step M x))
    (sup : ∀ {X Y}, X ≤ P → Y ≤ P → Disjoint X Y → C X → C Y → C (X ⊔ Y))
    (s : Finset (Icc 0 B.h)) :
    C (boxStairs B P s) := by
  classical
  suffices ∀ M, MeasurableSet M → C ((boxStairs B P s).piece M) by
    have e : (boxStairs B P s).piece univ = boxStairs B P s :=
      Profile.ext (fun _ => profile_piece_apply_of_mem _ .univ trivial)
    exact e ▸ this _ .univ
  induction s using Finset.induction_on with
  | empty =>
    intro M _
    rw [boxStairs, Finset.sup_empty,
      bot_unique (profile_piece_le _), bot_eq_zero, ← profile_step_zero (S := ∅)]
    apply step le_rfl B.h_nonneg .empty (empty_subset _)
    rw [profile_step_zero]; exact bot_le
  | @insert x s _ ih =>
    intro M hm
    change C ((((insert x s).sup _) : Profile G).piece M)
    rw [Finset.sup_insert]
    obtain ⟨M₁, M₂, h₁, h₂, e, hd⟩ := sup_piece hm (boxLayer B P x) (boxStairs B P s)
    rw [show Finset.sup s _ = boxStairs B P s from rfl, e]
    have hx : (boxLayer B P x).piece M₁ ≤ P :=
      (profile_piece_le _).trans (boxLayer_le B P _)
    refine sup hx ((profile_piece_le _).trans (boxStairs_le B P s)) hd ?_ (ih M₂ h₂)
    rw [piece_boxLayer B P h₁] at hx ⊢
    exact step x.2.1 x.2.2 (h₁.inter (box_measurableSet_zone ..))
      (inter_subset_right.trans (box_zone_subset_strip ..)) hx

lemma box_induction_rectangle (B : Box) {P : Profile G} (hp : P ≤ B.profile)
    {C : Profile G → Prop}
    (step : ∀ {x : ℝ} {M : Set (Z G)}, 0 ≤ x → x ≤ B.h →
      MeasurableSet M → M ⊆ B.strip → Profile.step M x ≤ P → C (Profile.step M x))
    (sup : ∀ {X Y}, X ≤ P → Y ≤ P → Disjoint X Y → C X → C Y → C (X ⊔ Y))
    (limit : ∀ f : ℕ → Profile G, Monotone f → (∀ n, f n ≤ P) →
      (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) → (∀ n, C (f n)) → C P) :
    C P := by
  obtain ⟨s, hm, ht⟩ := boxExists_stairs B hp
  exact limit _ ((boxStairs_mono B P).comp hm) (fun _ => boxStairs_le B P _)
    ht (fun _ => box_induction_stairs B P step sup _)

lemma intensity_tendsto_m (i : Intensity G) {P : Profile G} {f : ℕ → Profile G}
    (hm : Monotone f) (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => i.m (f n)) atTop (𝓝 (i.m P)) := by
  have hiUnion : (⋃ n, (f n).hypo) = P.hypo := by
    refine (iUnion_subset fun n => Profile.hypo_mono (h n)).antisymm ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨n, hn⟩ := ((ht x.1).eventually (lt_mem_nhds hx')).exists
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  have h1 : IntegrableOn (fun _ : Z G × ℝ => (1 : ℝ)) (⋃ n, (f n).hypo) i.μ := by
    rw [hiUnion]
    exact i.integrableOn_hypo P continuous_const
  simpa only [setIntegral_const, smul_eq_mul, mul_one, Intensity.m, hiUnion] using
    tendsto_setIntegral_of_monotone (fun _ => Profile.measurableSet_hypo _)
      (Profile.hypo_mono.comp hm) h1

lemma intensity_tendsto_m_stairs (i : Intensity G) (B : Box) {P : Profile G} (hp : P ≤ B.profile) :
    Tendsto (fun s => i.m (boxStairs B P s)) atTop (𝓝 (i.m P)) := by
  apply tendsto_order.mpr
  refine ⟨?_, fun _ h => .of_forall (fun _ =>
    (i.m_mono (boxStairs_le B P _)).trans_lt h)⟩
  intro a ha
  obtain ⟨s, hm, ht⟩ := boxExists_stairs B hp
  have hu := intensity_tendsto_m i ((boxStairs_mono B P).comp hm) (fun _ => boxStairs_le B P _) ht
  obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds ha)).exists
  filter_upwards [eventually_ge_atTop (s n)] with t h
  exact lt_of_lt_of_le hn (i.m_mono (boxStairs_mono B P h))

end Conjectures.Bsd.ClosureStFinishService.KernelBase
