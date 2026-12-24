import Conjectures.Bsd.ClosureExportRadcomProviders2

/-!
Box profile, finite covers, intensity pseudodistance, and rectangle
approximation helpers for `Conjectures.Bsd.ClosureC07KernelTheory`.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/C07/E/Intensity.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/E/BoxProfile.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/E/Cover.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/E/Rectangle.lean`
- `OAI/NumberTheory/BSD/RADCOM/C08/Profile/Basic.lean` (selected lemmas)
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07KernelAux

open Set MeasureTheory Filter Topology
open scoped symmDiff ENNReal
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

/-! ### Selected Profile lemmas (from `C08/Profile/Basic.lean`) -/

section ProfileBasic
variable {G : QGroup} (P Q : Profile G) {S : Set (Z G)} {a b : ℝ} {z : Z G}

lemma profile_support_mono {P Q : Profile G} (h : P ≤ Q) : P.support ⊆ Q.support :=
  fun z hz => Q.mem_support.mpr ((P.mem_support.mp hz).trans_le (h z))

lemma profile_eq_zero_of_notMem_support (hz : z ∉ P.support) : P z = 0 := not_not.mp hz

lemma profile_support_inf : (P ⊓ Q).support = P.support ∩ Q.support := by ext; simp

lemma profile_disjoint_iff_support_disjoint : Disjoint P Q ↔ Disjoint P.support Q.support := by
  rw [disjoint_iff_inf_le, Profile.le_def, Set.disjoint_left]
  simp only [Profile.inf_apply]
  change (∀ z, min (P z) (Q z) ≤ 0) ↔ ∀ ⦃a : Z G⦄, a ∈ P.support → a ∉ Q.support
  constructor
  · intro h z hz1 hz2
    exact not_lt.mpr (h z) (lt_min (P.mem_support.mp hz1) (Q.mem_support.mp hz2))
  · intro h z
    by_cases hp : P z = 0
    · simp [hp, Q.nonneg z]
    · have hq : Q z = 0 := by_contra fun hq => h hp hq
      simp [hq, P.nonneg z]

lemma profile_piece_le : P.piece S ≤ P := by
  by_cases h : MeasurableSet S
  · intro x
    rw [Profile.piece_apply _ h]
    exact indicator_le_self' (fun y _ => P.nonneg y) x
  · rw [Profile.piece, dif_neg h]; exact bot_le

lemma profile_piece_apply_of_mem (h : MeasurableSet S) (hz : z ∈ S) : P.piece S z = P z := by
  rw [Profile.piece_apply _ h, indicator_of_mem hz]

lemma profile_piece_apply_of_notMem (hz : z ∉ S) : P.piece S z = 0 := by
  by_cases h : MeasurableSet S
  · rw [Profile.piece_apply _ h, indicator_of_notMem hz]
  · rw [Profile.piece, dif_neg h, Profile.zero_apply]

lemma profile_support_piece (h : MeasurableSet S) : (P.piece S).support = S ∩ P.support := by
  ext x; by_cases hx : x ∈ S <;> simp [Profile.piece_apply _ h, hx]

lemma profile_step_apply_of_mem (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (hb : 0 ≤ b) (hz : z ∈ S) : Profile.step S b z = b := by
  rw [Profile.step_apply_of_nonneg hm hs hb, indicator_of_mem hz]

lemma profile_step_apply_of_notMem (hz : z ∉ S) (b : ℝ) : Profile.step S b z = 0 := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [Profile.step_apply h.1 h.2, indicator_of_notMem hz]
  · rw [Profile.step, dif_neg h, Profile.zero_apply]

lemma profile_step_zero : Profile.step (G := G) S 0 = 0 := by
  refine Profile.ext fun z => ?_
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [Profile.step_apply h.1 h.2, max_self]; simp
  · rw [Profile.step, dite_eq_right h]

lemma profile_step_le (h : ∀ z ∈ S, b ≤ P z) : Profile.step S b ≤ P := by
  by_cases hs : MeasurableSet S ∧ Bornology.IsBounded S
  · intro z
    rw [Profile.step_apply hs.1 hs.2]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact max_le (P.nonneg z) (h z hz)
    · rw [indicator_of_notMem hz]; exact P.nonneg z
  · rw [Profile.step, dif_neg hs]; exact bot_le

lemma profile_mass_zero : (0 : Profile G).mass = 0 := integral_zero _ _

lemma profile_disjoint_hypo {P Q : Profile G} (h : Disjoint P Q) : Disjoint P.hypo Q.hypo := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Profile.hypo_inf, h.eq_bot]
  exact Profile.hypo_zero

lemma profile_iUnion_hypo {f : ℕ → Profile G} (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    (⋃ n, (f n).hypo) = P.hypo := by
  refine (iUnion_subset fun n => Profile.hypo_mono (h n)).antisymm ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨n, hn⟩ := ((ht x.1).eventually (lt_mem_nhds hx')).exists
  exact mem_iUnion.mpr ⟨n, hx, hn⟩

lemma profile_finset_sup'_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Profile G) (x : Z G) :
    (s.sup' hs f) x = s.sup' hs (fun i => f i x) :=
  map_finset_sup' (⟨fun P => P x, fun _ _ => rfl⟩ : SupHom (Profile G) ℝ) hs f

lemma profile_finset_sup_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Profile G) (x : Z G) :
    (s.sup f) x = s.sup' hs (fun i => f i x) := by
  rw [← Finset.sup'_eq_sup hs, profile_finset_sup'_apply]

lemma profile_exists_box_cover (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Box, (∀ B ∈ s, B.mass < ε) ∧ P ≤ s.sup (Box.profile (G := G)) := by
  classical
  have hp : 0 < P.height + 1 := add_pos_of_nonneg_of_pos P.height_nonneg one_pos
  let e := min 0.54 (ε / (P.height + 1))
  have he : 0 < e := lt_min (by norm_num) (div_pos hε hp)
  let B (x : ℝ) : Box :=
    ⟨Band.ofEll (x - e / 2) e he (min_le_left ..), P.height, P.height_nonneg⟩
  have hcover : closure P.support ⊆ ⋃ x, (B x).band.strip := by
    intro z _
    refine mem_iUnion.mpr ⟨z.t, ?_⟩
    change z.t - e / 2 < z.t ∧ z.t < z.t - e / 2 + e
    constructor <;> linarith
  obtain ⟨s, hs⟩ := P.isCompact_closure_support.elim_finite_subcover _
    (fun x => (B x).band.isOpen_strip) hcover
  refine ⟨s.image B, ?_, ?_⟩
  · intro C h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h
    simp only [Box.mass, B, Band.ell_ofEll]
    have hmul : e * (P.height + 1) ≤ ε :=
      (le_div_iff₀ hp).mp (min_le_right 0.54 (ε / (P.height + 1)))
    have h1 : P.height * e < e * (P.height + 1) := by nlinarith
    linarith
  · intro z
    by_cases hz : P z = 0
    · rw [hz]; exact Profile.nonneg _ z
    obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.mp (hs (subset_closure hz))
    have hmem : B x ∈ s.image B := Finset.mem_image_of_mem B hx
    have hle : (B x).profile z ≤ (s.image B).sup (Box.profile (G := G)) z := by
      have hne : (s.image B).Nonempty := ⟨B x, hmem⟩
      rw [profile_finset_sup_apply hne]
      exact Finset.le_sup' (f := fun C : Box => C.profile z) hmem
    refine le_trans ?_ hle
    rw [Box.profile_of_mem _ hz']
    exact P.le_height z

lemma profile_induction_sup_clip {P Q : Profile G} (h : P ≤ Q)
    {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop} (hp : C P)
    (step : ∀ S, P ≤ S → S ≤ Q → C S → ∀ B : Box, B.mass < ε →
      C (S ⊔ Q ⊓ B.profile)) :
    C Q := by
  classical
  obtain ⟨s, he, hs⟩ := profile_exists_box_cover Q hε
  suffices C (P ⊔ Q ⊓ s.sup (Box.profile (G := G))) by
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
  profile_induction_sup_clip (C := C) (bot_le : (0 : Profile G) ≤ P) hε zero
    (fun _ _ _ h B hB => sup h (clip B hB))

end ProfileBasic

/-! ### Intensity lemmas (from `C07/E/Intensity.lean` and `C07/E/Cover.lean`) -/

section IntensityExt
variable {G : QGroup} (i : Intensity G) (P Q : Profile G)

lemma intensity_δ_eq : i.δ P Q = i.m (P ⊔ Q) - i.m (P ⊓ Q) := by
  rw [Intensity.δ, symmDiff_eq_sup_sdiff_inf]
  change i.μ.real ((P.hypo ∪ Q.hypo) \ (P.hypo ∩ Q.hypo)) = _
  rw [← Profile.hypo_sup, ← Profile.hypo_inf,
    measureReal_sdiff (Profile.hypo_mono (inf_le_left.trans le_sup_left))
      (Profile.measurableSet_hypo _) (i.finite _)]
  rfl

lemma intensity_δ_of_le {P Q : Profile G} (h : P ≤ Q) : i.δ P Q = i.m Q - i.m P := by
  rw [intensity_δ_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]

lemma intensity_finite_symmDiff : i.μ (symmDiff P.hypo Q.hypo) ≠ ⊤ :=
  ((P.isBounded_hypo.union Q.isBounded_hypo).subset symmDiff_subset_union).measure_lt_top.ne

lemma intensity_δ_inf_right (R : Profile G) : i.δ (P ⊓ R) (Q ⊓ R) ≤ i.δ P Q := by
  unfold Intensity.δ
  rw [Profile.hypo_inf, Profile.hypo_inf, ← inter_symmDiff_distrib_right]
  exact measureReal_mono inter_subset_left (intensity_finite_symmDiff i P Q)

lemma intensity_integral_haar_hypo {f : Z G → ℝ} (hf : Continuous f) :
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

lemma intensity_m_haar : (Intensity.haar G).m P = P.mass := by
  simpa only [Intensity.m, Profile.mass, setIntegral_const, smul_eq_mul, mul_one, one_mul] using
    (intensity_integral_haar_hypo P (f := fun _ => 1) continuous_const)

lemma profile_mass_sup_add_mass_inf : (P ⊔ Q).mass + (P ⊓ Q).mass = P.mass + Q.mass := by
  simpa only [intensity_m_haar] using (Intensity.haar G).m_sup_add_m_inf P Q

lemma intensity_integral_profile (B : Box) {f : ℝ → ℝ} (hf : Measurable f) :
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

lemma intensity_m_profile (B : Box) : i.m B.profile = B.mass := by
  simpa only [Intensity.m, Box.mass, Band.ell, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le)] using
    intensity_integral_profile i B (f := fun _ => 1) measurable_const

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
    filter_upwards [(B.band.isOpen_strip.inter (hU.preimage Z.continuous_g)).mem_nhds hz] with y hy
    rwa [B.sector_apply hU.measurableSet, indicator_of_mem hy]
  · contradiction

lemma box_lsc_profile (B : Box) : (B.profile (G := G)).Lsc := by
  have h : B.sector (univ : Set G) = B.profile := by
    refine Profile.ext fun z => ?_
    rw [B.sector_apply MeasurableSet.univ, B.profile_apply, preimage_univ, inter_univ]
  rw [← h]
  exact box_lsc_sector B isOpen_univ

end IntensityExt

/-! ### Box intersections and rectangles (from `Cover.lean` and `Rectangle.lean`) -/

section BoxCoverRect
variable {G : QGroup}

lemma box_disjoint_profile {A B : Box} (h : A.band.Disj B.band) :
    Disjoint (A.profile (G := G)) B.profile :=
  (profile_disjoint_iff_support_disjoint ..).mpr
    (h.disjoint_strip.mono A.support_profile_subset B.support_profile_subset)

lemma box_exists_or_disjoint_profile (A B : Box) :
    Disjoint (A.profile (G := G)) B.profile ∨
      ∃ C : Box, C ≤ A ∧ C ≤ B ∧ A.profile (G := G) ⊓ B.profile = C.profile := by
  by_cases h : A.band.Disj B.band
  · exact .inl (box_disjoint_profile h)
  let C : Box := ⟨A.band.inter B.band h, A.h ⊓ B.h, le_inf A.h_nonneg B.h_nonneg⟩
  have ha : C ≤ A := ⟨Band.inter_le_left h, inf_le_left⟩
  have hb : C ≤ B := ⟨Band.inter_le_right h, inf_le_right⟩
  refine .inr ⟨C, ha, hb, le_antisymm ?_ (le_inf (Box.profile_mono ha) (Box.profile_mono hb))⟩
  refine C.le_profile_iff.mpr ⟨?_, fun z => min_le_min (A.profile_le z) (B.profile_le z)⟩
  rw [profile_support_inf]
  have hs : (C.band.strip (G := G)) = A.band.strip ∩ B.band.strip := by
    simp only [Band.strip, C, Band.carrier_inter, preimage_inter]
  rw [hs]
  exact inter_subset_inter A.support_profile_subset B.support_profile_subset

lemma box_band_box_le {B : Box} {s : ℝ} (hs : s ≤ B.h) : B.band.box s ≤ B :=
  ⟨le_rfl, max_le hs B.h_nonneg⟩

lemma box_box_le_box {A B : Box} {s t : ℝ} (hab : A.band ≤ B.band) (hst : s ≤ t) :
    A.band.box s ≤ B.band.box t :=
  ⟨hab, max_le_max_right 0 hst⟩

variable (B : Box) (P : Profile G)

lemma box_measurableSet_zone (s : ℝ) : MeasurableSet (B.zone P s) :=
  B.band.measurableSet_strip.inter (measurableSet_le measurable_const P.measurable)

lemma box_zone_subset_strip (s : ℝ) : B.zone P s ⊆ B.band.strip := inter_subset_left

lemma box_isBounded_zone (s : ℝ) : Bornology.IsBounded (B.zone P s) :=
  B.band.isBounded_strip.subset (box_zone_subset_strip B P s)

lemma box_zone_clip {s : ℝ} (hs : s ≤ B.h) :
    B.zone (P ⊓ B.profile) s = B.zone P s := by
  ext z
  simp only [Box.zone, mem_inter_iff, mem_setOf_eq, Profile.inf_apply, le_min_iff]
  refine and_congr_right fun hz => ?_
  rw [B.profile_of_mem hz, and_iff_left hs]

lemma box_step_le_profile {M : Set (Z G)} (hM : M ⊆ B.band.strip) {s : ℝ} (hs : s ≤ B.h) :
    Profile.step M s ≤ B.profile :=
  profile_step_le _ fun _ hz => hs.trans (B.profile_of_mem (hM hz)).ge

def boxLayer (s : ℝ) : Profile G := Profile.step (B.zone P s) s

lemma boxLayer_le (s : ℝ) : boxLayer B P s ≤ P :=
  profile_step_le _ fun _ hz => hz.2

lemma boxLayer_le_profile {s : ℝ} (hs : s ≤ B.h) : boxLayer B P s ≤ B.profile :=
  box_step_le_profile B (box_zone_subset_strip B P s) hs

def boxStairs (s : Finset (Icc 0 B.h)) : Profile G :=
  s.sup fun x => boxLayer B P x

lemma boxStairs_mono : Monotone (boxStairs B P) := fun _ _ h => Finset.sup_mono h

lemma boxStairs_le (s) : boxStairs B P s ≤ P :=
  Finset.sup_le fun _ _ => boxLayer_le B P _

lemma boxLayer_le_boxStairs {x : Icc 0 B.h} {s : Finset (Icc 0 B.h)} (h : x ∈ s) :
    boxLayer B P x ≤ boxStairs B P s :=
  Finset.le_sup (f := fun x : Icc 0 B.h => boxLayer B P x) h

lemma box_exists_stairs {P : Profile G} (hp : P ≤ B.profile) :
    ∃ s : ℕ → Finset (Icc 0 B.h), Monotone s ∧
      ∀ z, Tendsto (fun n => boxStairs B P (s n) z) atTop (𝓝 (P z)) := by
  classical
  let f (x : {q : ℚ // (q : ℝ) ∈ Icc 0 B.h}) : Icc 0 B.h := ⟨x.val, x.property⟩
  obtain ⟨t, hm, ht⟩ := exists_seq_monotone_tendsto_atTop_atTop
    (Finset {q : ℚ // (q : ℝ) ∈ Icc 0 B.h})
  refine ⟨fun n => (t n).image f, fun i j h => Finset.image_subset_image (hm h), ?_⟩
  intro z
  refine tendsto_order.mpr ⟨?_, fun b hb => .of_forall fun n =>
    (boxStairs_le B P _ z).trans_lt hb⟩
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
    profile_step_apply_of_mem (box_measurableSet_zone B P _) (box_isBounded_zone B P _)
      (f x).2.1 hx
  exact (hl.trans_le he.ge).trans_le
    (boxLayer_le_boxStairs B P (Finset.mem_image_of_mem f (Finset.singleton_subset_iff.mp hn)) z)

private lemma piece_boxLayer {M : Set (Z G)} (hm : MeasurableSet M) (x : ℝ) :
    (boxLayer B P x).piece M = Profile.step (M ∩ B.zone P x) x := by
  classical
  have hz := box_measurableSet_zone B P x
  have hb := box_isBounded_zone B P x
  refine Profile.ext fun z => ?_
  rw [Profile.piece_apply _ hm, Profile.step_apply (hm.inter hz) (hb.subset inter_subset_right)]
  simp only [indicator, mem_inter_iff, boxLayer, Profile.step_apply hz hb, ite_and]

private lemma sup_piece {M : Set (Z G)} (hm : MeasurableSet M) (X Y : Profile G) :
    ∃ M₁ M₂ : Set (Z G), MeasurableSet M₁ ∧ MeasurableSet M₂ ∧
      (X ⊔ Y).piece M = X.piece M₁ ⊔ Y.piece M₂ ∧ Disjoint (X.piece M₁) (Y.piece M₂) := by
  classical
  let A := {z : Z G | Y z ≤ X z}
  have ha : MeasurableSet A := measurableSet_le Y.measurable X.measurable
  refine ⟨M ∩ A, M ∩ Aᶜ, hm.inter ha, hm.inter ha.compl, ?_, ?_⟩
  · refine Profile.ext fun z => ?_
    rw [Profile.piece_apply _ hm, Profile.sup_apply,
      Profile.piece_apply _ (hm.inter ha), Profile.piece_apply _ (hm.inter ha.compl)]
    simp only [indicator, Profile.sup_apply, mem_inter_iff, A, mem_compl_iff,
      mem_setOf_eq, ite_and, ite_not]
    split_ifs with _ h
    · rw [max_eq_left h, max_eq_left (X.nonneg _)]
    · rw [max_eq_right (le_of_not_ge h), max_eq_right (Y.nonneg _)]
    · rw [max_self]
  · rw [profile_disjoint_iff_support_disjoint, profile_support_piece _ (hm.inter ha),
      profile_support_piece _ (hm.inter ha.compl)]
    exact Set.disjoint_left.mpr fun _ h h' => h'.1.2 h.1.2

lemma box_induction_stairs {C : Profile G → Prop}
    (step : ∀ {x : ℝ} {M : Set (Z G)}, 0 ≤ x → x ≤ B.h →
      MeasurableSet M → M ⊆ B.band.strip → Profile.step M x ≤ P → C (Profile.step M x))
    (sup : ∀ {X Y}, X ≤ P → Y ≤ P → Disjoint X Y → C X → C Y → C (X ⊔ Y))
    (s : Finset (Icc 0 B.h)) :
    C (boxStairs B P s) := by
  classical
  suffices ∀ M, MeasurableSet M → C ((boxStairs B P s).piece M) by
    have e : (boxStairs B P s).piece univ = boxStairs B P s :=
      Profile.ext fun _ => profile_piece_apply_of_mem _ .univ trivial
    exact e ▸ this _ .univ
  induction s using Finset.induction_on with
  | empty =>
    intro M _
    have h0 : ((boxStairs B P ∅).piece M) = Profile.step ∅ 0 := by
      rw [boxStairs, Finset.sup_empty, profile_step_zero]
      exact le_antisymm (profile_piece_le _) bot_le
    rw [h0]
    exact step le_rfl B.h_nonneg .empty (empty_subset _) (by rw [profile_step_zero]; exact bot_le)
  | @insert x s _ ih =>
    intro M hm
    change C ((((insert x s).sup (fun y => boxLayer B P y)) : Profile G).piece M)
    rw [Finset.sup_insert]
    obtain ⟨M₁, M₂, h₁, h₂, e, hd⟩ := sup_piece hm (boxLayer B P x) (boxStairs B P s)
    rw [show Finset.sup s (fun y => boxLayer B P y) = boxStairs B P s from rfl, e]
    have hx : (boxLayer B P x).piece M₁ ≤ P :=
      (profile_piece_le _).trans (boxLayer_le B P _)
    refine sup hx ((profile_piece_le _).trans (boxStairs_le B P s)) hd ?_ (ih M₂ h₂)
    rw [piece_boxLayer B P h₁] at hx ⊢
    exact step x.2.1 x.2.2 (h₁.inter (box_measurableSet_zone B P _))
      (inter_subset_right.trans (box_zone_subset_strip B P _)) hx

lemma intensity_tendsto_m (i : Intensity G) {P : Profile G} {f : ℕ → Profile G}
    (hm : Monotone f) (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => i.m (f n)) atTop (𝓝 (i.m P)) := by
  have hp : IntegrableOn (fun _ : Z G × ℝ => (1 : ℝ)) P.hypo i.μ :=
    i.integrableOn_hypo P continuous_const
  rw [← profile_iUnion_hypo P h ht] at hp
  have ht' := tendsto_setIntegral_of_monotone (fun _ => Profile.measurableSet_hypo _)
    (Profile.hypo_mono.comp hm) hp
  rw [profile_iUnion_hypo P h ht] at ht'
  simpa only [setIntegral_const, smul_eq_mul, mul_one, Intensity.m] using ht'

lemma intensity_tendsto_m_stairs (i : Intensity G) (B : Box) {P : Profile G} (hp : P ≤ B.profile) :
    Tendsto (fun s => i.m (boxStairs B P s)) atTop (𝓝 (i.m P)) := by
  apply tendsto_order.mpr
  refine ⟨?_, fun _ h => .of_forall fun _ =>
    (i.m_mono (boxStairs_le B P _)).trans_lt h⟩
  intro a ha
  obtain ⟨s, hm, ht⟩ := box_exists_stairs B hp
  have hu := intensity_tendsto_m i ((boxStairs_mono B P).comp hm) (fun _ => boxStairs_le B P _) ht
  obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds ha)).exists
  filter_upwards [eventually_ge_atTop (s n)] with t h
  exact lt_of_lt_of_le hn (i.m_mono (boxStairs_mono B P h))

end BoxCoverRect

end Conjectures.Bsd.ClosureC07KernelAux
