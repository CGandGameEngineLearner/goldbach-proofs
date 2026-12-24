import Conjectures.Bsd.ClosureExportRadcomProviders2

/-!
Box, Band subdivision, Profile, and Intensity helper lemmas for
`Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Slot/BoxPartition, C08/Profile/{Basic,Mass}, C07/E/{Intensity,BoxProfile,Cover,Rectangle}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Set MeasureTheory Filter Topology
open scoped symmDiff ENNReal
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

/-! ### Band partitions and subdivisions -/

section BandPart
variable {a b c : ℝ} {ι κ : Type*} {f : ι → Band} {g : κ → Band} {I : Band}

lemma band_oc_subset_oc {I J : Band} (h : I ≤ J) : I.oc ⊆ J.oc :=
  Ioc_subset_Ioc h.1 h.2

lemma band_disj_oc {I J : Band} (h : I.Disj J) : Disjoint I.oc J.oc := by
  rcases h with h | h
  · exact disjoint_left.mpr fun _ hx hy => by linarith [hx.2, hy.1]
  · exact disjoint_left.mpr fun _ hx hy => by linarith [hx.1, hy.2]

lemma band_disj_mono {I J I' J' : Band} (h : I.Disj J) (g : I' ≤ I) (g' : J' ≤ J) :
    I'.Disj J' := by
  rcases h with h | h
  · exact Or.inl (by linarith [g.2, g'.1])
  · exact Or.inr (by linarith [g'.2, g.1])

lemma band_part_mem_iff (p : Band.Partition a b f) {x : ℝ} :
    x ∈ Ioc a b ↔ ∃ i, x ∈ (f i).oc := by
  rw [← p.union_oc, mem_iUnion]

lemma band_part_cover (p : Band.Partition a b f) {x : ℝ} (h : x ∈ Ioc a b) :
    ∃ i, x ∈ (f i).oc := (band_part_mem_iff p).mp h

lemma band_part_subset (p : Band.Partition a b f) (i : ι) : (f i).oc ⊆ Ioc a b :=
  fun _ h => (band_part_mem_iff p).mpr ⟨i, h⟩

lemma band_part_lo_ge (p : Band.Partition a b f) (i : ι) : a ≤ (f i).lo :=
  ((Ioc_subset_Ioc_iff (f i).lo_lt_hi).mp (band_part_subset p i)).2

lemma band_part_hi_le (p : Band.Partition a b f) (i : ι) : (f i).hi ≤ b :=
  (band_part_subset p i (f i).hi_mem_oc).2

lemma band_sub_le (p : I.Subdivision f) (i : ι) : f i ≤ I :=
  ⟨band_part_lo_ge p i, band_part_hi_le p i⟩

lemma band_part_append (p : Band.Partition a b f) (q : Band.Partition b c g)
    (hab : a ≤ b) (hbc : b ≤ c) :
    Band.Partition a c (Sum.elim f g) := by
  have d (i : ι) (j : κ) : (f i).Disj (g j) := Or.inl ((band_part_hi_le p i).trans (band_part_lo_ge q j))
  constructor
  · rintro (i | i) (j | j) h
    · exact p.disj (ne_of_apply_ne _ h)
    · exact d i j
    · exact (d j i).symm
    · exact q.disj (ne_of_apply_ne _ h)
  · rw [iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, p.union_oc, q.union_oc]
    exact Ioc_union_Ioc_eq_Ioc hab hbc

lemma band_partition_empty [IsEmpty ι] (hab : b ≤ a) : Band.Partition a b f :=
  ⟨fun i => isEmptyElim i, by simp [hab]⟩

lemma band_part_lo_notMem (p : Band.Partition a b f) (i j : ι) :
    (f i).lo ∉ (f j).carrier := by
  rw [Band.mem_carrier]
  rcases eq_or_ne i j with rfl | h
  · simp
  · have := (f i).lo_lt_hi
    rcases p.disj h with h' | h' <;> intro hm <;> linarith [hm.1, hm.2]

lemma band_part_endpoint_sum [Fintype ι] (p : Band.Partition a b f) (hab : a ≤ b)
    {M : Type*} [AddCommMonoid M] (u : ℝ → M) :
    u a + ∑ i, u (f i).hi = u b + ∑ i, u (f i).lo := by
  let r (j : Option ι) := j.elim a (fun i => (f i).hi)
  let l (j : Option ι) := j.elim b (fun i => (f i).lo)
  have ll i : (f i).lo < b := (f i).lo_lt_hi.trans_le (band_part_hi_le p i)
  have il : Function.Injective l := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact ((ll j).ne h.symm).elim
    · exact ((ll i).ne h).elim
    · congr 1
      by_contra n
      change (f i).lo = (f j).lo at h
      exact (Band.not_disj.mpr ⟨h ▸ (f i).lo_lt_hi, h.symm ▸ (f j).lo_lt_hi⟩) (p.disj n)
  have lr (j : Option ι) : ∃ k, r k = l j := by
    have lh : l j ∈ Icc a b := by
      cases j with
      | none => exact ⟨hab, le_rfl⟩
      | some i => exact ⟨band_part_lo_ge p i, (ll i).le⟩
    rcases lh.1.eq_or_lt with e | e
    · exact ⟨none, e⟩
    obtain ⟨k, g⟩ := band_part_cover p ⟨e, lh.2⟩
    refine ⟨some k, le_antisymm ?_ g.2⟩
    cases j with
    | none => exact band_part_hi_le p k
    | some i => exact le_of_not_gt fun lt => band_part_lo_notMem p i k ⟨g.1, lt⟩
  choose e he using lr
  have bij : Function.Bijective e :=
    Finite.injective_iff_bijective.mp (fun i j h => il (by rw [← he, ← he, h]))
  have h := bij.sum_comp (fun i => u (r i))
  simp only [he, Fintype.sum_option] at h
  exact h.symm

lemma band_part_sum_diff [Fintype ι] (p : Band.Partition a b f) (hab : a ≤ b)
    {M : Type*} [AddCommGroup M] (u : ℝ → M) :
    ∑ i, (u (f i).hi - u (f i).lo) = u b - u a := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (u a)]
  exact band_part_endpoint_sum p hab u

lemma band_sub_sum_ell [Fintype ι] (p : I.Subdivision f) : ∑ i, (f i).ell = I.ell :=
  band_part_sum_diff p I.lo_lt_hi.le id

lemma band_sub_sum_dNu [Fintype ι] (p : I.Subdivision f) : ∑ i, (f i).dNu = I.dNu :=
  band_part_sum_diff p I.lo_lt_hi.le Real.exp

lemma band_sub_sum_withBand_mass [Fintype ι] {B : Box} (q : B.band.Subdivision f) :
    ∑ i, (B.withBand (f i)).mass = B.mass := by
  simp only [Box.mass, Box.h_withBand, Box.band_withBand, ← Finset.mul_sum, band_sub_sum_ell q]

private lemma ioc_subset_biUnion_ioc (n : ℕ) (x : ℕ → ℝ) :
    Ioc (x 0) (x n) ⊆ ⋃ i ∈ Finset.range n, Ioc (x i) (x (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro y hy
    rcases le_or_gt y (x n) with hyn | hyn
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ih ⟨hy.1, hyn⟩)
      exact mem_iUnion₂.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hyi⟩
    · exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ⟨hyn, hy.2⟩⟩

lemma band_partition_chain {n : ℕ} (x : ℕ → ℝ) (hx : Monotone x) {f : Fin n → Band}
    (lo : ∀ i, (f i).lo = x i) (hi : ∀ i, (f i).hi = x (i.val + 1)) :
    Band.Partition (x 0) (x n) f := by
  constructor
  · intro i j h
    rw [Band.Disj, lo, lo, hi, hi]
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (hx h)
    · exact Or.inr (hx h)
  · refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rw [Band.oc, lo, hi]
      exact Ioc_subset_Ioc (hx (Nat.zero_le _)) (hx i.isLt)
    · refine (ioc_subset_biUnion_ioc n x).trans (iUnion₂_subset fun i hi' => ?_)
      let j : Fin n := ⟨i, Finset.mem_range.mp hi'⟩
      refine Subset.trans ?_ (subset_iUnion _ j)
      rw [Band.oc, lo, hi]

lemma band_partition_uniform (a : ℝ) (n : ℕ) {δ : ℝ} (d : 0 < δ) (s : δ ≤ 0.54) :
    Band.Partition a (a + n * δ) (fun i : Fin n => Band.ofEll (a + i.val * δ) δ d s) := by
  have mono : Monotone (fun i : ℕ => a + i * δ) := by
    intro i j h; dsimp; gcongr
  simpa using band_partition_chain _ mono (f := fun i : Fin n => Band.ofEll (a + i.val * δ) δ d s)
    (fun _ => rfl) (fun _ => by simp [add_mul, add_assoc])

lemma band_exists_partition_uniform {a b δ : ℝ} (hab : δ ≤ b - a)
    (d : 0 < δ) (s : δ ≤ 0.54) :
    ∃ (n : ℕ) (f : Fin n → Band) (e : ℝ), Band.Partition a b f ∧
      δ / 2 < e ∧ e ≤ δ ∧ ∀ i, (f i).ell = e := by
  let n := ⌈(b - a) / δ⌉₊
  have hd : 0 < (b - a) / δ := div_pos (d.trans_le hab) d
  have hn : (0 : ℝ) < n := hd.trans_le (Nat.le_ceil _)
  let e := (b - a) / n
  have elo : δ / 2 < e := by
    have h : (n : ℝ) - 1 < (b - a) / δ := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hd.le)
    rw [lt_div_iff₀ d] at h
    exact (lt_div_iff₀ hn).mpr (by linarith only [hab, h])
  have ehi : e ≤ δ := (div_le_iff₀' hn).mpr ((div_le_iff₀ d).mp (Nat.le_ceil _))
  have eq : a + n * e = b := by
    rw [← eq_sub_iff_add_eq']
    exact mul_div_cancel₀ _ hn.ne'
  have p := band_partition_uniform a n ((half_pos d).trans elo) (ehi.trans s)
  rw [eq] at p
  exact ⟨n, _, e, p, elo, ehi, fun _ => Band.ell_ofEll ..⟩

lemma band_exists_subdivision_fine (I : Band) {δ : ℝ} (d : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), I.Subdivision f ∧ ∀ i, (f i).ell ≤ δ := by
  have h : I.lo < I.hi := I.lo_lt_hi
  obtain ⟨n, f, _, p, _, ehi, fe⟩ :=
    band_exists_partition_uniform (a := I.lo) (b := I.hi)
      (δ := min (min δ 0.54) (I.hi - I.lo)) (min_le_right ..)
      (lt_min (lt_min d (by norm_num)) (sub_pos.mpr h))
      (min_le_of_left_le (min_le_right ..))
  exact ⟨_, inferInstance, f, p, fun i =>
    (fe i).trans_le (ehi.trans (min_le_of_left_le (min_le_left ..)))⟩

lemma box_le_of_subdivision (B : Box) (C : ℝ) {x y : ℝ}
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), B.band.Subdivision g →
      x - y ≤ C * ∑ i, (g i).dNu * (g i).ell) : x ≤ y := by
  let c := max C 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine sub_nonpos.mp (le_of_forall_pos_le_add ?_)
  intro ε hε
  obtain ⟨κ, ik, g, p, m⟩ := band_exists_subdivision_fine B.band (δ := ε / (c * B.band.dNu)) (by
    have := B.band.dNu_pos; positivity)
  rw [zero_add]
  calc
    x - y ≤ C * ∑ i, (g i).dNu * (g i).ell := h g p
    _ ≤ c * ∑ i, (g i).dNu * (ε / (c * B.band.dNu)) :=
      mul_le_mul (le_max_left ..)
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (m i) (g i).dNu_pos.le)
        (Finset.sum_nonneg fun i _ => mul_nonneg (g i).dNu_pos.le (g i).ell_pos.le) hc.le
    _ = ε := by
      rw [← Finset.sum_mul, band_sub_sum_dNu p, ← mul_assoc,
        mul_div_cancel₀ _ (mul_pos hc B.band.dNu_pos).ne']

end BandPart

/-! ### Profile basics -/

section ProfileBasic
variable {G : QGroup} {ι : Type*} (P Q : Profile G) {S : Set (Z G)} {a b : ℝ} {z : Z G}

lemma profile_support_inf : (P ⊓ Q).support = P.support ∩ Q.support := by ext; simp

lemma profile_disjoint_iff_support : Disjoint P Q ↔ Disjoint P.support Q.support := by
  rw [disjoint_iff_inf_le, Profile.le_def, Set.disjoint_left]
  simp [← not_lt, not_and, bot_eq_zero]

lemma profile_piece_le : P.piece S ≤ P := by
  by_cases h : MeasurableSet S
  · intro x
    rw [Profile.piece_apply _ h]
    exact indicator_le_self' (fun y _ => P.nonneg y) x
  · rw [Profile.piece, dite_eq_right h]; exact zero_le

lemma profile_piece_apply_of_mem (h : MeasurableSet S) (hz : z ∈ S) : P.piece S z = P z := by
  rw [Profile.piece_apply _ h, indicator_of_mem hz]

lemma profile_piece_apply_of_notMem (hz : z ∉ S) : P.piece S z = 0 := by
  by_cases h : MeasurableSet S
  · rw [Profile.piece_apply _ h, indicator_of_notMem hz]
  · rw [Profile.piece, dite_eq_right h, Profile.zero_apply]

lemma profile_support_piece (h : MeasurableSet S) : (P.piece S).support = S ∩ P.support := by
  ext x; by_cases hx : x ∈ S <;> simp [Profile.piece_apply _ h, hx]

lemma profile_step_apply_of_mem (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (hb : 0 ≤ b) (hz : z ∈ S) : Profile.step S b z = b := by
  rw [Profile.step_apply_of_nonneg hm hs hb, indicator_of_mem hz]

lemma profile_step_apply_of_notMem (hz : z ∉ S) (b : ℝ) : Profile.step S b z = 0 := by
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · rw [Profile.step_apply h.1 h.2, indicator_of_notMem hz]
  · rw [Profile.step, dite_eq_right h, Profile.zero_apply]

lemma profile_step_zero : Profile.step (G := G) S 0 = 0 := by
  apply Profile.ext
  intro z
  by_cases h : MeasurableSet S ∧ Bornology.IsBounded S
  · simp [Profile.step_apply_of_nonneg h.1 h.2 le_rfl]
  · rw [Profile.step, dite_eq_right h]

lemma profile_step_le (h : ∀ z ∈ S, b ≤ P z) : Profile.step S b ≤ P := by
  by_cases hs : MeasurableSet S ∧ Bornology.IsBounded S
  · intro z
    rw [Profile.step_apply hs.1 hs.2]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact max_le (P.nonneg z) (h z hz)
    · rw [indicator_of_notMem hz]; exact P.nonneg z
  · rw [Profile.step, dite_eq_right hs]; exact zero_le

lemma profile_eq_zero_of_notMem_support (hz : z ∉ P.support) : P z = 0 := not_not.mp hz

lemma profile_map_sup_disjoint {M : Type*} [AddCommMonoid M]
    (m : Profile G → M) (h0 : m 0 = 0)
    (hdisj : ∀ {P Q : Profile G}, Disjoint P Q → m (P ⊔ Q) = m P + m Q)
    {F : ι → Profile G} (h : Pairwise (fun a b => Disjoint (F a) (F b)))
    (s : Finset ι) : m (s.sup F) = ∑ a ∈ s, m (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty]; exact h0
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, hdisj, ih]
    exact Finset.disjoint_sup_right.mpr fun _ hb => h (ne_of_mem_of_not_mem hb ha).symm

end ProfileBasic

/-! ### Intensity and Box profile lemmas -/

section IntensityBox
variable {G : QGroup} {ι : Type*} (i : Intensity G) (P Q R : Profile G)

lemma intensity_delta_eq : i.δ P Q = i.m (P ⊔ Q) - i.m (P ⊓ Q) := by
  rw [Intensity.δ, symmDiff_eq_sup_sdiff_inf]
  change i.μ.real ((P.hypo ∪ Q.hypo) \ (P.hypo ∩ Q.hypo)) = _
  rw [← Profile.hypo_sup, ← Profile.hypo_inf,
    measureReal_sdiff (Profile.hypo_mono (inf_le_left.trans le_sup_left))
      (Profile.measurableSet_hypo _) (i.finite _)]
  rfl

lemma intensity_delta_of_le {P Q : Profile G} (h : P ≤ Q) : i.δ P Q = i.m Q - i.m P := by
  rw [intensity_delta_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]

lemma intensity_finite_symmDiff : i.μ (symmDiff P.hypo Q.hypo) ≠ ⊤ :=
  ((P.isBounded_hypo.union Q.isBounded_hypo).subset symmDiff_subset_union).measure_lt_top.ne

lemma intensity_delta_inf_right : i.δ (P ⊓ R) (Q ⊓ R) ≤ i.δ P Q := by
  unfold Intensity.δ
  rw [Profile.hypo_inf, Profile.hypo_inf, ← inter_symmDiff_distrib_right]
  exact measureReal_mono inter_subset_left (intensity_finite_symmDiff i P Q)

lemma intensity_delta_inf_left : i.δ (P ⊓ Q) (P ⊓ R) ≤ i.δ Q R := by
  rw [inf_comm P, inf_comm P]
  exact intensity_delta_inf_right i Q R P

lemma intensity_delta_eq_zero : i.δ P Q = 0 ↔ P.hypo =ᵐ[i.μ] Q.hypo := by
  rw [Intensity.δ, measureReal_eq_zero_iff (intensity_finite_symmDiff i P Q),
    measure_symmDiff_eq_zero_iff]

lemma intensity_m_congr {P Q : Profile G} (h : i.δ P Q = 0) : i.m P = i.m Q :=
  measureReal_congr ((intensity_delta_eq_zero i P Q).mp h)

lemma intensity_M_congr {P Q : Profile G} (h : i.δ P Q = 0) : i.M P = i.M Q :=
  setIntegral_congr_set ((intensity_delta_eq_zero i P Q).mp h)

lemma intensity_m_sup_of_disjoint {P Q : Profile G} (h : Disjoint P Q) :
    i.m (P ⊔ Q) = i.m P + i.m Q := by
  rw [← i.m_sup_add_m_inf, h.eq_bot, bot_eq_zero, i.m_zero, add_zero]

lemma intensity_M_sup_of_disjoint {P Q : Profile G} (h : Disjoint P Q) :
    i.M (P ⊔ Q) = i.M P + i.M Q := by
  rw [← i.M_sup_add_M_inf, h.eq_bot, bot_eq_zero, i.M_zero, add_zero]

lemma intensity_m_sup_disjoint {F : ι → Profile G}
    (h : Pairwise (fun a b => Disjoint (F a) (F b))) (s : Finset ι) :
    i.m (s.sup F) = ∑ a ∈ s, i.m (F a) :=
  profile_map_sup_disjoint i.m i.m_zero (intensity_m_sup_of_disjoint i) h s

lemma intensity_M_sup_disjoint {F : ι → Profile G}
    (h : Pairwise (fun a b => Disjoint (F a) (F b))) (s : Finset ι) :
    i.M (s.sup F) = ∑ a ∈ s, i.M (F a) :=
  profile_map_sup_disjoint i.M i.M_zero (intensity_M_sup_of_disjoint i) h s

lemma intensity_integral_profile (B : Box) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x in (B.profile (G := G)).hypo, f x.1.t ∂i.μ = B.h * ∫ t in Ioo B.lo B.hi, f t := by
  rw [B.hypo_profile]
  calc
    ∫ x in B.strip ×ˢ Ico 0 B.h, f x.1.t ∂i.μ
        = ∫ y in Ioo B.lo B.hi ×ˢ Ico 0 B.h, f y.1 ∂(i.μ.map (fun x => (x.1.t, x.2))) :=
      (setIntegral_map (measurableSet_Ioo.prod measurableSet_Ico)
        (hf.comp measurable_fst).aestronglyMeasurable
        i.marginal_preserving.measurable.aemeasurable).symm
    _ = B.h * ∫ t in Ioo B.lo B.hi, f t := by
      rw [i.marginal]
      simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr Ico_subset_Ici_self, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal B.h_nonneg, mul_comm] using
        setIntegral_prod_mul (μ := volume) (ν := volume.restrict (Ici (0 : ℝ)))
          f (fun _ => 1) (Ioo B.lo B.hi) (Ico 0 B.h)

lemma intensity_m_profile (B : Box) : i.m (B.profile (G := G)) = B.mass := by
  simpa only [Intensity.m, Box.mass, Band.ell, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le)] using
    intensity_integral_profile i B (f := fun _ => 1) measurable_const

lemma intensity_m_le_mass {B : Box} {P : Profile G} (h : P ≤ B.profile) :
    i.m P ≤ B.mass :=
  (i.m_mono h).trans (intensity_m_profile i B).le

lemma intensity_nuLo_mul_m_le_M {B : Box} {P : Profile G} (h : P ≤ B.profile) :
    B.nuLo * i.m P ≤ i.M P := by
  rw [mul_comm, Intensity.m, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (i.integrableOn_hypo P continuous_const)
    (i.integrableOn_R P) P.measurableSet_hypo (fun x hx => ?_)
  have h' := Profile.hypo_mono h hx
  rw [B.hypo_profile] at h'
  exact (B.nuLo_lt_R h'.1).le

lemma intensity_M_le_nuHi_mul_m {B : Box} {P : Profile G} (h : P ≤ B.profile) :
    i.M P ≤ B.nuHi * i.m P := by
  rw [mul_comm, Intensity.m, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (i.integrableOn_R P)
    (i.integrableOn_hypo P continuous_const) P.measurableSet_hypo (fun x hx => ?_)
  have h' := Profile.hypo_mono h hx
  rw [B.hypo_profile] at h'
  exact (B.R_lt_nuHi h'.1).le

lemma box_disjoint_profile {A B : Box} (h : A.band.Disj B.band) :
    Disjoint (A.profile (G := G)) B.profile :=
  (profile_disjoint_iff_support ..).mpr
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
  have : (C.strip (G := G)) = A.strip ∩ B.strip := by
    simp only [Band.strip, C, Band.carrier_inter, preimage_inter]
  rw [this]
  exact inter_subset_inter A.support_profile_subset B.support_profile_subset

lemma intensity_m_box_sup {B : ι → Box}
    (hd : Pairwise (fun a b => (B a).band.Disj (B b).band)) (s : Finset ι) :
    i.m (s.sup fun a => (B a).profile) = ∑ a ∈ s, (B a).mass := by
  rw [intensity_m_sup_disjoint i (fun _ _ h => box_disjoint_profile (hd h))]
  simp only [intensity_m_profile]

lemma subdiv_disjoint_clips {B : Box} {f : ι → Band} (p : B.band.Subdivision f) (P : Profile G) :
    Pairwise fun a b => Disjoint (P ⊓ (B.withBand (f a)).profile)
      (P ⊓ (B.withBand (f b)).profile) :=
  fun _ _ h => (box_disjoint_profile (p.disj h)).mono inf_le_right inf_le_right

lemma subdiv_delta_profile [Fintype ι] {B : Box} {f : ι → Band} (p : B.band.Subdivision f) :
    i.δ B.profile (Finset.univ.sup fun a => (B.withBand (f a)).profile) = 0 := by
  rw [i.δ_comm, intensity_delta_of_le i
    (Finset.sup_le fun a _ => Box.profile_mono (B.withBand_le (band_sub_le p a))),
    intensity_m_profile i B,
    intensity_m_box_sup i (show Pairwise (fun a b =>
      (B.withBand (f a)).band.Disj (B.withBand (f b)).band) from p.disj),
    band_sub_sum_withBand_mass p, sub_self]

lemma subdiv_delta_clips [Fintype ι] {B : Box} {f : ι → Band} (p : B.band.Subdivision f)
    (P : Profile G) :
    i.δ (P ⊓ B.profile) (Finset.univ.sup fun a => P ⊓ (B.withBand (f a)).profile) = 0 := by
  rw [← Finset.sup_inf_distrib_left]
  exact ((intensity_delta_inf_left i P B.profile _).trans (subdiv_delta_profile i p).le).antisymm
    (i.δ_nonneg ..)

lemma subdiv_m_clips [Fintype ι] {B : Box} {f : ι → Band} (p : B.band.Subdivision f)
    (P : Profile G) :
    i.m (P ⊓ B.profile) = ∑ a, i.m (P ⊓ (B.withBand (f a)).profile) :=
  (intensity_m_congr i (subdiv_delta_clips i p P)).trans
    (intensity_m_sup_disjoint i (subdiv_disjoint_clips p P) _)

lemma subdiv_M_clips [Fintype ι] {B : Box} {f : ι → Band} (p : B.band.Subdivision f)
    (P : Profile G) :
    i.M (P ⊓ B.profile) = ∑ a, i.M (P ⊓ (B.withBand (f a)).profile) :=
  (intensity_M_congr i (subdiv_delta_clips i p P)).trans
    (intensity_M_sup_disjoint i (subdiv_disjoint_clips p P) _)

end IntensityBox

/-! ### Rectangle approximation (layers and stairs) in a box -/

section Rectangles
variable {G : QGroup} (B : Box) (P : Profile G)

lemma box_measurableSet_zone (s : ℝ) : MeasurableSet (B.zone P s) :=
  B.measurableSet_strip.inter (measurableSet_le measurable_const P.measurable)

lemma box_zone_subset_strip (s : ℝ) : B.zone P s ⊆ B.strip := inter_subset_left

lemma box_isBounded_zone (s : ℝ) : Bornology.IsBounded (B.zone P s) :=
  B.isBounded_strip.subset (box_zone_subset_strip B P s)

lemma box_zone_clip {s : ℝ} (hs : s ≤ B.h) :
    B.zone (P ⊓ B.profile) s = B.zone P s := by
  ext z
  simp only [Box.zone, mem_inter_iff, mem_ofPred_eq, Profile.inf_apply, le_min_iff]
  refine and_congr_right fun hz => ?_
  rw [B.profile_of_mem hz, and_iff_left hs]

lemma box_step_le_profile {M : Set (Z G)} (hM : M ⊆ B.strip) {s : ℝ} (hs : s ≤ B.h) :
    Profile.step M s ≤ B.profile :=
  profile_step_le _ (fun _ hz => hs.trans (B.profile_of_mem (hM hz)).ge)

def boxLayer (s : ℝ) : Profile G := Profile.step (B.zone P s) s

lemma boxLayer_le (s : ℝ) : boxLayer B P s ≤ P :=
  profile_step_le _ (fun _ hz => hz.2)

lemma boxLayer_le_profile {s : ℝ} (hs : s ≤ B.h) : boxLayer B P s ≤ B.profile :=
  box_step_le_profile B (box_zone_subset_strip B P s) hs

def boxStairs (s : Finset (Icc 0 B.h)) : Profile G :=
  s.sup (fun x => boxLayer B P x)

lemma boxStairs_mono : Monotone (boxStairs B P) := fun _ _ h => Finset.sup_mono h

lemma boxStairs_le (s : Finset (Icc 0 B.h)) : boxStairs B P s ≤ P :=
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
  apply Profile.ext
  intro z
  rw [Profile.piece_apply _ hm, Profile.step_apply (hm.inter hz) (hb.subset inter_subset_right)]
  simp only [indicator, mem_inter_iff, boxLayer, Profile.step_apply hz hb, ite_and]

private lemma sup_piece {M : Set (Z G)} (hm : MeasurableSet M) (X Y : Profile G) :
    ∃ M₁ M₂ : Set (Z G), MeasurableSet M₁ ∧ MeasurableSet M₂ ∧
      (X ⊔ Y).piece M = X.piece M₁ ⊔ Y.piece M₂ ∧ Disjoint (X.piece M₁) (Y.piece M₂) := by
  classical
  let A := {z : Z G | Y z ≤ X z}
  have ha : MeasurableSet A := measurableSet_le Y.measurable X.measurable
  refine ⟨M ∩ A, M ∩ Aᶜ, hm.inter ha, hm.inter ha.compl, ?_, ?_⟩
  · apply Profile.ext
    intro z
    rw [Profile.piece_apply _ hm, Profile.sup_apply,
      Profile.piece_apply _ (hm.inter ha), Profile.piece_apply _ (hm.inter ha.compl)]
    simp only [indicator, Profile.sup_apply, mem_inter_iff, A, mem_compl_iff,
      mem_ofPred_eq, ite_and, ite_not]
    split_ifs with _ h
    · rw [max_eq_left h, max_eq_left (X.nonneg _)]
    · rw [max_eq_right (le_of_not_ge h), max_eq_right (Y.nonneg _)]
    · rw [max_self]
  · rw [profile_disjoint_iff_support, profile_support_piece _ (hm.inter ha),
      profile_support_piece _ (hm.inter ha.compl)]
    exact disjoint_left.mpr fun _ h h' => h'.1.2 h.1.2

lemma box_induction_stairs {C : Profile G → Prop}
    (step : ∀ {x : ℝ} {M : Set (Z G)}, 0 ≤ x → x ≤ B.h →
      MeasurableSet M → M ⊆ B.strip → Profile.step M x ≤ P → C (Profile.step M x))
    (sup : ∀ {X Y : Profile G}, X ≤ P → Y ≤ P → Disjoint X Y → C X → C Y → C (X ⊔ Y))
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
    rw [boxStairs, Finset.sup_empty,
      bot_unique (profile_piece_le _), bot_eq_zero, ← profile_step_zero (S := ∅)]
    apply step le_rfl B.h_nonneg .empty (empty_subset _)
    rw [profile_step_zero]; exact zero_le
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
    exact step x.2.1 x.2.2 (h₁.inter (box_measurableSet_zone B P _))
      (inter_subset_right.trans (box_zone_subset_strip B P _)) hx

lemma profile_iUnion_hypo {f : ℕ → Profile G} (h : ∀ n, f n ≤ P)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (P z))) :
    (⋃ n, (f n).hypo) = P.hypo := by
  refine (iUnion_subset fun n => Profile.hypo_mono (h n)).antisymm ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨n, hn⟩ := ((ht x.1).eventually (lt_mem_nhds hx')).exists
  exact mem_iUnion.mpr ⟨n, hx, hn⟩

lemma intensity_tendsto_m (i : Intensity G) {f : ℕ → Profile G}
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

lemma intensity_tendsto_m_stairs (i : Intensity G) (hp : P ≤ B.profile) :
    Tendsto (fun s => i.m (boxStairs B P s)) atTop (𝓝 (i.m P)) := by
  apply tendsto_order.mpr
  refine ⟨?_, fun _ h => .of_forall fun _ =>
    (i.m_mono (boxStairs_le B P _)).trans_lt h⟩
  intro a ha
  obtain ⟨s, hm, ht⟩ := box_exists_stairs B hp
  have hu := intensity_tendsto_m P i ((boxStairs_mono B P).comp hm) (fun _ => boxStairs_le B P _) ht
  obtain ⟨n, hn⟩ := (hu.eventually (lt_mem_nhds ha)).exists
  filter_upwards [eventually_ge_atTop (s n)] with t h
  exact lt_of_lt_of_le hn (i.m_mono (boxStairs_mono B P h))

lemma profile_exists_box_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Box, (∀ B ∈ s, B.mass < ε) ∧ P ≤ s.sup Box.profile := by
  classical
  have hp : 0 < P.height + 1 := add_pos_of_nonneg_of_pos P.height_nonneg one_pos
  let e := min 0.54 (ε / (P.height + 1))
  have he : 0 < e := lt_min (by norm_num) (div_pos hε hp)
  let bx (x : ℝ) : Box :=
    ⟨Band.ofEll (x - e / 2) e he (min_le_left ..), P.height, P.height_nonneg⟩
  have hcover : closure P.support ⊆ ⋃ x, (bx x).strip := by
    intro z _
    refine mem_iUnion.mpr ⟨z.t, ?_⟩
    change z.t - e / 2 < z.t ∧ z.t < z.t - e / 2 + e
    constructor <;> linarith
  obtain ⟨s, hs⟩ := P.isCompact_closure_support.elim_finite_subcover _
    (fun x => (bx x).isOpen_strip) hcover
  refine ⟨s.image bx, ?_, ?_⟩
  · intro C h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h
    simp only [Box.mass, bx, Band.ell_ofEll]
    have := (le_div_iff₀ hp).mp (min_le_right 0.54 (ε / (P.height + 1)))
    change e * (P.height + 1) ≤ ε at this
    linarith
  · intro z
    by_cases hz : P z = 0
    · rw [hz]; exact Profile.nonneg _ z
    obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.mp (hs (subset_closure hz))
    refine le_trans ?_ (Finset.le_sup (f := Box.profile) (Finset.mem_image_of_mem bx hx) z)
    rw [Box.profile_of_mem _ hz']
    exact P.le_height z

lemma profile_induction_sup_clip {P Q : Profile G} (h : P ≤ Q)
    {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop} (hp : C P)
    (step : ∀ S, P ≤ S → S ≤ Q → C S → ∀ B : Box, B.mass < ε →
      C (S ⊔ Q ⊓ B.profile)) :
    C Q := by
  classical
  obtain ⟨s, he, hs⟩ := profile_exists_box_cover Q hε
  suffices C (P ⊔ Q ⊓ s.sup Box.profile) by
    rwa [inf_eq_left.mpr hs, sup_eq_right.mpr h] at this
  clear hs
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sup_empty, inf_bot_eq, sup_bot_eq]
  | @insert B s _ ih =>
    rw [Finset.sup_insert, sup_comm (Box.profile B), inf_sup_left, ← sup_assoc]
    exact step _ le_sup_left (sup_le h inf_le_left)
      (ih (fun _ h' => he _ (Finset.mem_insert_of_mem h'))) B (he B (Finset.mem_insert_self ..))

lemma profile_of_clip {ε : ℝ} (hε : 0 < ε) {C : Profile G → Prop}
    (zero : C 0) (sup : ∀ {S T : Profile G}, C S → C T → C (S ⊔ T))
    (clip : ∀ B : Box, B.mass < ε → C (P ⊓ B.profile)) :
    C P :=
  profile_induction_sup_clip (C := C) (bot_le : (⊥ : Profile G) ≤ P) hε zero
    (fun _ _ _ h B hB => sup h (clip B hB))

end Rectangles

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
