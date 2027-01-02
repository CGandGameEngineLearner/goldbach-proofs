import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge5

noncomputable section
namespace FCCC.CB6

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5
open scoped Classical Topology

private lemma vol_Icc_const {n : ℕ} {lo hi : ℝ} (h : lo ≤ hi) :
    (volume : Measure (Fin n → ℝ)) (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)) =
      ENNReal.ofReal ((hi - lo) ^ n) := by
  rw [Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr h)]

private lemma vol_bad_times_general (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 := by
  have h : {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} =
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {t : Fin n → ℝ | t i = t j} := by
    ext t; simp
  rw [h]
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => volume_diag_zero hij

private lemma vol_eq_const_zero (n : ℕ) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {t : Fin n → ℝ | ∃ i : Fin n, t i = c} = 0 := by
  have h : {t : Fin n → ℝ | ∃ i : Fin n, t i = c} = ⋃ i : Fin n, {t : Fin n → ℝ | t i = c} := by
    ext t; simp
  rw [h]; exact measure_iUnion_null fun i => volume_hyperplane_zero i c

-- ============================================================================
-- Section 1: Basic poisEW helpers and slice product factorization
-- ============================================================================

lemma poisEW_degenerate {l : ℕ} (A : Finset (E' l)) (lo a : ℝ) (G : W' l → ℝ) :
    poisEW A lo lo a G = G (fun _ => ∅) := by
  dsimp [poisEW]
  rw [tsum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Fintype.sum_unique]
    simp only [IsEmpty.forall_iff, ↓reduceIte]
    simp_rw [clock'_eq_empty_zero]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      vol_Icc_const le_rfl]; simp
  · intro n hn
    have hvol : (volume : Measure (Fin n → ℝ)) (Set.Icc (fun _ : Fin n => lo) (fun _ => lo)) = 0 := by
      rw [vol_Icc_const le_rfl, sub_self, zero_pow hn, ENNReal.ofReal_zero]
    have hsz : ∑ e : Fin n → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => lo), G (clock' e t) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs
      · rw [MeasureTheory.setIntegral_measure_zero _ hvol]
      · rfl
    rw [hsz, mul_zero]

lemma poisEW_congr_open {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ} (hlo : lo ≤ hi)
    {G1 G2 : W' l → ℝ}
    (heq : ∀ w, (∀ e t, t ∈ w e → lo < t ∧ t < hi) → G1 w = G2 w) :
    poisEW A lo hi a G1 = poisEW A lo hi a G2 := by
  dsimp [poisEW]
  refine tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  split_ifs
  · have hnull : (volume : Measure (Fin n → ℝ))
        ({t : Fin n → ℝ | ∃ i, t i = lo} ∪ {t : Fin n → ℝ | ∃ i, t i = hi}) = 0 :=
      measure_union_null (vol_eq_const_zero n lo) (vol_eq_const_zero n hi)
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
    refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht hmem => ?_
    refine heq (clock' e t) fun e' s hs => ?_
    simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨i, _, rfl⟩ := hs
    have hn1 : t i ≠ lo := fun h => ht (Or.inl ⟨i, h⟩)
    have hn2 : t i ≠ hi := fun h => ht (Or.inr ⟨i, h⟩)
    exact ⟨lt_of_le_of_ne (hmem.1 i) hn1.symm, lt_of_le_of_ne (hmem.2 i) hn2⟩
  · rfl

lemma poisEW_le_of_ae {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ}
    (hlo : lo ≤ hi) (ha : 0 ≤ a) {G1 G2 : W' l → ℝ} (h1 : PoisBd G1) (h2 : PoisBd G2)
    (hle : ∀ (n : ℕ) (e : Fin n → E' l), (∀ i, e i ∈ A) →
      ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)),
        (∀ i, lo ≤ t i ∧ t i ≤ hi) → Function.Injective t → G1 (clock' e t) ≤ G2 (clock' e t)) :
    poisEW A lo hi a G1 ≤ poisEW A lo hi a G2 := by
  refine (poisEW_summable (A := A) (a := a) hlo h1).tsum_le_tsum (fun n => ?_)
    (poisEW_summable (A := A) (a := a) hlo h2)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
  by_cases he : ∀ i, e i ∈ A
  · rw [ite_eq_left he, ite_eq_left he]
    refine MeasureTheory.integral_mono_ae
      (integrable_pois_term (A := A) hlo h1 (e := e))
      (integrable_pois_term (A := A) hlo h2 (e := e)) ?_
    have hbad : ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)), Function.Injective t :=
      Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht i j h => by
        by_contra hij; exact ht ⟨i, j, hij, h⟩
    filter_upwards [ae_restrict_of_ae (hle n e he), ae_restrict_of_ae hbad,
      self_mem_ae_restrict measurableSet_Icc] with t ht hinj hmem
    exact ht (fun i => ⟨hmem.1 i, hmem.2 i⟩) hinj
  · rw [ite_eq_right he, ite_eq_right he]

lemma poisBd_sliceRaw {l D : ℕ} (j : Fin D) {H : W' l → ℝ} (hH : PoisBd H) :
    PoisBd (fun w => H (sliceRaw D w j)) := by
  obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hH
  refine ⟨⟨B₀, C, hB₀, hC, fun w => (hbd _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hC (Finset.sum_le_sum fun e _ => Finset.card_filter_le _ _)) hB₀)⟩,
    fun n e => ?_⟩
  let lo : ℝ := (j.val : ℝ) / (D : ℝ)
  let hi : ℝ := ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)
  let P (K : Finset (Fin n)) : Set (Fin n → ℝ) :=
    (⋂ i ∈ K, {t : Fin n → ℝ | lo ≤ t i ∧ t i < hi}) ∩
    (⋂ i ∈ Kᶜ, {t : Fin n → ℝ | ¬ (lo ≤ t i ∧ t i < hi)})
  have hP_meas (K : Finset (Fin n)) : MeasurableSet (P K) :=
    (Finset.measurableSet_biInter _ fun i _ =>
      (measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter
    (Finset.measurableSet_biInter _ fun i _ =>
      ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)).compl)
  let eK (K : Finset (Fin n)) : {k : Fin n // k ∈ K} ≃ Fin K.card :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let g (K : Finset (Fin n)) (t : Fin n → ℝ) : ℝ :=
    H (clock' (fun r => e ((eK K).symm r).val) (fun r => t ((eK K).symm r).val))
  have hg_meas (K : Finset (Fin n)) : Measurable (g K) :=
    (hmeas K.card (fun r => e ((eK K).symm r).val)).comp
      (continuous_pi fun r => continuous_apply ((eK K).symm r).val).measurable
  have hagree (K : Finset (Fin n)) (t : Fin n → ℝ) (ht : t ∈ P K) :
      sliceRaw D (clock' e t) j =
      clock' (fun r => e ((eK K).symm r).val) (fun r => t ((eK K).symm r).val) := by
    funext a; ext u
    dsimp only [sliceRaw, clock']
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, hke, rfl⟩, hlo', hhi'⟩
      have hk : k ∈ K := by
        by_contra hnk
        have := Set.mem_iInter₂.mp ht.2 k (Finset.mem_compl.mpr hnk)
        exact this ⟨hlo', hhi'⟩
      exact ⟨eK K ⟨k, hk⟩, by simp [hke], by simp⟩
    · rintro ⟨r, hre, rfl⟩
      refine ⟨⟨((eK K).symm r).val, hre, rfl⟩, ?_⟩
      exact Set.mem_iInter₂.mp ht.1 ((eK K).symm r).val ((eK K).symm r).property
  have hcover (t : Fin n → ℝ) : ∃ K : Finset (Fin n), t ∈ P K := by
    refine ⟨Finset.univ.filter fun i => lo ≤ t i ∧ t i < hi, ?_, ?_⟩
    · exact Set.mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2
    · exact Set.mem_iInter₂.mpr fun i hi => by
        intro h; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  intro s hs
  have hpre : (fun t : Fin n → ℝ => H (sliceRaw D (clock' e t) j)) ⁻¹' s =
      ⋃ K : Finset (Fin n), P K ∩ g K ⁻¹' s := by
    ext t; constructor
    · intro hts
      obtain ⟨K, hK⟩ := hcover t
      refine Set.mem_iUnion.mpr ⟨K, hK, ?_⟩
      change H (clock' _ _) ∈ s; rw [← hagree K t hK]; exact hts
    · intro hts
      obtain ⟨K, hK, hgs⟩ := Set.mem_iUnion.mp hts
      change H (sliceRaw D (clock' e t) j) ∈ s; rw [hagree K t hK]; exact hgs
  rw [hpre]
  exact MeasurableSet.iUnion fun K => (hP_meas K).inter (hg_meas K hs)

private lemma poisBd_finset_prod {ι : Type*} [DecidableEq ι] {l : ℕ}
    (T : Finset ι) (F : ι → W' l → ℝ) (hF : ∀ i ∈ T, PoisBd (F i)) :
    PoisBd (fun w => ∏ i ∈ T, F i w) := by
  induction T using Finset.induction with
  | empty => exact poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)
  | insert x T hx ih =>
    have h := poisBd_mul (hF x (Finset.mem_insert_self x T))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun w => ∏ i ∈ insert x T, F i w) = fun w => F x w * ∏ i ∈ T, F i w :=
      funext fun w => Finset.prod_insert hx
    rwa [heq]

lemma poisEW_slices_prod {l D : ℕ} (hD : 0 < D) (A : Finset (E' l)) {a : ℝ} (ha : 0 ≤ a)
    (H : Fin D → W' l → ℝ) (hH : ∀ j : Fin D, PoisBd (H j)) :
    poisEW A 0 1 a (fun w => ∏ j : Fin D, H j (sliceRaw D w j)) =
      ∏ j : Fin D, poisEW A ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) a (H j) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have haux : ∀ m : ℕ, m ≤ D →
      poisEW A 0 ((m : ℝ) / (D : ℝ)) a
        (fun w => ∏ j ∈ Finset.univ.filter (fun j : Fin D => j.val < m), H j (sliceRaw D w j)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin D => j.val < m),
        poisEW A ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) a (H j) := by
    intro m
    induction m with
    | zero =>
      intro _
      have he : Finset.univ.filter (fun j : Fin D => j.val < 0) = ∅ := by ext j; simp
      rw [he]; simp [poisEW_degenerate]
    | succ m ih =>
      intro hm
      have h1 : (0 : ℝ) ≤ (m : ℝ) / (D : ℝ) := by positivity
      have h2 : (m : ℝ) / (D : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hDpos.le
      let T0 : Finset (Fin D) := Finset.univ.filter fun j => j.val < m
      let T1 : Finset (Fin D) := Finset.univ.filter fun j => j.val < m + 1
      let jm : Fin D := ⟨m, hm⟩
      have hjm_nmem : jm ∉ T0 := by simp [T0, jm]
      have hT1_eq : T1 = insert jm T0 := by
        ext j; simp only [T1, T0, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, jm, Fin.ext_iff]; omega
      have hbd_T1 : PoisBd (fun w => ∏ j ∈ T1, H j (sliceRaw D w j)) :=
        poisBd_finset_prod T1 _ fun j _ => poisBd_sliceRaw j (hH j)
      change poisEW A 0 (((m + 1 : ℕ) : ℝ) / (D : ℝ)) a (fun w => ∏ j ∈ T1, H j (sliceRaw D w j)) =
        ∏ j ∈ T1, poisEW A ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) a (H j)
      rw [poisEW_split_time A h1 h2 ha hbd_T1]
      have hcongr1 := poisEW_congr_open (A := A) (a := a) h1
        (G1 := fun w1 => poisEW A ((m : ℝ) / (D : ℝ)) (((m + 1 : ℕ) : ℝ) / (D : ℝ)) a
          (fun w2 => ∏ j ∈ T1, H j (sliceRaw D (mergeW w1 w2) j)))
        (G2 := fun w1 => (∏ j ∈ T0, H j (sliceRaw D w1 j)) *
          poisEW A ((m : ℝ) / (D : ℝ)) (((m + 1 : ℕ) : ℝ) / (D : ℝ)) a (H jm))
        (fun w1 hw1 => by
          have hcongr2 := poisEW_congr_open (A := A) (a := a) h2
            (G1 := fun w2 => ∏ j ∈ T1, H j (sliceRaw D (mergeW w1 w2) j))
            (G2 := fun w2 => (∏ j ∈ T0, H j (sliceRaw D w1 j)) * H jm w2)
            (fun w2 hw2 => by
              rw [hT1_eq, Finset.prod_insert hjm_nmem, mul_comm]
              congr 1
              · refine Finset.prod_congr rfl fun j hj => congrArg (H j) ?_
                have hlt : j.val < m := (Finset.mem_filter.mp hj).2
                have hhi_le : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (m : ℝ) / (D : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDpos.le
                funext e; ext u
                simp only [sliceRaw, mergeW, Finset.mem_filter, Finset.mem_union]
                constructor
                · rintro ⟨hu1 | hu2, hlo', hhi'⟩
                  · exact ⟨hu1, hlo', hhi'⟩
                  · linarith [(hw2 e u hu2).1]
                · rintro ⟨hu1, hlo', hhi'⟩; exact ⟨Or.inl hu1, hlo', hhi'⟩
              · refine congrArg (H jm) ?_
                funext e; ext u
                simp only [sliceRaw, mergeW, Finset.mem_filter, Finset.mem_union, jm]
                constructor
                · rintro ⟨hu1 | hu2, hlo', _⟩
                  · linarith [(hw1 e u hu1).2]
                  · exact hu2
                · intro hu2; exact ⟨Or.inr hu2, (hw2 e u hu2).1.le, (hw2 e u hu2).2⟩)
          rw [hcongr2, poisEW_mul_const])
      rw [hcongr1, show poisEW A 0 ((m : ℝ) / (D : ℝ)) a
            (fun w1 => (∏ j ∈ T0, H j (sliceRaw D w1 j)) *
              poisEW A ((m : ℝ) / (D : ℝ)) (((m + 1 : ℕ) : ℝ) / (D : ℝ)) a (H jm)) =
          poisEW A ((m : ℝ) / (D : ℝ)) (((m + 1 : ℕ) : ℝ) / (D : ℝ)) a (H jm) *
            poisEW A 0 ((m : ℝ) / (D : ℝ)) a (fun w1 => ∏ j ∈ T0, H j (sliceRaw D w1 j)) from by
        rw [poisEW_congr_open h1 (fun _ _ => mul_comm _ _), poisEW_mul_const]]
      rw [ih (Nat.le_of_succ_le hm), hT1_eq, Finset.prod_insert hjm_nmem]
  have h := haux D le_rfl
  have h1 : (D : ℝ) / (D : ℝ) = 1 := div_self hDpos.ne'
  have hfilt : Finset.univ.filter (fun j : Fin D => j.val < D) = Finset.univ := by
    ext j; simp [j.isLt]
  rw [h1, hfilt] at h
  exact h

-- ============================================================================
-- Section 2: Weight removal on merged clocks and bad-event exponential tail
-- ============================================================================

private lemma perm'_remove_castAdd {l n1 n2 : ℕ}
    (e1 : Fin n1 → E' l) (e2 : Fin n2 → E' l) (t1 : Fin n1 → ℝ) (t2 : Fin n2 → ℝ)
    (hinj : Function.Injective (Fin.append t1 t2))
    (π : Equiv.Perm (Fin (n1 + n2))) (hmono : StrictMono (Fin.append t1 t2 ∘ π)) :
    let e := Fin.append e1 e2
    let B' : Finset (Fin (n1 + n2)) := (Finset.univ.image (Fin.natAdd n1)).image π.symm
    let rest := ((List.finRange (n1 + n2)).filter fun i => decide (i ∉ B')).foldl
      (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l (e (π i)))) 1
    rest = perm' (clock' e1 t1) := by
  intro e B' rest
  let fl : List (Fin (n1 + n2)) := (List.finRange (n1 + n2)).filter fun i => decide (i ∉ B')
  have hmem_fl (i : Fin (n1 + n2)) : i ∈ fl ↔ ∃ k : Fin n1, π i = Fin.castAdd n2 k := by
    simp only [fl, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, B',
      Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · intro h
      cases hπi : π i using Fin.addCases with
      | left k => exact ⟨k, rfl⟩
      | right j =>
        exfalso
        exact h (Fin.natAdd n1 j) ⟨⟨j, rfl⟩, by rw [← hπi, Equiv.symm_apply_apply]⟩
    · rintro ⟨k, hk⟩ x ⟨⟨j, rfl⟩, he⟩
      have hπ := congrArg π he
      rw [Equiv.apply_symm_apply, hk] at hπ
      exact absurd hπ (fun h => by have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega)
  let pick (i : {i : Fin (n1 + n2) // i ∈ fl}) : Fin n1 := (Classical.choose ((hmem_fl i.val).mp i.property))
  have hpick (i : {i : Fin (n1 + n2) // i ∈ fl}) : π i.val = Fin.castAdd n2 (pick i) :=
    Classical.choose_spec ((hmem_fl i.val).mp i.property)
  let mapped : List (Fin n1) := fl.attach.map pick
  have hfl_nd : fl.Nodup := (List.nodup_finRange _).filter _
  have hmap_nd : mapped.Nodup := by
    refine List.Nodup.map ?_ (List.nodup_attach.mpr hfl_nd)
    intro ⟨i1, h1⟩ ⟨i2, h2⟩ he
    apply Subtype.ext; apply π.injective
    rw [hpick ⟨i1, h1⟩, hpick ⟨i2, h2⟩, he]
  have hmap_univ : mapped.toFinset = Finset.univ := by
    ext k; simp only [mapped, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Finset.mem_univ, iff_true]
    have hm : π.symm (Fin.castAdd n2 k) ∈ fl :=
      (hmem_fl _).mpr ⟨k, Equiv.apply_symm_apply _ _⟩
    refine ⟨⟨π.symm (Fin.castAdd n2 k), hm⟩, ?_⟩
    have := hpick ⟨π.symm (Fin.castAdd n2 k), hm⟩
    rw [Equiv.apply_symm_apply] at this
    exact Fin.castAdd_injective n1 n2 this.symm
  have hmap_len : mapped.length = n1 := by
    rw [← List.toFinset_card_of_nodup hmap_nd, hmap_univ, Finset.card_univ, Fintype.card_fin]
  have hfl_len : fl.length = n1 := by simpa [mapped] using hmap_len
  let g : Fin n1 → Fin n1 := fun k => mapped[k.val]'(by omega)
  have hg_inj : Function.Injective g := fun k1 k2 he =>
    Fin.ext ((List.Nodup.getElem_inj_iff hmap_nd).mp he)
  let σ : Equiv.Perm (Fin n1) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have ht1_inj : Function.Injective t1 := fun i j he =>
    Fin.castAdd_injective n1 n2 (hinj (by simpa only [Fin.append_left] using he))
  have hfl_mono : fl.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hσ_mono : StrictMono (t1 ∘ σ) := by
    intro k1 k2 hlt
    have h1 : fl[k1.val]'(by omega) < fl[k2.val]'(by omega) :=
      (List.pairwise_iff_getElem.mp hfl_mono) k1.val k2.val (by omega) (by omega) hlt
    have hm := hmono h1
    have hp1 := hpick ⟨fl[k1.val]'(by omega), List.getElem_mem _⟩
    have hp2 := hpick ⟨fl[k2.val]'(by omega), List.getElem_mem _⟩
    simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, g, mapped,
      List.getElem_map, List.getElem_attach]
    simp only [Function.comp_apply, hp1, hp2, Fin.append_left] at hm
    exact hm
  rw [perm'_clock_eq_sort e1 t1 ht1_inj σ hσ_mono]
  have hlist_eq : (List.finRange n1).map (fun k => e1 (σ k)) = fl.map (fun i => e (π i)) := by
    apply List.ext_getElem
    · simp [hfl_len]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, σ, Equiv.ofBijective_apply, g,
        mapped, List.getElem_attach]
      have hk_fl : k < fl.length := by simp only [List.length_map] at hk2; exact hk2
      have hp := hpick ⟨fl[k]'hk_fl, List.getElem_mem hk_fl⟩
      rw [hp]; simp [e, Fin.append_left]
  change fl.foldl (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l (e (π i)))) 1 =
    (List.finRange n1).foldl (fun (p : Equiv.Perm (X' l)) k => p.trans (FTOD.tau l (e1 (σ k)))) 1
  rw [← List.foldl_map (f := fun i => e (π i)) (g := fun (p : Equiv.Perm (X' l)) x => p.trans (FTOD.tau l x)),
      ← List.foldl_map (f := fun k => e1 (σ k)) (g := fun (p : Equiv.Perm (X' l)) x => p.trans (FTOD.tau l x)),
      hlist_eq]

lemma wtA_merge_bounds_inj {l n1 n2 : ℕ} (b : ℝ)
    (e1 : Fin n1 → E' l) (e2 : Fin n2 → E' l) (t1 : Fin n1 → ℝ) (t2 : Fin n2 → ℝ)
    (hinj : Function.Injective (Fin.append t1 t2)) :
    (1 / 4 : ℝ) ^ n2 * wtA b (clock' e1 t1) ≤ wtA b (mergeW (clock' e1 t1) (clock' e2 t2)) ∧
    wtA b (mergeW (clock' e1 t1) (clock' e2 t2)) ≤ (4 : ℝ) ^ n2 * wtA b (clock' e1 t1) := by
  have ht1_inj : Function.Injective t1 := fun i j he =>
    Fin.castAdd_injective n1 n2 (hinj (by simpa only [Fin.append_left] using he))
  rw [← clock'_append, wtA_eq_wt'_of_inj b _ _ hinj, wtA_eq_wt'_of_inj b e1 t1 ht1_inj,
      wt'_eq_weight, wt'_eq_weight]
  let t := Fin.append t1 t2
  let e := Fin.append e1 e2
  let lsort := (List.finRange (n1 + n2)).mergeSort (fun i j => decide (t i ≤ t j))
  have hp : List.Perm lsort (List.finRange (n1 + n2)) := List.mergeSort_perm _ _
  have hnd : lsort.Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
  have hlen : lsort.length = n1 + n2 := by rw [hp.length_eq, List.length_finRange]
  let fπ : Fin (n1 + n2) → Fin (n1 + n2) := fun i => lsort[i.val]'(by omega)
  have hfπ_inj : Function.Injective fπ := fun i j he =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he)
  let π : Equiv.Perm (Fin (n1 + n2)) :=
    Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
  have hpw := List.pairwise_mergeSort (le := fun i j : Fin (n1 + n2) => decide (t i ≤ t j))
    (by intro i j k h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (by intro i j; simpa [decide_eq_true_eq] using le_total (t i) (t j)) (List.finRange (n1 + n2))
  have hmono : StrictMono (t ∘ π) := fun i j hlt => by
    have hi_l : i.val < lsort.length := by rw [hlen]; exact i.isLt
    have hj_l : j.val < lsort.length := by rw [hlen]; exact j.isLt
    have hle : t (lsort[i.val]'hi_l) ≤ t (lsort[j.val]'hj_l) := by
      simpa using List.pairwise_iff_getElem.mp hpw i.val j.val hi_l hj_l hlt
    exact lt_of_le_of_ne hle fun he => (Fin.ne_of_lt hlt) (π.injective (hinj he))
  let B' : Finset (Fin (n1 + n2)) := (Finset.univ.image (Fin.natAdd n1)).image π.symm
  have hB'_card : B'.card = n2 := by
    rw [Finset.card_image_of_injective _ π.symm.injective,
        Finset.card_image_of_injective _ (Fin.natAdd_injective n2 n1),
        Finset.card_univ, Fintype.card_fin]
  have hw := weight_remove_net b (e ∘ π) B'
  rw [hB'_card] at hw
  have hfull : perm' (clock' e t) = FSM.net (FTOD.tau l) (e ∘ π) :=
    perm'_clock_eq_sort e t hinj π hmono
  have hrest := perm'_remove_castAdd e1 e2 t1 t2 hinj π hmono
  rw [← hfull, show ((List.finRange (n1 + n2)).filter fun i => decide (i ∉ B')).foldl
      (fun (p : Equiv.Perm (X' l)) i => p.trans (FTOD.tau l ((e ∘ π) i))) 1 = perm' (clock' e1 t1)
      from hrest] at hw
  exact hw

private lemma poisEW_wtA_merge_inner_le {l n1 : ℕ} {B : Finset (E' l)}
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) (b : ℝ)
    {H : W' l → ℝ} (hH : PoisBd H) (hHnn : ∀ w, 0 ≤ H w)
    (e1 : Fin n1 → E' l) (t1 : Fin n1 → ℝ) (hinj1 : Function.Injective t1) :
    poisEW B lo hi a (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * H w2) ≤
      wtA b (clock' e1 t1) * poisEW B lo hi a (fun w2 => (4 : ℝ) ^ tickCount B w2 * H w2) := by
  have hwt := poisBd_wtA (l := l) b
  have h4_bd : PoisBd (fun w2 => (4 : ℝ) ^ tickCount B w2 * H w2) :=
    poisBd_mul (poisBd_pow_tick B (by norm_num : (1 : ℝ) ≤ 4)) hH
  have h1_bd : PoisBd (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * H w2) := by
    refine poisBd_mul ?_ hH
    obtain ⟨_, hmeas⟩ := hwt
    exact ⟨⟨(2 * Real.exp (|b| / 2)) ^ V' l, 1, by positivity, le_rfl, fun w2 => by
      have := wtA_le_bound b (mergeW (clock' e1 t1) w2)
      rw [abs_of_pos (wtA_pos b _), one_pow, mul_one]; exact this⟩,
      fun n2 e2 => by
        have hfeq : (fun t2 => wtA b (mergeW (clock' e1 t1) (clock' e2 t2))) =
            fun t2 => wtA b (clock' (Fin.append e1 e2) (Fin.append t1 t2)) :=
          funext fun t2 => by rw [clock'_append]
        rw [hfeq]
        exact (hmeas _ _).comp (continuous_pi fun i => by
          induction i using Fin.addCases with
          | left i0 =>
            have hf : (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.castAdd n2 i0)) = fun _ => t1 i0 :=
              funext fun t2 => Fin.append_left t1 t2 i0
            rw [hf]; exact continuous_const
          | right j0 =>
            have hf : (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j0)) = fun t2 => t2 j0 :=
              funext fun t2 => Fin.append_right t1 t2 j0
            rw [hf]; exact continuous_apply j0).measurable⟩
  have h2_bd : PoisBd (fun w2 => wtA b (clock' e1 t1) * ((4 : ℝ) ^ tickCount B w2 * H w2)) :=
    poisBd_mul (poisBd_of_bdd (wtA b (clock' e1 t1)) (wtA_pos b _).le
      (fun _ => by rw [abs_of_pos (wtA_pos b _)]) (fun _ _ => measurable_const)) h4_bd
  have hsub := poisEW_le_of_ae (A := B) hlo ha h1_bd h2_bd (fun n2 e2 he2 => by
    have hcross : (volume : Measure (Fin n2 → ℝ))
        {t2 : Fin n2 → ℝ | ∃ i : Fin n1, ∃ j : Fin n2, t1 i = t2 j} = 0 := by
      have : {t2 : Fin n2 → ℝ | ∃ i : Fin n1, ∃ j : Fin n2, t1 i = t2 j} =
          ⋃ i : Fin n1, ⋃ j : Fin n2, {t2 : Fin n2 → ℝ | t2 j = t1 i} := by
        ext t2; simp [eq_comm]
      rw [this]
      exact measure_iUnion_null fun i => measure_iUnion_null fun j => volume_hyperplane_zero j (t1 i)
    refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hcross) fun t2 ht2 _ hinj2 => ?_
    have hinj_app : Function.Injective (Fin.append t1 t2) := by
      intro a1 a2 heq
      induction a1 using Fin.addCases with
      | left i1 =>
        induction a2 using Fin.addCases with
        | left i2 => simp only [Fin.append_left] at heq; rw [hinj1 heq]
        | right j2 =>
          simp only [Fin.append_left, Fin.append_right] at heq; exact absurd ⟨i1, j2, heq⟩ ht2
      | right j1 =>
        induction a2 using Fin.addCases with
        | left i2 =>
          simp only [Fin.append_left, Fin.append_right] at heq; exact absurd ⟨i2, j1, heq.symm⟩ ht2
        | right j2 => simp only [Fin.append_right] at heq; rw [hinj2 heq]
    have hbd_wt := (wtA_merge_bounds_inj b e1 e2 t1 t2 hinj_app).2
    have htc2 : tickCount B (clock' e2 t2) = n2 := by
      rw [tickCount_clock_of_inj B e2 t2 hinj2]
      have : Finset.univ.filter (fun i : Fin n2 => e2 i ∈ B) = Finset.univ := by ext i; simp [he2 i]
      rw [this, Finset.card_univ, Fintype.card_fin]
    rw [htc2, ← mul_assoc]
    rw [mul_comm ((4 : ℝ) ^ n2)] at hbd_wt
    exact mul_le_mul_of_nonneg_right hbd_wt (hHnn _))
  rwa [poisEW_mul_const] at hsub

private lemma finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    exact mul_le_mul ha1
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ha0.trans ha1)

private lemma poisBd_restrictW {l : ℕ} (B : Finset (E' l)) {H : W' l → ℝ} (hH : PoisBd H) :
    PoisBd (fun w => H (restrictW B w)) := by
  obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hH
  refine ⟨⟨B₀, C, hB₀, hC, fun w => (hbd _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hC (Finset.sum_le_sum fun e _ => by dsimp [restrictW]; split_ifs <;> simp)) hB₀)⟩,
    fun n e => ?_⟩
  let B' := Finset.univ.filter fun k : Fin n => e k ∈ B
  let eB : {k : Fin n // k ∈ B'} ≃ Fin B'.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  have hres (t : Fin n → ℝ) : restrictW B (clock' e t) =
      clock' (fun r => e (eB.symm r).val) (fun r => t (eB.symm r).val) := by
    funext a; ext u; dsimp only [restrictW]
    by_cases ha' : a ∈ B
    · rw [ite_eq_left ha']; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, hu⟩ => ⟨eB ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm ▸ ha'⟩⟩, by simp [hk], by simp [hu]⟩,
             fun ⟨r, hr, hu⟩ => ⟨(eB.symm r).val, hr, hu⟩⟩
    · rw [ite_eq_right ha']; simp only [clock', Finset.notMem_empty, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, false_iff, not_exists, not_and]
      intro r hr _; exact ha' (hr ▸ (Finset.mem_filter.mp (eB.symm r).property).2)
  have heq : (fun t : Fin n → ℝ => H (restrictW B (clock' e t))) =
      fun t => H (clock' (fun r => e (eB.symm r).val) (fun r => t (eB.symm r).val)) :=
    funext fun t => by rw [hres]
  rw [heq]
  exact (hmeas B'.card _).comp (continuous_pi fun r => continuous_apply (eB.symm r).val).measurable

private lemma poisEW_wtA_merge_aux {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) (b c : ℝ)
    {H : W' l → ℝ} (hH_res : PoisBd (fun w => H (restrictW B w)))
    (hc : ∀ (n1 : ℕ) (e1 : Fin n1 → E' l), (∀ i, e1 i ∈ A) →
      ∀ t1 : Fin n1 → ℝ, Function.Injective t1 →
      poisEW B lo hi a (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * H w2) ≤ wtA b (clock' e1 t1) * c) :
    poisEW A lo hi a (fun w1 => poisEW B lo hi a (fun w2 => wtA b (mergeW w1 w2) * H (restrictW B (mergeW w1 w2)))) ≤
      poisEW A lo hi a (wtA b) * c := by
  have hwt := poisBd_wtA (l := l) b
  have hG1_bd := poisEW_inner_bd B (a := a) hlo (poisBd_mul hwt hH_res)
  have hG2_bd : PoisBd (fun w1 : W' l => wtA b w1 * c) := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hwt
    exact ⟨⟨B₀ * |c|, C, mul_nonneg hB₀ (abs_nonneg _), hC, fun w => by
      rw [abs_mul]; calc |wtA b w| * |c| ≤ (B₀ * C ^ tickCount Finset.univ w) * |c| :=
        mul_le_mul_of_nonneg_right (hbd w) (abs_nonneg _)
      _ = (B₀ * |c|) * C ^ tickCount Finset.univ w := by ring⟩,
      fun n e => (hmeas n e).mul measurable_const⟩
  have h1 := poisEW_le_of_ae (A := A) hlo ha hG1_bd hG2_bd
    (fun n1 e1 he1 => Filter.Eventually.of_forall fun t1 _ hinj1 => by
      rw [poisEW_congr_supp (A := B) (fun w2 hw2 => by
        rw [restrictW_mergeW_left hAB (clock'_support he1 t1) hw2])]
      exact hc n1 e1 he1 t1 hinj1)
  refine h1.trans_eq ?_
  rw [show (fun w1 : W' l => wtA b w1 * c) = fun w1 => c * wtA b w1 from
      funext fun _ => mul_comm _ _, poisEW_mul_const, mul_comm]

lemma poisEW_wtA_merge_le {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) (b : ℝ)
    {H : W' l → ℝ} (hH : PoisBd H) (hHnn : ∀ w, 0 ≤ H w) :
    poisEW (A ∪ B) lo hi a (fun w => wtA b w * H (restrictW B w)) ≤
      poisEW A lo hi a (wtA b) * poisEW B lo hi a (fun w2 => (4 : ℝ) ^ tickCount B w2 * H w2) := by
  have hH_res := poisBd_restrictW B hH
  rw [poisEW_union_edge hAB hlo ha (poisBd_mul (poisBd_wtA b) hH_res)]
  exact poisEW_wtA_merge_aux hAB hlo ha b _ hH_res fun _ e1 _ t1 hinj1 =>
    poisEW_wtA_merge_inner_le hlo ha b hH hHnn e1 t1 hinj1

lemma poisEW_pow_tick_eq {l : ℕ} (A : Finset (E' l)) {lo hi a C : ℝ} (hlo : lo ≤ hi) (hC : 1 ≤ C) :
    poisEW A lo hi a (fun w => C ^ tickCount A w) = Real.exp (a / 2 * C * (A.card : ℝ) * (hi - lo)) := by
  have hterm (n : ℕ) : (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), C ^ tickCount A (clock' e t) else 0) =
      (a / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n / (n.factorial : ℝ) := by
    have hcard : (Finset.univ.filter (fun e : Fin n → E' l => ∀ i, e i ∈ A)).card = A.card ^ n := by
      let e' : {e : Fin n → E' l // ∀ i, e i ∈ A} ≃ (Fin n → {x : E' l // x ∈ A}) :=
        { toFun := fun f i => ⟨f.val i, f.property i⟩
          invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hsum : ∑ e : Fin n → E' l,
        (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), C ^ tickCount A (clock' e t) else 0) =
        (A.card : ℝ) ^ n * (C ^ n * (hi - lo) ^ n) := by
      calc _ = ∑ e : Fin n → E' l, if ∀ i, e i ∈ A then C ^ n * (hi - lo) ^ n else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : ∀ i, e i ∈ A
            · rw [ite_eq_left he, ite_eq_left he]
              have hI : ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), C ^ tickCount A (clock' e t) =
                  ∫ _ in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), C ^ n :=
                MeasureTheory.setIntegral_congr_ae measurableSet_Icc (Filter.eventually_of_mem
                  (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht _ => by
                    have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
                    have hcf : (Finset.univ.filter fun i : Fin n => e i ∈ A).card = n := by
                      have : Finset.univ.filter (fun i : Fin n => e i ∈ A) = Finset.univ := by ext i; simp [he i]
                      rw [this, Finset.card_univ, Fintype.card_fin]
                    rw [tickCount_clock_of_inj A e t hinj]
                    exact congrArg (C ^ ·) (by convert hcf))
              rw [hI, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity), mul_comm]
            · rw [ite_eq_right he, ite_eq_right he]
        _ = (A.card : ℝ) ^ n * (C ^ n * (hi - lo) ^ n) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; rfl
    rw [hsum]; simp only [mul_pow]; ring
  dsimp [poisEW]; simp_rw [hterm]
  rw [Real.exp_eq_exp_ℝ]
  exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _).symm

lemma poisEW_pow_tick_ge_two_le {l : ℕ} (A : Finset (E' l)) {lo hi a C : ℝ}
    (hlo : lo ≤ hi) (ha : 0 ≤ a) (hC : 1 ≤ C) :
    let μ := a / 2 * C * (A.card : ℝ) * (hi - lo)
    poisEW A lo hi a (fun w => if 2 ≤ tickCount A w then C ^ tickCount A w else 0) ≤
      μ ^ 2 * Real.exp μ := by
  intro μ
  have hterm (n : ℕ) : (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi),
        (if 2 ≤ tickCount A (clock' e t) then C ^ tickCount A (clock' e t) else 0) else 0) =
      if 2 ≤ n then μ ^ n / (n.factorial : ℝ) else 0 := by
    by_cases hn : 2 ≤ n
    · rw [ite_eq_left hn]
      have hcard : (Finset.univ.filter (fun e : Fin n → E' l => ∀ i, e i ∈ A)).card = A.card ^ n := by
        let e' : {e : Fin n → E' l // ∀ i, e i ∈ A} ≃ (Fin n → {x : E' l // x ∈ A}) :=
          { toFun := fun f i => ⟨f.val i, f.property i⟩
            invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      have hsum : ∑ e : Fin n → E' l,
          (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi),
            (if 2 ≤ tickCount A (clock' e t) then C ^ tickCount A (clock' e t) else 0) else 0) =
          (A.card : ℝ) ^ n * (C ^ n * (hi - lo) ^ n) := by
        calc _ = ∑ e : Fin n → E' l, if ∀ i, e i ∈ A then C ^ n * (hi - lo) ^ n else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases he : ∀ i, e i ∈ A
              · rw [ite_eq_left he, ite_eq_left he]
                have hI : ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi),
                    (if 2 ≤ tickCount A (clock' e t) then C ^ tickCount A (clock' e t) else 0) =
                    ∫ _ in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), C ^ n :=
                  MeasureTheory.setIntegral_congr_ae measurableSet_Icc (Filter.eventually_of_mem
                    (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht _ => by
                      have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
                      have hcf : (Finset.univ.filter fun i : Fin n => e i ∈ A).card = n := by
                        have : Finset.univ.filter (fun i : Fin n => e i ∈ A) = Finset.univ := by ext i; simp [he i]
                        rw [this, Finset.card_univ, Fintype.card_fin]
                      rw [tickCount_clock_of_inj A e t hinj]
                      have hc' : (Finset.univ.filter fun i : Fin n => e i ∈ A).card = n := by convert hcf
                      rw [ite_eq_left (by omega)]
                      exact congrArg (C ^ ·) hc')
                rw [hI, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                  vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity), mul_comm]
              · rw [ite_eq_right he, ite_eq_right he]
          _ = (A.card : ℝ) ^ n * (C ^ n * (hi - lo) ^ n) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; rfl
      rw [hsum]; dsimp [μ]; simp only [mul_pow]; ring
    · rw [ite_eq_right hn]
      have hsz : ∑ e : Fin n → E' l,
          (if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi),
            (if 2 ≤ tickCount A (clock' e t) then C ^ tickCount A (clock' e t) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases he : ∀ i, e i ∈ A
        · rw [ite_eq_left he]
          have hI : ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi),
              (if 2 ≤ tickCount A (clock' e t) then C ^ tickCount A (clock' e t) else 0) =
              ∫ _ in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), (0 : ℝ) :=
            MeasureTheory.setIntegral_congr_ae measurableSet_Icc (Filter.eventually_of_mem
              (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht _ => by
                have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
                have hcf : (Finset.univ.filter fun i : Fin n => e i ∈ A).card = n := by
                  have : Finset.univ.filter (fun i : Fin n => e i ∈ A) = Finset.univ := by ext i; simp [he i]
                  rw [this, Finset.card_univ, Fintype.card_fin]
                rw [tickCount_clock_of_inj A e t hinj]
                have hc' : (Finset.univ.filter fun i : Fin n => e i ∈ A).card = n := by convert hcf
                rw [ite_eq_right (by omega)])
          rw [hI, MeasureTheory.integral_zero]
        · rw [ite_eq_right he]
      rw [hsz, mul_zero]
  dsimp [poisEW]; simp_rw [hterm]
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; have := sub_nonneg.mpr hlo; positivity
  obtain ⟨hs2, hbd2⟩ := tsum_pow_ge_two_le hμ_nn
  have hs_full : Summable (fun n : ℕ => if 2 ≤ n then μ ^ n / (n.factorial : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs; exact le_rfl; positivity) (Real.summable_pow_div_factorial μ)
  have hts_eq : (∑' n : ℕ, if 2 ≤ n then μ ^ n / (n.factorial : ℝ) else 0) =
      ∑' m : ℕ, μ ^ (m + 2) / ((m + 2).factorial : ℝ) := by
    have := hs_full.tsum_eq_zero_add
    rw [this]; simp only [show ¬(2 ≤ 0) by omega, ↓reduceIte, zero_add]
    have hs1 : Summable (fun n : ℕ => if 2 ≤ n + 1 then μ ^ (n + 1) / ((n + 1).factorial : ℝ) else 0) :=
      (summable_nat_add_iff 1).mpr hs_full
    rw [hs1.tsum_eq_zero_add]; simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add]
    refine tsum_congr fun m => by simp [show 2 ≤ m + 2 by omega]
  rw [hts_eq]; exact hbd2

private lemma poisBd_ind_tick {l : ℕ} (A : Finset (E' l)) (P : ℕ → Prop) (B₀ C : ℝ)
    (hB₀ : 0 ≤ B₀) (hC : 1 ≤ C) (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ B₀ * C ^ k) :
    PoisBd (fun w => if P (tickCount A w) then f (tickCount A w) else 0) := by
  refine ⟨⟨B₀, C, hB₀, hC, fun w => by
    dsimp only
    split_ifs
    · exact (hf _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hC (Finset.sum_le_sum_of_subset (Finset.subset_univ A))) hB₀)
    · rw [abs_zero]; positivity⟩, fun n e => ?_⟩
  have hm_tc : Measurable (fun t : Fin n → ℝ => tickCount A (clock' e t)) := by
    have hm_card (a : E' l) : Measurable (fun t : Fin n → ℝ => (clock' e t a).card) := by
      refine measurable_to_countable' fun k => ?_
      let F : Finset (Fin n) := Finset.univ.filter fun i => e i = a
      let good (p : Finset (Fin n)) : Set (Fin n → ℝ) :=
        {t : Fin n → ℝ | (F.image t).card = k}
      have hcard_eq : (fun t : Fin n → ℝ => (clock' e t a).card) ⁻¹' {k} =
          ⋃ (G : Finset (Fin n)) (_ : G ⊆ F ∧ G.card = k),
            (⋂ i ∈ G, ⋂ j ∈ G, if i = j then Set.univ else {t | t i ≠ t j}) ∩
            (⋂ i ∈ F \ G, ⋃ j ∈ G, {t | t i = t j}) := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, clock', Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro hc
          have hchoose : ∃ G ⊆ F, G.image t = F.image t ∧ Set.InjOn t G := by
            let s := F.image t
            have hφ_ex : ∀ y : {y // y ∈ s}, ∃ a ∈ F, t a = y.val :=
              fun y => Finset.mem_image.mp (show y.val ∈ F.image t from y.property)
            choose φ hφ using hφ_ex
            refine ⟨Finset.univ.image fun y => φ y, ?_, ?_, ?_⟩
            · intro i hi; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi; exact (hφ y).1
            · ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, ⟨y, rfl⟩, rfl⟩; rw [(hφ y).2]; exact Finset.mem_image.mp (show y.val ∈ F.image t from y.property)
              · intro hz
                have hzs : z ∈ s := Finset.mem_image.mpr hz
                exact ⟨φ ⟨z, hzs⟩, ⟨⟨z, hzs⟩, rfl⟩, (hφ ⟨z, hzs⟩).2⟩
            · intro i1 hi1 i2 hi2 heq
              obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp hi1
              obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp hi2
              have : y1 = y2 := Subtype.ext (by rw [← (hφ y1).2, ← (hφ y2).2, heq])
              rw [this]
          obtain ⟨G, hGF, himg, hinj⟩ := hchoose
          refine ⟨G, ⟨hGF, by rw [← Finset.card_image_of_injOn hinj, himg]; exact hc⟩,
            fun i hi j hj => ?_, fun i hi => ?_⟩
          · by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceIte, Set.mem_ofPred_eq]; exact fun h => hij (hinj hi hj h)
          · have : t i ∈ G.image t := himg ▸ Finset.mem_image_of_mem t (Finset.mem_sdiff.mp hi).1
            obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp this
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            exact ⟨j, hj, hjt.symm⟩
        · rintro ⟨G, ⟨hGF, hGc⟩, hsep, hcov⟩
          have hinj : Set.InjOn t G := fun i hi j hj h => by
            by_contra hij; have := hsep i hi j hj; simp [hij, h] at this
          have himg : G.image t = F.image t := by
            refine Finset.Subset.antisymm (Finset.image_subset_image hGF) fun z hz => ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
            by_cases hG : i ∈ G
            · exact Finset.mem_image_of_mem t hG
            · have hc := hcov i (Finset.mem_sdiff.mpr ⟨hi, hG⟩)
              simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hc
              obtain ⟨j, hj, hjt⟩ := hc
              exact Finset.mem_image.mpr ⟨j, hj, hjt.symm⟩
          change (F.image t).card = k
          rw [← himg, Finset.card_image_of_injOn hinj, hGc]
      rw [hcard_eq]
      refine MeasurableSet.iUnion fun G => MeasurableSet.iUnion fun _ => ?_
      refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
            measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet
    change Measurable (fun t : Fin n → ℝ => ∑ a ∈ A, (clock' e t a).card)
    exact Finset.measurable_sum A fun a _ => hm_card a
  exact (measurable_of_countable (fun k : ℕ => if P k then f k else 0)).comp hm_tc

lemma poisEW_wtA_mono_subset {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) (b : ℝ) :
    poisEW A lo hi a (wtA b) ≤ poisEW (A ∪ B) lo hi a (wtA b) := by
  have hwt := poisBd_wtA (l := l) b
  rw [poisEW_union_edge hAB hlo ha hwt]
  refine poisEW_le_of_ae (A := A) hlo ha hwt (poisEW_inner_bd B hlo hwt)
    (fun n1 e1 _ => Filter.Eventually.of_forall fun t1 _ _ => ?_)
  obtain ⟨_, hmeas⟩ := hwt
  have hwt_m : PoisBd (fun w2 => wtA b (mergeW (clock' e1 t1) w2)) :=
    ⟨⟨(2 * Real.exp (|b| / 2)) ^ V' l, 1, by positivity, le_rfl, fun w2 => by
      rw [one_pow, mul_one, abs_of_pos (wtA_pos b _)]; exact wtA_le_bound b _⟩,
      fun n2 e2 => by
        have hfeq : (fun t2 => wtA b (mergeW (clock' e1 t1) (clock' e2 t2))) =
            fun t2 => wtA b (clock' (Fin.append e1 e2) (Fin.append t1 t2)) :=
          funext fun t2 => by rw [clock'_append]
        rw [hfeq]
        exact (hmeas _ _).comp (continuous_pi fun i => by
          induction i using Fin.addCases with
          | left i0 =>
            have hf : (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.castAdd n2 i0)) = fun _ => t1 i0 :=
              funext fun t2 => Fin.append_left t1 t2 i0
            rw [hf]; exact continuous_const
          | right j0 =>
            have hf : (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j0)) = fun t2 => t2 j0 :=
              funext fun t2 => Fin.append_right t1 t2 j0
            rw [hf]; exact continuous_apply j0).measurable⟩
  have h0 := poisEW_zero_term_le (A := B) hlo ha hwt_m (fun w2 => (wtA_pos b _).le)
  simpa [mergeW_empty_right] using h0

lemma poisBd_badD_ind (S : Finset EI') {l D : ℕ} (x : X' l) :
    PoisBd (fun w : W' l => if BadD S (D := D) x w then (1 : ℝ) else 0) := by
  let Bloc_x : Finset (E' l) := (nbhd S).image (shiftE x)
  let Fsl (j : Fin D) (w : W' l) : ℝ := if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0
  have hFsl_bd (j : Fin D) : PoisBd (Fsl j) := by
    have h1 : PoisBd (fun w => if 2 ≤ tickCount Bloc_x w then (1 : ℝ) else 0) := by
      convert poisBd_ind_tick Bloc_x (fun k => 2 ≤ k) 1 1 zero_le_one le_rfl (fun _ => 1) (fun _ => by norm_num)
    exact poisBd_sliceRaw j h1
  refine poisBd_of_bdd 1 zero_le_one (fun w => by split_ifs <;> norm_num) fun n e => ?_
  have heq : (fun t : Fin n → ℝ => if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0) =
      fun t => 1 - ∏ j : Fin D, (1 - Fsl j (clock' e t)) := by
    funext t
    by_cases hb : BadD S (D := D) x (clock' e t)
    · obtain ⟨j0, hj0⟩ := hb
      rw [ite_eq_left ⟨j0, hj0⟩, Finset.prod_eq_zero (Finset.mem_univ j0)
        (by dsimp [Fsl]; rw [ite_eq_left hj0]; norm_num)]; norm_num
    · rw [ite_eq_right hb, Finset.prod_eq_one fun j _ => by
        dsimp [Fsl]; rw [ite_eq_right (fun h => hb ⟨j, h⟩)]; norm_num]; norm_num
  rw [heq]
  exact measurable_const.sub (Finset.measurable_prod Finset.univ fun j _ =>
    measurable_const.sub ((hFsl_bd j).2 n e))

private lemma bad_site_bd (S : Finset EI') {l D : ℕ} (hD : 0 < D) (x : X' l)
    {β lam : ℝ} (hβ : 0 < β) (hlam_pos : 0 < lam)
    (hD_bd : Real.exp lam * (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ) ≤ 1) :
    let Bloc_x : Finset (E' l) := (nbhd S).image (shiftE x)
    let H : W' l → ℝ := fun w => Real.exp (lam * if BadD S (D := D) x w then 1 else 0)
    poisEW Bloc_x 0 1 β (fun w => (4 : ℝ) ^ tickCount Bloc_x w * H w) ≤
      Real.exp (2 * β * ((nbhd S).card : ℝ) + 1) := by
  intro Bloc_x H
  set BS : ℕ := (nbhd S).card
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hH_bd : PoisBd H := by
    obtain ⟨_, hm⟩ := poisBd_badD_ind S (D := D) x
    refine ⟨⟨Real.exp lam, 1, by positivity, le_rfl, fun w => by
      rw [one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by split_ifs <;> linarith)⟩, fun n e => ?_⟩
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (hm n e))
  let slBd (j : Fin D) (w : W' l) : ℝ :=
    (4 : ℝ) ^ tickCount Bloc_x w *
      Real.exp (lam * if 2 ≤ tickCount Bloc_x w then 1 else 0)
  have hdom_open (w : W' l) (hw : ∀ e t, t ∈ w e → (0 : ℝ) < t ∧ t < 1) :
      (4 : ℝ) ^ tickCount Bloc_x w * H w ≤ ∏ j : Fin D, slBd j (sliceRaw D w j) := by
    have htc_eq : tickCount Bloc_x w = ∑ j : Fin D, tickCount Bloc_x (sliceRaw D w j) := by
      dsimp [tickCount]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hdisj_s : ((Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint
          (fun j : Fin D => sliceRaw D w j e) := by
        intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have : ((j1.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j2.val : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDpos.le
          linarith
        · have : ((j2.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j1.val : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDpos.le
          linarith
      have hunion_s : Finset.univ.biUnion (fun j : Fin D => sliceRaw D w j e) = w e := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sliceRaw, Finset.mem_filter]
        constructor
        · rintro ⟨_, ht, _⟩; exact ht
        · intro ht
          have ⟨ht0, ht1⟩ := hw e t ht
          let m : ℕ := ⌊t * (D : ℝ)⌋₊
          have hm_nn : 0 ≤ t * (D : ℝ) := by positivity
          have hm_lt : m < D := (Nat.floor_lt hm_nn).mpr (by nlinarith)
          refine ⟨⟨m, hm_lt⟩, ht, ?_, ?_⟩
          · rw [div_le_iff₀ hDpos]; exact Nat.floor_le hm_nn
          · rw [lt_div_iff₀ hDpos]; exact_mod_cast Nat.lt_floor_add_one (t * (D : ℝ))
      rw [← hunion_s, Finset.card_biUnion hdisj_s]
    rw [htc_eq, ← Finset.prod_pow_eq_pow_sum]
    dsimp only [slBd, H]; rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam_pos.le))
      (Finset.prod_nonneg fun _ _ => by positivity)
    by_cases hb : BadD S (D := D) x w
    · rw [ite_eq_left hb]
      obtain ⟨j0, hj0⟩ := hb
      calc (1 : ℝ) = (if 2 ≤ tickCount Bloc_x (sliceRaw D w j0) then (1 : ℝ) else 0) := by
            rw [ite_eq_left hj0]
        _ ≤ ∑ j : Fin D, (if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun j : Fin D => if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
    · rw [ite_eq_right hb]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hsl_bd (j : Fin D) : PoisBd (slBd j) := by
    refine poisBd_mul (poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)) ?_
    have h := poisBd_ind_tick Bloc_x (fun _ => True) (Real.exp lam) 1 (by positivity) le_rfl
      (fun k => Real.exp (lam * if 2 ≤ k then 1 else 0))
      (fun k => by rw [one_pow, mul_one, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by split_ifs <;> linarith))
    convert h using 1; funext w; simp
  have h1_le := poisEW_le_of_ae (A := Bloc_x) (lo := 0) (hi := 1) (a := β) zero_le_one hβ.le
    (poisBd_mul (poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)) hH_bd)
    (poisBd_finset_prod Finset.univ _ fun j _ => poisBd_sliceRaw j (hsl_bd j))
    (fun n e _ => by
      have hnull := measure_union_null (vol_eq_const_zero n 0) (vol_eq_const_zero n 1)
      refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht hmem _ => ?_
      exact hdom_open (clock' e t) fun e' s hs => by
        simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨i, _, rfl⟩ := hs
        exact ⟨lt_of_le_of_ne (hmem i).1 (fun h => ht (Or.inl ⟨i, h.symm⟩)),
               lt_of_le_of_ne (hmem i).2 (fun h => ht (Or.inr ⟨i, h⟩))⟩)
  rw [poisEW_slices_prod hD Bloc_x hβ.le slBd hsl_bd] at h1_le
  have hcard_le : (Bloc_x.card : ℝ) ≤ (BS : ℝ) := by exact_mod_cast Finset.card_image_le
  have hslice_le (j : Fin D) :
      poisEW Bloc_x ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) β (slBd j) ≤
        Real.exp ((2 * β * (BS : ℝ) + 1) / (D : ℝ)) := by
    set lo := (j.val : ℝ) / (D : ℝ)
    set hi := ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)
    have hlen : hi - lo = 1 / (D : ℝ) := by dsimp [lo, hi]; push_cast; field_simp; ring
    have hlo_hi : lo ≤ hi := by linarith [show 0 ≤ 1 / (D : ℝ) by positivity]
    set μ := β / 2 * 4 * (Bloc_x.card : ℝ) * (hi - lo)
    have hμ_le : μ ≤ 2 * β * (BS : ℝ) / (D : ℝ) := by
      dsimp [μ]; rw [hlen]
      calc β / 2 * 4 * (Bloc_x.card : ℝ) * (1 / (D : ℝ))
          = (2 * β / (D : ℝ)) * (Bloc_x.card : ℝ) := by ring
        _ ≤ (2 * β / (D : ℝ)) * (BS : ℝ) := mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = 2 * β * (BS : ℝ) / (D : ℝ) := by ring
    have hpt (w : W' l) : slBd j w ≤
        (4 : ℝ) ^ tickCount Bloc_x w +
        Real.exp lam * (if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0) := by
      dsimp [slBd]; split_ifs
      · rw [mul_one, mul_comm]; exact le_add_of_nonneg_left (by positivity)
      · rw [mul_zero, Real.exp_zero, mul_one, mul_zero, add_zero]
    have htail_bd := poisEW_pow_tick_ge_two_le Bloc_x hlo_hi hβ.le (by norm_num : (1 : ℝ) ≤ 4)
    have hbase_eq := poisEW_pow_tick_eq Bloc_x (a := β) hlo_hi (by norm_num : (1 : ℝ) ≤ 4)
    have hb1 := poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)
    have hb2 : PoisBd (fun w : W' l => if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0) := by
      convert poisBd_ind_tick Bloc_x (fun k => 2 ≤ k) 1 4 zero_le_one (by norm_num) (fun k => (4 : ℝ) ^ k)
        (fun k => by rw [one_mul, abs_of_pos (by positivity)])
    have hsum_bd : PoisBd (fun w => (4 : ℝ) ^ tickCount Bloc_x w +
        Real.exp lam * (if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0)) := by
      obtain ⟨⟨B1, C1, hB1, hC1, hbd1⟩, hm1⟩ := hb1
      obtain ⟨⟨B2, C2, hB2, hC2, hbd2⟩, hm2⟩ := hb2
      refine ⟨⟨B1 + Real.exp lam * B2, max C1 C2, by positivity, le_max_of_le_left hC1, fun w => by
        calc |(4 : ℝ) ^ tickCount Bloc_x w +
                Real.exp lam * (if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0)|
            ≤ |(4 : ℝ) ^ tickCount Bloc_x w| +
                Real.exp lam * |if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0| := by
              calc _ ≤ _ + |Real.exp lam * _| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ B1 * C1 ^ tickCount Finset.univ w + Real.exp lam * (B2 * C2 ^ tickCount Finset.univ w) := add_le_add (hbd1 w) (mul_le_mul_of_nonneg_left (hbd2 w) (Real.exp_pos _).le)
          _ ≤ (B1 + Real.exp lam * B2) * (max C1 C2) ^ tickCount Finset.univ w := by
              rw [add_mul, mul_assoc]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hB1)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hB2) (Real.exp_pos _).le)⟩,
        fun n e => (hm1 n e).add (measurable_const.mul (hm2 n e))⟩
    have h1 := poisEW_mono (A := Bloc_x) hlo_hi hβ.le (hsl_bd j) hsum_bd hpt
    have hsum_eq : poisEW Bloc_x lo hi β (fun w => (4 : ℝ) ^ tickCount Bloc_x w +
        Real.exp lam * (if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0)) =
      poisEW Bloc_x lo hi β (fun w => (4 : ℝ) ^ tickCount Bloc_x w) +
        Real.exp lam * poisEW Bloc_x lo hi β (fun w => if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0) := by
      dsimp [poisEW]
      have hs1 := poisEW_summable (A := Bloc_x) (a := β) hlo_hi hb1
      have hs2 := (poisEW_summable (A := Bloc_x) (a := β) hlo_hi hb2).mul_left (Real.exp lam)
      rw [← tsum_mul_left, ← hs1.tsum_add hs2]
      refine tsum_congr fun n => ?_
      rw [← mul_assoc, mul_comm (Real.exp lam), mul_assoc, ← mul_add]
      congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add
          (integrable_pois_term (A := Bloc_x) hlo_hi hb1 (e := e))
          ((integrable_pois_term (A := Bloc_x) hlo_hi hb2 (e := e)).const_mul _)]
      · simp
    rw [hsum_eq, hbase_eq] at h1
    have hadd_le : poisEW Bloc_x lo hi β (slBd j) ≤ Real.exp μ + Real.exp lam * (μ ^ 2 * Real.exp μ) :=
      h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_bd (by positivity)))
    calc poisEW Bloc_x lo hi β (slBd j)
        ≤ Real.exp μ * (1 + Real.exp lam * μ ^ 2) := by linarith
      _ ≤ Real.exp μ * Real.exp (Real.exp lam * μ ^ 2) :=
          mul_le_mul_of_nonneg_left (by rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (μ + Real.exp lam * μ ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((2 * β * (BS : ℝ) + 1) / (D : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hμ_nn : 0 ≤ μ := mul_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (Nat.cast_nonneg _))
            (sub_nonneg.mpr hlo_hi)
          have hsq : Real.exp lam * μ ^ 2 ≤ 1 / (D : ℝ) := by
            have h1' : μ ^ 2 ≤ (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2 := by
              rw [← div_pow]; exact pow_le_pow_left₀ hμ_nn hμ_le 2
            calc Real.exp lam * μ ^ 2
                ≤ Real.exp lam * ((2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le
              _ = (Real.exp lam * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ)) / (D : ℝ) := by ring
              _ ≤ 1 / (D : ℝ) := div_le_div_of_nonneg_right hD_bd hDpos.le
          linarith [show (2 * β * (BS : ℝ) + 1) / (D : ℝ) = 2 * β * (BS : ℝ) / (D : ℝ) + 1 / (D : ℝ) by ring]
  refine h1_le.trans ((finset_prod_le_prod
    (fun j _ => poisEW_nonneg (div_le_div_of_nonneg_right (show (j.val : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) by push_cast; linarith) hDpos.le) hβ.le
      (fun _ => mul_nonneg (by positivity) (Real.exp_pos _).le))
    (fun j _ => hslice_le j)).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1; field_simp [hDpos.ne']

private lemma bad_sum_tail_color (S : Finset EI') {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (D : ℕ) (hD : 0 < D) (l : ℕ) (hl : 2 * radOf S + 2 ≤ l + 3)
    (hD_bd : Real.exp (2 * (((2 * (2 * radOf S + 2)) ^ 3 : ℕ) : ℝ) * (2 * β * ((nbhd S).card : ℝ) + 1) / η) *
      (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ) ≤ 1)
    (col : Fin 3 → Fin (2 * (2 * radOf S + 2))) :
    let L₀ : ℕ := 2 * radOf S + 2
    let K_col : ℕ := (2 * L₀) ^ 3
    let C := Finset.univ.filter fun x : X' l => colorMod L₀ l (by dsimp [L₀]; omega) x = col
    av' l β 0 (fun w =>
      if (η / (K_col : ℝ)) * (V' l : ℝ) ≤ ((C.filter fun x => BadD S (D := D) x w).card : ℝ)
      then 1 else 0) ≤ Real.exp (-(V' l : ℝ)) := by
  intro L₀ K_col C
  set BS : ℕ := (nbhd S).card
  set lam : ℝ := 2 * (K_col : ℝ) * (2 * β * (BS : ℝ) + 1) / η
  have hK_pos : (0 : ℝ) < (K_col : ℝ) := by dsimp [K_col, L₀]; positivity
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hZ_pos : 0 < raw' l β 0 (fun _ => 1) := by
    rw [raw'_eq_poisEW_wtA]
    have h0 := poisEW_zero_term_le (l := l) (A := Finset.univ) (lo := 0) (hi := 1) (a := β)
      zero_le_one hβ.le (G := fun w => wtA 0 w * 1)
      (poisBd_mul (poisBd_wtA 0) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)))
      (fun w => mul_nonneg (wtA_pos 0 w).le zero_le_one)
    have hp := wtA_pos (l := l) 0 (fun _ => ∅)
    change wtA 0 (fun _ => ∅) * 1 ≤ _ at h0
    linarith
  let Bloc (x : X' l) : Finset (E' l) := (nbhd S).image (shiftE x)
  have hdisj : (C : Set (X' l)).PairwiseDisjoint Bloc := by
    intro x hx y hy hxy
    exact colorMod_disjoint_nbhd S L₀ rfl hl hxy
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hbad_ind_eq (x : X' l) (w : W' l) :
      BadD S (D := D) x w ↔ BadD S (D := D) x (restrictW (Bloc x) w) := by
    refine exists_congr fun j => ?_
    have htc : tickCount (Bloc x) (sliceRaw D (restrictW (Bloc x) w) j) =
        tickCount (Bloc x) (sliceRaw D w j) :=
      Finset.sum_congr rfl fun e he => by simp [sliceRaw, restrictW, he]
    dsimp [Bloc] at htc; rw [htc]
  let H (x : X' l) (w : W' l) : ℝ :=
    Real.exp (lam * if BadD S (D := D) x w then 1 else 0)
  have hH_bd (x : X' l) : PoisBd (H x) := by
    obtain ⟨_, hm⟩ := poisBd_badD_ind S (D := D) x
    refine ⟨⟨Real.exp lam, 1, by positivity, le_rfl, fun w => by
      rw [one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by split_ifs <;> linarith)⟩, fun n e => ?_⟩
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (hm n e))
  have hmarkov (w : W' l) :
      (if (η / (K_col : ℝ)) * (V' l : ℝ) ≤ ((C.filter fun x => BadD S (D := D) x w).card : ℝ)
        then (1 : ℝ) else 0) ≤
      Real.exp (-lam * ((η / (K_col : ℝ)) * (V' l : ℝ))) *
        ∏ x ∈ C, H x (restrictW (Bloc x) w) := by
    have hprod_eq : ∏ x ∈ C, H x (restrictW (Bloc x) w) =
        Real.exp (lam * ((C.filter fun x => BadD S (D := D) x w).card : ℝ)) := by
      dsimp [H]; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 2
      have : ∑ x ∈ C, (if BadD S (D := D) x (restrictW (Bloc x) w) then (1 : ℝ) else 0) =
          ∑ x ∈ C, (if BadD S (D := D) x w then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun x _ => by simp only [hbad_ind_eq x w]
      rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hprod_eq, ← Real.exp_add]
    split_ifs with hge
    · exact Real.one_le_exp (by nlinarith)
    · exact (Real.exp_pos _).le
  have hbd_prod : PoisBd (fun w => ∏ x ∈ C, H x (restrictW (Bloc x) w)) :=
    poisBd_finset_prod C _ fun x _ => poisBd_restrictW (Bloc x) (hH_bd x)
  let Ball : Finset (E' l) := C.biUnion Bloc
  have hprod_res (w : W' l) : ∏ x ∈ C, H x (restrictW (Bloc x) w) =
      ∏ x ∈ C, H x (restrictW (Bloc x) (restrictW Ball w)) :=
    Finset.prod_congr rfl fun x hx => congrArg (H x) (funext fun e => by
      dsimp [restrictW]
      by_cases he : e ∈ Bloc x
      · rw [ite_eq_left he, ite_eq_left he, ite_eq_left (Finset.mem_biUnion.mpr ⟨x, hx, he⟩)]
      · rw [ite_eq_right he, ite_eq_right he])
  have hraw_le : raw' l β 0 (fun w => ∏ x ∈ C, H x (restrictW (Bloc x) w)) ≤
      raw' l β 0 (fun _ => 1) *
        ∏ x ∈ C, poisEW (Bloc x) 0 1 β (fun w => (4 : ℝ) ^ tickCount (Bloc x) w * H x w) := by
    rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
    have hdisj_out : Disjoint (Finset.univ \ Ball) Ball := Finset.sdiff_disjoint
    have hunion : (Finset.univ \ Ball) ∪ Ball = (Finset.univ : Finset (E' l)) :=
      Finset.sdiff_union_of_subset (Finset.subset_univ Ball)
    rw [show (fun w => wtA 0 w * ∏ x ∈ C, H x (restrictW (Bloc x) w)) =
        fun w => wtA 0 w * ∏ x ∈ C, H x (restrictW (Bloc x) (restrictW Ball w)) from
          funext fun w => by rw [← hprod_res w]]
    have h1 := poisEW_wtA_merge_le hdisj_out zero_le_one hβ.le 0
      (H := fun w => ∏ x ∈ C, H x (restrictW (Bloc x) w)) hbd_prod
      (fun w => Finset.prod_nonneg fun x _ => (Real.exp_pos _).le)
    rw [hunion] at h1
    have hfactor : poisEW Ball 0 1 β
        (fun w2 => (4 : ℝ) ^ tickCount Ball w2 * ∏ x ∈ C, H x (restrictW (Bloc x) w2)) =
      ∏ x ∈ C, poisEW (Bloc x) 0 1 β (fun w => (4 : ℝ) ^ tickCount (Bloc x) w * H x w) := by
      rw [poisEW_congr_supp (A := Ball) (fun w2 _ => by
        have htc : tickCount Ball w2 = ∑ x ∈ C, tickCount (Bloc x) (restrictW (Bloc x) w2) := by
          dsimp [tickCount, Ball]
          rw [Finset.sum_biUnion hdisj]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e he => by simp [restrictW, he]
        rw [htc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib])]
      exact poisEW_biUnion_prod C Bloc hdisj zero_le_one hβ.le
        (fun x w => (4 : ℝ) ^ tickCount (Bloc x) w * H x w)
        (fun x _ => poisBd_mul (poisBd_pow_tick (Bloc x) (by norm_num : (1 : ℝ) ≤ 4)) (hH_bd x))
    have hZ_ge : poisEW (Finset.univ \ Ball) 0 1 β (wtA 0) ≤
        poisEW (l := l) (Finset.univ : Finset (E' l)) 0 1 β (fun w : W' l => wtA 0 w * 1) := by
      simpa only [mul_one, hunion] using poisEW_wtA_mono_subset hdisj_out zero_le_one hβ.le 0
    rw [hfactor] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hZ_ge
      (Finset.prod_nonneg fun x _ => poisEW_nonneg zero_le_one hβ.le
        (fun w => mul_nonneg (by positivity) (Real.exp_pos _).le)))
  have hsite_bd (x : X' l) :
      poisEW (Bloc x) 0 1 β (fun w => (4 : ℝ) ^ tickCount (Bloc x) w * H x w) ≤
        Real.exp (2 * β * (BS : ℝ) + 1) :=
    bad_site_bd S hD x hβ hlam_pos hD_bd
  have hmeas_bad_ind : ∀ (n : ℕ) (e : Fin n → E' l),
      Measurable fun t : Fin n → ℝ =>
        if (η / (K_col : ℝ)) * (V' l : ℝ) ≤ ((C.filter fun x => BadD S (D := D) x (clock' e t)).card : ℝ)
        then (1 : ℝ) else 0 := by
    intro n e
    have hm_sum : Measurable (fun t : Fin n → ℝ => ((C.filter fun x => BadD S (D := D) x (clock' e t)).card : ℝ)) := by
      have heq : (fun t : Fin n → ℝ => ((C.filter fun x => BadD S (D := D) x (clock' e t)).card : ℝ)) =
          fun t => ∑ x ∈ C, if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0 := by
        funext t; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heq]; exact Finset.measurable_sum C fun x _ => (poisBd_badD_ind S (D := D) x).2 n e
    exact Measurable.ite (measurableSet_le measurable_const hm_sum) measurable_const measurable_const
  have hraw_markov : raw' l β 0 (fun w =>
      if (η / (K_col : ℝ)) * (V' l : ℝ) ≤ ((C.filter fun x => BadD S (D := D) x w).card : ℝ)
      then 1 else 0) ≤
      Real.exp (-lam * ((η / (K_col : ℝ)) * (V' l : ℝ))) *
        raw' l β 0 (fun w => ∏ x ∈ C, H x (restrictW (Bloc x) w)) := by
    rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
    let c := Real.exp (-lam * ((η / (K_col : ℝ)) * (V' l : ℝ)))
    have hbd_c : PoisBd (fun w => c * ∏ x ∈ C, H x (restrictW (Bloc x) w)) := by
      obtain ⟨⟨B₀, C', hB₀, hC', hbd⟩, hmeas⟩ := hbd_prod
      exact ⟨⟨c * B₀, C', by positivity, hC', fun w => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc c * |∏ x ∈ C, H x (restrictW (Bloc x) w)| ≤ c * (B₀ * C' ^ tickCount Finset.univ w) :=
          mul_le_mul_of_nonneg_left (hbd w) (Real.exp_pos _).le
        _ = (c * B₀) * C' ^ tickCount Finset.univ w := by ring⟩,
        fun n e => Measurable.const_mul (hmeas n e) c⟩
    have h1 := poisEW_mono (A := Finset.univ) zero_le_one hβ.le
      (poisBd_mul (poisBd_wtA 0) (poisBd_of_bdd 1 zero_le_one (fun w => by
        change |if (η / (K_col : ℝ)) * (V' l : ℝ) ≤ ((C.filter fun x => BadD S (D := D) x w).card : ℝ) then (1 : ℝ) else 0| ≤ 1
        split_ifs <;> norm_num) hmeas_bad_ind))
      (poisBd_mul (poisBd_wtA 0) hbd_c)
      (fun w => mul_le_mul_of_nonneg_left (hmarkov w) (wtA_pos 0 w).le)
    have heq : poisEW Finset.univ 0 1 β (fun w => wtA 0 w * (c * ∏ x ∈ C, H x (restrictW (Bloc x) w))) =
        c * poisEW Finset.univ 0 1 β (fun w => wtA 0 w * ∏ x ∈ C, H x (restrictW (Bloc x) w)) := by
      rw [show (fun w : W' l => wtA 0 w * (c * ∏ x ∈ C, H x (restrictW (Bloc x) w))) =
          fun w => c * (wtA 0 w * ∏ x ∈ C, H x (restrictW (Bloc x) w)) from
          funext fun _ => by ring, poisEW_mul_const]
    rwa [heq] at h1
  dsimp [av']
  rw [div_le_iff₀ hZ_pos]
  have hprod_le : ∏ x ∈ C, poisEW (Bloc x) 0 1 β (fun w => (4 : ℝ) ^ tickCount (Bloc x) w * H x w) ≤
      Real.exp ((2 * β * (BS : ℝ) + 1) * (V' l : ℝ)) := by
    have h1 : ∏ x ∈ C, poisEW (Bloc x) 0 1 β (fun w => (4 : ℝ) ^ tickCount (Bloc x) w * H x w) ≤
        ∏ _ ∈ C, Real.exp (2 * β * (BS : ℝ) + 1) :=
      finset_prod_le_prod
        (fun x _ => poisEW_nonneg zero_le_one hβ.le
          (fun w => mul_nonneg (by positivity) (Real.exp_pos _).le))
        (fun x _ => hsite_bd x)
    rw [Finset.prod_const, ← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hC_le : (C.card : ℝ) ≤ (V' l : ℝ) := by
      have h := Finset.card_le_univ C
      have hcardX : Fintype.card (X' l) = V' l := by simp [X', V']
      exact_mod_cast (h.trans_eq hcardX)
    rw [mul_comm (2 * β * (BS : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hC_le
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ.le) (Nat.cast_nonneg BS)) zero_le_one)
  calc raw' l β 0 _ ≤ Real.exp (-lam * ((η / (K_col : ℝ)) * (V' l : ℝ))) *
          (raw' l β 0 (fun _ => 1) * Real.exp ((2 * β * (BS : ℝ) + 1) * (V' l : ℝ))) :=
        hraw_markov.trans (mul_le_mul_of_nonneg_left
          (hraw_le.trans (mul_le_mul_of_nonneg_left hprod_le hZ_pos.le)) (Real.exp_pos _).le)
    _ = Real.exp (-lam * ((η / (K_col : ℝ)) * (V' l : ℝ)) + (2 * β * (BS : ℝ) + 1) * (V' l : ℝ)) *
          raw' l β 0 (fun _ => 1) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp (-(V' l : ℝ)) * raw' l β 0 (fun _ => 1) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ_pos.le
        have hlam_eq : lam * (η / (K_col : ℝ)) = 2 * (2 * β * (BS : ℝ) + 1) := by
          dsimp [lam]; field_simp [hη.ne', hK_pos.ne']
        have hV_nn : (0 : ℝ) ≤ (V' l : ℝ) := by positivity
        have heq1 : -lam * ((η / (K_col : ℝ)) * (V' l : ℝ)) = -2 * (2 * β * (BS : ℝ) + 1) * (V' l : ℝ) := by
          calc -lam * ((η / (K_col : ℝ)) * (V' l : ℝ)) = -(lam * (η / (K_col : ℝ))) * (V' l : ℝ) := by ring
            _ = -2 * (2 * β * (BS : ℝ) + 1) * (V' l : ℝ) := by rw [hlam_eq]; ring
        rw [heq1]
        have hB_nn : 0 ≤ 2 * β * (BS : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) hβ.le) (Nat.cast_nonneg BS)
        have : -2 * (2 * β * (BS : ℝ) + 1) * (V' l : ℝ) + (2 * β * (BS : ℝ) + 1) * (V' l : ℝ) =
            -(2 * β * (BS : ℝ) + 1) * (V' l : ℝ) := by ring
        rw [this]
        have h1 : -(2 * β * (BS : ℝ) + 1) ≤ -1 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hV_nn
        linarith

private lemma bad_sum_tail_combine {l D : ℕ} (S : Finset EI') {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (L₀ : ℕ) (hL₀ : 0 < L₀)
    (hcolor_bd : ∀ col : Fin 3 → Fin (2 * L₀),
      av' l β 0 (fun w =>
        if (η / (((2 * L₀) ^ 3 : ℕ) : ℝ)) * (V' l : ℝ) ≤
          (((Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = col).filter
            fun x => BadD S (D := D) x w).card : ℝ)
        then 1 else 0) ≤ Real.exp (-(V' l : ℝ))) :
    av' l β 0 (fun w =>
      if η * (V' l : ℝ) ≤ ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ)
      then 1 else 0) ≤ (((2 * L₀) ^ 3 : ℕ) : ℝ) * Real.exp (-(V' l : ℝ)) := by
  set K_col : ℕ := (2 * L₀) ^ 3
  have hK_pos : (0 : ℝ) < (K_col : ℝ) := by positivity
  have hK_ge1 : (1 : ℝ) ≤ (K_col : ℝ) := by
    exact_mod_cast (show 1 ≤ (2 * L₀) ^ 3 from Nat.one_le_pow 3 (2 * L₀) (by omega))
  let IndCol (col : Fin 3 → Fin (2 * L₀)) (w : W' l) : ℝ :=
    if (η / (K_col : ℝ)) * (V' l : ℝ) ≤
      (((Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = col).filter
        fun x => BadD S (D := D) x w).card : ℝ)
    then 1 else 0
  let IndAll (w : W' l) : ℝ :=
    if η * (V' l : ℝ) ≤ ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ)
    then 1 else 0
  have hunion (w : W' l) : IndAll w ≤ ∑ col : Fin 3 → Fin (2 * L₀), IndCol col w := by
    dsimp [IndAll, IndCol]
    split_ifs with hge
    · by_contra hlt; push Not at hlt
      have hall (col : Fin 3 → Fin (2 * L₀)) :
          (((Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = col).filter
            fun x => BadD S (D := D) x w).card : ℝ) < (η / (K_col : ℝ)) * (V' l : ℝ) := by
        by_contra hc; push Not at hc
        have h1 : (1 : ℝ) ≤ ∑ c : Fin 3 → Fin (2 * L₀),
            if (η / (K_col : ℝ)) * (V' l : ℝ) ≤
              (((Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = c).filter
                fun x => BadD S (D := D) x w).card : ℝ) then 1 else 0 :=
          (by rw [ite_eq_left hc] : (1 : ℝ) = _).trans_le
            (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ col))
        linarith
      have hcard_sum : ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ) =
          ∑ col : Fin 3 → Fin (2 * L₀),
            (((Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = col).filter
              fun x => BadD S (D := D) x w).card : ℝ) := by
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
      have hcard_col : (Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).card = K_col := by simp [K_col]
      have hsum_lt : ∑ col : Fin 3 → Fin (2 * L₀),
          (((Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = col).filter
            fun x => BadD S (D := D) x w).card : ℝ) <
          (K_col : ℝ) * ((η / (K_col : ℝ)) * (V' l : ℝ)) := by
        have := Finset.sum_lt_sum_of_nonempty (⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).Nonempty)
          fun col _ => hall col
        simpa [Finset.sum_const, nsmul_eq_mul, hcard_col] using this
      have : (K_col : ℝ) * ((η / (K_col : ℝ)) * (V' l : ℝ)) = η * (V' l : ℝ) := by
        field_simp [hK_pos.ne']
      linarith
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hmeas_col (col : Fin 3 → Fin (2 * L₀)) (n : ℕ) (e : Fin n → E' l) :
      Measurable fun t : Fin n → ℝ => IndCol col (clock' e t) := by
    let C := Finset.univ.filter fun x : X' l => colorMod L₀ l hL₀ x = col
    have hm_sum : Measurable (fun t : Fin n → ℝ => ((C.filter fun x => BadD S (D := D) x (clock' e t)).card : ℝ)) := by
      have heq : (fun t : Fin n → ℝ => ((C.filter fun x => BadD S (D := D) x (clock' e t)).card : ℝ)) =
          fun t => ∑ x ∈ C, if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0 := by
        funext t; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heq]; exact Finset.measurable_sum C fun x _ => (poisBd_badD_ind S (D := D) x).2 n e
    exact Measurable.ite (measurableSet_le measurable_const hm_sum) measurable_const measurable_const
  have hmeas_all (n : ℕ) (e : Fin n → E' l) : Measurable fun t : Fin n → ℝ => IndAll (clock' e t) := by
    have hm_sum : Measurable (fun t : Fin n → ℝ => ((Finset.univ.filter fun x : X' l => BadD S (D := D) x (clock' e t)).card : ℝ)) := by
      have heq : (fun t : Fin n → ℝ => ((Finset.univ.filter fun x : X' l => BadD S (D := D) x (clock' e t)).card : ℝ)) =
          fun t => ∑ x : X' l, if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0 := by
        funext t; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heq]; exact Finset.measurable_sum Finset.univ fun x _ => (poisBd_badD_ind S (D := D) x).2 n e
    exact Measurable.ite (measurableSet_le measurable_const hm_sum) measurable_const measurable_const
  have hadd_f (T : Finset (Fin 3 → Fin (2 * L₀))) :
      raw' l β 0 (fun w => ∑ col ∈ T, IndCol col w) = ∑ col ∈ T, raw' l β 0 (IndCol col) := by
    have hsum_bd_T (T' : Finset (Fin 3 → Fin (2 * L₀))) (w : W' l) : |∑ col ∈ T', IndCol col w| ≤ (K_col : ℝ) := by
      calc _ ≤ ∑ _ ∈ T', (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => by dsimp [IndCol]; split_ifs <;> norm_num)
        _ = (T'.card : ℝ) := by simp
        _ ≤ (K_col : ℝ) := by
            have hc : (Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).card = K_col := by simp [K_col]
            exact_mod_cast (Finset.card_le_univ T').trans_eq hc
    have hind_bd (c : Fin 3 → Fin (2 * L₀)) (w : W' l) : |IndCol c w| ≤ (K_col : ℝ) := by
      dsimp [IndCol]
      split_ifs
      · simpa using hK_ge1
      · rw [abs_zero]; exact hK_pos.le
    induction T using Finset.induction with
    | empty => simp [raw'_eq_zero_of_bound]
    | insert c T hc ih =>
      simp_rw [Finset.sum_insert hc]
      rw [FCCC.CB.raw'_add hβ.le 0 (M := (K_col : ℝ)) hK_pos.le (hind_bd c) (hsum_bd_T T)
          (fun n e => integrable_wt_mul_of_meas 0 e (M := (K_col : ℝ)) (hind_bd c) (hmeas_col c n e))
          (fun n e => integrable_wt_mul_of_meas 0 e (M := (K_col : ℝ))
            (hsum_bd_T T) (Finset.measurable_sum T fun col _ => hmeas_col col n e)), ih]
  have hall_bd (w : W' l) : |IndAll w| ≤ (K_col : ℝ) := by
    dsimp [IndAll]
    split_ifs
    · simpa using hK_ge1
    · rw [abs_zero]; exact hK_pos.le
  have hsum_bd_all (w : W' l) : |∑ col : Fin 3 → Fin (2 * L₀), IndCol col w| ≤ (K_col : ℝ) := by
    calc _ ≤ ∑ _ : Fin 3 → Fin (2 * L₀), (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by dsimp [IndCol]; split_ifs <;> norm_num)
      _ = (K_col : ℝ) := by simp [K_col]
  have hmono := FCCC.CB.av'_mono hβ 0 (M := (K_col : ℝ)) hK_pos.le hall_bd hsum_bd_all hunion
    (fun n e => integrable_wt_mul_of_meas 0 e (M := (K_col : ℝ)) hall_bd (hmeas_all n e))
    (fun n e => integrable_wt_mul_of_meas 0 e (M := (K_col : ℝ)) hsum_bd_all
      (Finset.measurable_sum Finset.univ fun col _ => hmeas_col col n e))
  have hsum_eq : av' l β 0 (fun w => ∑ col : Fin 3 → Fin (2 * L₀), IndCol col w) =
      ∑ col : Fin 3 → Fin (2 * L₀), av' l β 0 (IndCol col) := by
    dsimp [av']; rw [hadd_f Finset.univ, Finset.sum_div]
  have hle := Finset.sum_le_sum fun col (_ : col ∈ Finset.univ) => hcolor_bd col
  have hcard_col : (Finset.univ : Finset (Fin 3 → Fin (2 * L₀))).card = K_col := by simp [K_col]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_col] at hle
  exact hmono.trans (hsum_eq.trans_le hle)

theorem bad_sum_tail (S : Finset EI') {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    let L₀ : ℕ := 2 * radOf S + 2
    let K_col : ℕ := (2 * L₀) ^ 3
    let BS : ℕ := (nbhd S).card
    let lam : ℝ := 2 * (K_col : ℝ) * (2 * β * (BS : ℝ) + 1) / η
    ∀ D : ℕ, 0 < D → Real.exp lam * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ≤ 1 →
    ∀ l : ℕ, L₀ ≤ l + 3 →
      av' l β 0 (fun w =>
        if η * (V' l : ℝ) ≤ ((Finset.univ.filter fun x : X' l => BadD S (D := D) x w).card : ℝ)
        then 1 else 0) ≤ (K_col : ℝ) * Real.exp (-(V' l : ℝ)) := by
  intro L₀ K_col BS lam D hD hD_bd l hl
  exact bad_sum_tail_combine S hβ hη L₀ (by dsimp [L₀]; omega) fun col =>
    bad_sum_tail_color S hβ hη D hD l hl hD_bd col

end FCCC.CB6
end
