import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GridCycle

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff Classical

lemma fubini_line_pigeonhole {d : ℝ} (hd : 0 < d) (M : ℕ) {g : ℂ → ℝ}
    (hg_c : ContinuousOn g (closure unitDisk)) (hg_nn : ∀ z ∈ unitDisk, 0 ≤ g z) :
    let ge : ℝ → ℝ → ℝ := fun x y => if (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk then g ((x : ℂ) + (y : ℂ) * Complex.I) else 0
    ∃ t ∈ Ioo (0 : ℝ) (d / 2),
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((∫ x in Icc (-2 : ℝ) 2, ge x ((k : ℝ) * d - t)) +
         (∫ x in Icc (-2 : ℝ) 2, ge x ((k : ℝ) * d + t)))) +
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((∫ y in Icc (-2 : ℝ) 2, ge ((k : ℝ) * d - t) y) +
         (∫ y in Icc (-2 : ℝ) 2, ge ((k : ℝ) * d + t) y))) ≤
      (4 / d) * ∫ z in unitDisk, g z := by
  intro ge
  set B : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hge_nn : ∀ x y : ℝ, 0 ≤ ge x y := fun x y => by
    dsimp only [ge]; split_ifs with h
    · exact hg_nn _ h
    · exact le_rfl
  obtain ⟨Mg, hMg⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hg_c
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg 0 (subset_closure (by simp [unitDisk])))
  have hge_le : ∀ x y : ℝ, ge x y ≤ Mg := fun x y => by
    dsimp only [ge]; split_ifs with h
    · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg _ (subset_closure h))
    · exact hMg0
  have hge_int_box : ∀ (S : Set ℝ) (T : Set ℝ), MeasurableSet S → MeasurableSet T →
      volume S < ⊤ → volume T < ⊤ →
      IntegrableOn (fun p : ℝ × ℝ => ge p.1 p.2) (S ×ˢ T) volume := fun S T hS hT hSf hTf => by
    have hfin : IsFiniteMeasure (volume.restrict (S ×ˢ T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top hSf hTf⟩
    have hc_emb : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hD_open : IsOpen {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} := unitDisk_isOpen.preimage hc_emb
    refine (integrable_const Mg).mono' ?_ (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hge_nn p.1 p.2)]; exact hge_le p.1 p.2)
    have hcm : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) {p | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} :=
      hg_c.comp hc_emb.continuousOn fun _ hp => subset_closure hp
    have hle_m : (volume.restrict (S ×ˢ T)).restrict {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} ≤
        volume.restrict {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} := by
      rw [Measure.restrict_restrict hD_open.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
    exact ((aestronglyMeasurable_indicator_iff hD_open.measurableSet).2
      ((hcm.aestronglyMeasurable hD_open.measurableSet).mono_measure hle_m)).congr
      (Eventually.of_forall fun p => by dsimp only [ge]; by_cases hp : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk <;> simp [hp])
  have hge_int_line_h : ∀ y : ℝ, IntegrableOn (fun x : ℝ => ge x y) (Icc (-2 : ℝ) 2) volume := fun y => by
    have hfin : IsFiniteMeasure (volume.restrict (Icc (-2 : ℝ) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hc_emb : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
    have hopen : IsOpen {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := unitDisk_isOpen.preimage hc_emb
    refine (integrable_const Mg).mono' ?_ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hge_nn x y)]; exact hge_le x y)
    have hcm : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) {x | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} :=
      hg_c.comp hc_emb.continuousOn fun _ hx => subset_closure hx
    have hle_m : (volume.restrict (Icc (-2 : ℝ) 2)).restrict {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} ≤
        volume.restrict {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := by
      rw [Measure.restrict_restrict hopen.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
    exact ((aestronglyMeasurable_indicator_iff hopen.measurableSet).2
      ((hcm.aestronglyMeasurable hopen.measurableSet).mono_measure hle_m)).congr
      (Eventually.of_forall fun x => by dsimp only [ge]; by_cases hx : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk <;> simp [hx])
  have hge_int_line_v : ∀ x : ℝ, IntegrableOn (fun y : ℝ => ge x y) (Icc (-2 : ℝ) 2) volume := fun x => by
    have hfin : IsFiniteMeasure (volume.restrict (Icc (-2 : ℝ) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hc_emb : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hopen : IsOpen {y : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := unitDisk_isOpen.preimage hc_emb
    refine (integrable_const Mg).mono' ?_ (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hge_nn x y)]; exact hge_le x y)
    have hcm : ContinuousOn (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) {y | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} :=
      hg_c.comp hc_emb.continuousOn fun _ hy => subset_closure hy
    have hle_m : (volume.restrict (Icc (-2 : ℝ) 2)).restrict {y : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} ≤
        volume.restrict {y : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := by
      rw [Measure.restrict_restrict hopen.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
    exact ((aestronglyMeasurable_indicator_iff hopen.measurableSet).2
      ((hcm.aestronglyMeasurable hopen.measurableSet).mono_measure hle_m)).congr
      (Eventually.of_forall fun y => by dsimp only [ge]; by_cases hy : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk <;> simp [hy])
  -- Integrals over ℝ × ℝ in terms of ∫_{unitDisk} g
  set I_disk : ℝ := ∫ z in unitDisk, g z
  have hI_eq_prod : ∫ p : ℝ × ℝ, ge p.1 p.2 ∂(volume.prod volume) = I_disk := by
    have hvp := Complex.volume_preserving_equiv_real_prod.symm
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' unitDisk = {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq]
      rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by apply Complex.ext <;> simp]
    have hm : MeasurableSet {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} :=
      (unitDisk_isOpen.preimage ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).measurableSet
    have h1 := hvp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding g unitDisk
    rw [hpre] at h1
    change ∫ p : ℝ × ℝ, ge p.1 p.2 = ∫ z in unitDisk, g z
    rw [← h1, ← integral_indicator hm]
    congr 1; funext p; dsimp only [ge]
    by_cases hp : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk
    · rw [ite_eq_left hp, indicator_of_mem (show p ∈ {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} from hp)]
      congr 1; apply Complex.ext <;> simp
    · rw [ite_eq_right hp, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} from hp)]
  have hge_int_all : Integrable (fun p : ℝ × ℝ => ge p.1 p.2) (volume.prod volume) := by
    have hvp := Complex.volume_preserving_equiv_real_prod.symm
    have hi : IntegrableOn g unitDisk volume := (hg_c.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' unitDisk = {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq]
      rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by apply Complex.ext <;> simp]
    have hm : MeasurableSet {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} :=
      (unitDisk_isOpen.preimage ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).measurableSet
    rw [← hvp.integrableOn_comp_preimage Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre] at hi
    have hgi : Integrable ({p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk}.indicator
        (fun p : ℝ × ℝ => g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) (volume.prod volume) :=
      (integrable_indicator_iff hm).2 (hi.congr_fun (fun p _ => by
        dsimp only [Function.comp_def]
        rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by apply Complex.ext <;> simp]) hm)
    exact hgi.congr (Eventually.of_forall fun p => by
      dsimp only [ge]; by_cases hp : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk <;> simp [hp])
  -- Define h_y(y) = ∫_{[-2,2]} ge x y dx and h_x(x) = ∫_{[-2,2]} ge x y dy
  set hy_fn : ℝ → ℝ := fun y => ∫ x in Icc (-2 : ℝ) 2, ge x y
  set hx_fn : ℝ → ℝ := fun x => ∫ y in Icc (-2 : ℝ) 2, ge x y
  have hhy_nn : ∀ y : ℝ, 0 ≤ hy_fn y := fun y => setIntegral_nonneg measurableSet_Icc fun x _ => hge_nn x y
  have hhx_nn : ∀ x : ℝ, 0 ≤ hx_fn x := fun x => setIntegral_nonneg measurableSet_Icc fun y _ => hge_nn x y
  have hhy_eq : hy_fn = fun y : ℝ => ∫ x : ℝ, ge x y := funext fun y => by
    dsimp only [hy_fn]
    rw [← integral_indicator measurableSet_Icc]; congr 1; funext x
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; dsimp only [ge]; rw [ite_eq_right fun hm => hx (by
        rw [unitDisk, mem_ball_zero_iff] at hm
        have hre := (Complex.abs_re_le_norm _).trans hm.le
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
        exact abs_le.1 (by linarith))]
  have hhx_eq : hx_fn = fun x : ℝ => ∫ y : ℝ, ge x y := funext fun x => by
    dsimp only [hx_fn]
    rw [← integral_indicator measurableSet_Icc]; congr 1; funext y
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; dsimp only [ge]; rw [ite_eq_right fun hm => hy (by
        rw [unitDisk, mem_ball_zero_iff] at hm
        have him := (Complex.abs_im_le_norm _).trans hm.le
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero] at him
        exact abs_le.1 (by linarith))]
  have hhy_int : Integrable hy_fn volume := hhy_eq ▸ hge_int_all.integral_prod_right
  have hhx_int : Integrable hx_fn volume := hhx_eq ▸ hge_int_all.integral_prod_left
  have hsum_hy : ∫ y : ℝ, hy_fn y = I_disk := by
    rw [hhy_eq, ← integral_prod_symm _ hge_int_all, hI_eq_prod]
  have hsum_hx : ∫ x : ℝ, hx_fn x = I_disk := by
    rw [hhx_eq, ← integral_prod _ hge_int_all, hI_eq_prod]
  -- Change variables for each k: ∫_{0}^{d/2} (f(kd - t) + f(kd + t)) dt = ∫_{Ioo (kd - d/2) kd ∪ Ioo kd (kd + d/2)} f
  have hsub_emb : ∀ c : ℝ, MeasurableEmbedding (fun t : ℝ => c - t) := fun c => by
    rw [show (fun t : ℝ => c - t) = fun t => c + -t from funext fun t => sub_eq_add_neg c t]
    exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft c)).measurableEmbedding
  have hshift_sub_int : ∀ (f : ℝ → ℝ), Integrable f volume → ∀ k : ℤ,
      IntegrableOn (fun t : ℝ => f ((k : ℝ) * d - t)) (Ioo 0 (d / 2)) volume ∧
      ∫ t in Ioo (0 : ℝ) (d / 2), f ((k : ℝ) * d - t) = ∫ u in Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d), f u := fun f hf k => by
    have hm : MeasurePreserving (fun t : ℝ => (k : ℝ) * d - t) volume volume := by
      rw [show (fun t : ℝ => (k : ℝ) * d - t) = (fun x => (k : ℝ) * d + x) ∘ (fun t => -t) from funext fun t => sub_eq_add_neg _ _]
      exact (measurePreserving_add_left volume ((k : ℝ) * d)).comp (Measure.measurePreserving_neg volume)
    have hpre : (fun t : ℝ => (k : ℝ) * d - t) ⁻¹' Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d) = Ioo 0 (d / 2) := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    refine ⟨?_, ?_⟩
    · have := (hm.integrableOn_comp_preimage (hsub_emb ((k : ℝ) * d)) (f := f) (s := Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d))).2 hf.integrableOn
      rwa [hpre] at this
    · have := hm.setIntegral_preimage_emb (hsub_emb ((k : ℝ) * d)) f (Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d))
      rwa [hpre] at this
  have hshift_add_int : ∀ (f : ℝ → ℝ), Integrable f volume → ∀ k : ℤ,
      IntegrableOn (fun t : ℝ => f ((k : ℝ) * d + t)) (Ioo 0 (d / 2)) volume ∧
      ∫ t in Ioo (0 : ℝ) (d / 2), f ((k : ℝ) * d + t) = ∫ u in Ioo ((k : ℝ) * d) ((k : ℝ) * d + d / 2), f u := fun f hf k => by
    have hm := measurePreserving_add_left volume ((k : ℝ) * d)
    have hpre : (fun t : ℝ => (k : ℝ) * d + t) ⁻¹' Ioo ((k : ℝ) * d) ((k : ℝ) * d + d / 2) = Ioo 0 (d / 2) := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    refine ⟨?_, ?_⟩
    · have := (hm.integrableOn_comp_preimage (Homeomorph.addLeft ((k : ℝ) * d)).measurableEmbedding (f := f) (s := Ioo ((k : ℝ) * d) ((k : ℝ) * d + d / 2))).2 hf.integrableOn
      rwa [hpre] at this
    · have := hm.setIntegral_preimage_emb (Homeomorph.addLeft ((k : ℝ) * d)).measurableEmbedding f (Ioo ((k : ℝ) * d) ((k : ℝ) * d + d / 2))
      rwa [hpre] at this
  have hint_sum_local : ∀ {s : Finset ℤ} {μ : Measure ℝ} {F : ℤ → ℝ → ℝ},
      (∀ k ∈ s, Integrable (F k) μ) → Integrable (fun t => ∑ k ∈ s, F k t) μ := by
    intro s μ F hF; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hF a (Finset.mem_cons_self a s)).add (ih fun k hk => hF k (Finset.mem_cons_of_mem hk))
  have hint_fin_local : ∀ {s : Finset ℤ} {μ : Measure ℝ} {F : ℤ → ℝ → ℝ},
      (∀ k ∈ s, Integrable (F k) μ) → ∫ t, (∑ k ∈ s, F k t) ∂μ = ∑ k ∈ s, ∫ t, F k t ∂μ := by
    intro s μ F hF; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      rw [integral_add (hF a (Finset.mem_cons_self a s)) (hint_sum_local fun k hk => hF k (Finset.mem_cons_of_mem hk)),
          ih fun k hk => hF k (Finset.mem_cons_of_mem hk)]
  have hdisj_sum : ∀ (f : ℝ → ℝ), Integrable f volume → (∀ x, 0 ≤ f x) →
      ∫ t in Ioo (0 : ℝ) (d / 2),
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M, (f ((k : ℝ) * d - t) + f ((k : ℝ) * d + t))) ≤
      ∫ x : ℝ, f x := fun f hf hf_nn => by
    have hshift_m := hshift_sub_int f hf
    have hshift_p := hshift_add_int f hf
    rw [hint_fin_local (F := fun k t => f ((k : ℝ) * d - t) + f ((k : ℝ) * d + t))
        fun k _ => (hshift_m k).1.add (hshift_p k).1]
    have hrew : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ∫ t in Ioo (0 : ℝ) (d / 2), (f ((k : ℝ) * d - t) + f ((k : ℝ) * d + t)) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((∫ u in Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d), f u) + (∫ u in Ioo ((k : ℝ) * d) ((k : ℝ) * d + d / 2), f u)) :=
      Finset.sum_congr rfl fun k _ => by rw [integral_add (hshift_m k).1 (hshift_p k).1, (hshift_m k).2, (hshift_p k).2]
    rw [hrew]
    have hcomb : ∀ k : ℤ, (∫ u in Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d), f u) +
        (∫ u in Ioo ((k : ℝ) * d) ((k : ℝ) * d + d / 2), f u) =
        ∫ u in Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d + d / 2), f u := fun k => by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) * d - d / 2 ≤ (k : ℝ) * d),
          ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) * d ≤ (k : ℝ) * d + d / 2),
          ← intervalIntegral.integral_of_le (by linarith : (k : ℝ) * d - d / 2 ≤ (k : ℝ) * d + d / 2),
          intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable]
    simp_rw [hcomb]
    have hdisj : Set.Pairwise (↑(Finset.Icc (-(M : ℤ)) M) : Set ℤ)
        fun j k => Disjoint (Ioo ((j : ℝ) * d - d / 2) ((j : ℝ) * d + d / 2))
          (Ioo ((k : ℝ) * d - d / 2) ((k : ℝ) * d + d / 2)) := by
      intro j _ k _ hjk
      refine Set.disjoint_left.2 fun u hj hk => ?_
      rcases lt_or_gt_of_ne hjk with h | h
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
        nlinarith [hj.2, hk.1]
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
        nlinarith [hk.2, hj.1]
    rw [← integral_biUnion_finset _ (fun _ _ => measurableSet_Ioo) hdisj (fun _ _ => hf.integrableOn)]
    exact setIntegral_le_integral hf (Eventually.of_forall hf_nn)
  set F_tot : ℝ → ℝ := fun t =>
    (∑ k ∈ Finset.Icc (-(M : ℤ)) M, (hy_fn ((k : ℝ) * d - t) + hy_fn ((k : ℝ) * d + t))) +
    (∑ k ∈ Finset.Icc (-(M : ℤ)) M, (hx_fn ((k : ℝ) * d - t) + hx_fn ((k : ℝ) * d + t)))
  have hi1 : IntegrableOn (fun t => ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (hy_fn ((k : ℝ) * d - t) + hy_fn ((k : ℝ) * d + t))) (Ioo 0 (d / 2)) volume :=
    hint_sum_local fun k _ => (hshift_sub_int hy_fn hhy_int k).1.add (hshift_add_int hy_fn hhy_int k).1
  have hi2 : IntegrableOn (fun t => ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (hx_fn ((k : ℝ) * d - t) + hx_fn ((k : ℝ) * d + t))) (Ioo 0 (d / 2)) volume :=
    hint_sum_local fun k _ => (hshift_sub_int hx_fn hhx_int k).1.add (hshift_add_int hx_fn hhx_int k).1
  have hF_int : IntegrableOn F_tot (Ioo (0 : ℝ) (d / 2)) volume := hi1.add hi2
  have hF_bd : ∫ t in Ioo (0 : ℝ) (d / 2), F_tot t ≤ 2 * I_disk := by
    have h1 := hdisj_sum hy_fn hhy_int hhy_nn
    have h2 := hdisj_sum hx_fn hhx_int hhx_nn
    rw [show F_tot = _ from rfl, integral_add hi1 hi2]
    linarith [h1, h2, hsum_hy, hsum_hx]
  -- Pigeonhole!
  by_contra hall; push Not at hall
  have hfin_I : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (d / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hlt_int := setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) hF_int measurableSet_Ioo fun t ht => (hall t ht).le
  have hconst_val : ∫ _ in Ioo (0 : ℝ) (d / 2), ((4 / d) * I_disk) = 2 * I_disk := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    field_simp [hd.ne']; ring
  -- Strict inequality because F_tot t > (4/d) I_disk everywhere on nonempty Ioo 0 (d/2)!
  have hpos_diff : 0 < ∫ t in Ioo (0 : ℝ) (d / 2), (F_tot t - (4 / d) * I_disk) := by
    refine setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => sub_nonneg.2 (hall t ht).le)
      (hF_int.sub (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))) |>.2 ?_
    have hsup : Ioo (0 : ℝ) (d / 2) ⊆ Function.support (fun t => F_tot t - (4 / d) * I_disk) ∩ Ioo (0 : ℝ) (d / 2) :=
      fun t ht => ⟨ne_of_gt (by linarith [hall t ht]), ht⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)) (measure_mono hsup)
  rw [integral_sub hF_int (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)), hconst_val] at hpos_diff
  linarith


/-- Horizontal line intersects the unit circle in a measure-0 set. -/
lemma measure_norm_eq_one_horiz (y : ℝ) :
    volume {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1} = 0 := by
  have hsub : {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1} ⊆
      ({Real.sqrt (1 - y ^ 2), -Real.sqrt (1 - y ^ 2)} : Set ℝ) := by
    intro x hx
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [norm_sq_eq_re_im] at h1; simpa using h1
    have hxs : x ^ 2 = Real.sqrt (1 - y ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg x])]; linarith
    have hor : x = Real.sqrt (1 - y ^ 2) ∨ x = -Real.sqrt (1 - y ^ 2) := sq_eq_sq_iff_eq_or_eq_neg.1 hxs
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hor
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

/-- Vertical line intersects the unit circle in a measure-0 set. -/
lemma measure_norm_eq_one_vert (x : ℝ) :
    volume {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1} = 0 := by
  have hsub : {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1} ⊆
      ({Real.sqrt (1 - x ^ 2), -Real.sqrt (1 - x ^ 2)} : Set ℝ) := by
    intro y hy
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = 1 := by rw [hy, one_pow]
      rw [norm_sq_eq_re_im] at h1; simpa using h1
    have hys : y ^ 2 = Real.sqrt (1 - x ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg y])]; linarith
    have hor : y = Real.sqrt (1 - x ^ 2) ∨ y = -Real.sqrt (1 - x ^ 2) := sq_eq_sq_iff_eq_or_eq_neg.1 hys
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hor
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

/-- Horizontal edge difference bound, handling measure-0 circle crossings via a.e. inequality. -/
lemma edge_diff_bound_horiz {a b y c B : ℝ} {Fe dφe : ℂ → ℝ} {q : ℝ → ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hi_prod : IntegrableOn (fun x : ℝ => Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume)
    (hi_dφ : IntegrableOn (fun x : ℝ => dφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume)
    (hi_sq : IntegrableOn (fun x : ℝ => Real.sqrt (q x)) (Ioo a b) volume)
    (hF_bd : ∀ x ∈ Ioo a b, |Fe ((x : ℂ) + (y : ℂ) * Complex.I) - c| ≤ B)
    (hdφ_bd : ∀ x ∈ Ioo a b, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1 →
      |dφe ((x : ℂ) + (y : ℂ) * Complex.I)| ≤ Real.sqrt (q x)) :
    |(∫ x in Ioo a b, Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I)) -
      c * (∫ x in Ioo a b, dφe ((x : ℂ) + (y : ℂ) * Complex.I))| ≤
      B * ∫ x in Ioo a b, Real.sqrt (q x) := by
  have _ := hab
  have hne : ∀ᵐ (x : ℝ) ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {x : ℝ | ¬‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1} = {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1} from
      Set.ext fun _ => not_not]
    exact measure_norm_eq_one_horiz y
  rw [← integral_const_mul, ← integral_sub hi_prod (hi_dφ.const_mul c), ← integral_const_mul]
  calc |∫ x in Ioo a b, (Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
          c * dφe ((x : ℂ) + (y : ℂ) * Complex.I))|
      ≤ ∫ x in Ioo a b, |Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
          c * dφe ((x : ℂ) + (y : ℂ) * Complex.I)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x : ℝ => Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
              c * dφe ((x : ℂ) + (y : ℂ) * Complex.I))
    _ ≤ ∫ x in Ioo a b, B * Real.sqrt (q x) := by
          refine integral_mono_ae ((hi_prod.sub (hi_dφ.const_mul c)).norm) (hi_sq.const_mul B) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with x hx hne'
          have hrw : Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
              c * dφe ((x : ℂ) + (y : ℂ) * Complex.I) =
              (Fe ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) := by ring
          rw [hrw, abs_mul]
          exact mul_le_mul (hF_bd x hx) (hdφ_bd x hx hne') (abs_nonneg _) hB

/-- Vertical edge difference bound, handling measure-0 circle crossings via a.e. inequality. -/
lemma edge_diff_bound_vert {a b x c B : ℝ} {Fe dφe : ℂ → ℝ} {q : ℝ → ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B)
    (hi_prod : IntegrableOn (fun y : ℝ => Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume)
    (hi_dφ : IntegrableOn (fun y : ℝ => dφe ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioo a b) volume)
    (hi_sq : IntegrableOn (fun y : ℝ => Real.sqrt (q y)) (Ioo a b) volume)
    (hF_bd : ∀ y ∈ Ioo a b, |Fe ((x : ℂ) + (y : ℂ) * Complex.I) - c| ≤ B)
    (hdφ_bd : ∀ y ∈ Ioo a b, ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1 →
      |dφe ((x : ℂ) + (y : ℂ) * Complex.I)| ≤ Real.sqrt (q y)) :
    |(∫ y in Ioo a b, Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I)) -
      c * (∫ y in Ioo a b, dφe ((x : ℂ) + (y : ℂ) * Complex.I))| ≤
      B * ∫ y in Ioo a b, Real.sqrt (q y) := by
  have _ := hab
  have hne : ∀ᵐ (y : ℝ) ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {y : ℝ | ¬‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≠ 1} = {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = 1} from
      Set.ext fun _ => not_not]
    exact measure_norm_eq_one_vert x
  rw [← integral_const_mul, ← integral_sub hi_prod (hi_dφ.const_mul c), ← integral_const_mul]
  calc |∫ y in Ioo a b, (Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
          c * dφe ((x : ℂ) + (y : ℂ) * Complex.I))|
      ≤ ∫ y in Ioo a b, |Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
          c * dφe ((x : ℂ) + (y : ℂ) * Complex.I)| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y : ℝ => Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
              c * dφe ((x : ℂ) + (y : ℂ) * Complex.I))
    _ ≤ ∫ y in Ioo a b, B * Real.sqrt (q y) := by
          refine integral_mono_ae ((hi_prod.sub (hi_dφ.const_mul c)).norm) (hi_sq.const_mul B) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with y hy hne'
          have hrw : Fe ((x : ℂ) + (y : ℂ) * Complex.I) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) -
              c * dφe ((x : ℂ) + (y : ℂ) * Complex.I) =
              (Fe ((x : ℂ) + (y : ℂ) * Complex.I) - c) * dφe ((x : ℂ) + (y : ℂ) * Complex.I) := by ring
          rw [hrw, abs_mul]
          exact mul_le_mul (hF_bd y hy) (hdφ_bd y hy hne') (abs_nonneg _) hB

/-- Integrability of a function continuous on unitDisk, zero outside closedBall 0 1, bounded on closedBall 0 1. -/
lemma integrableOn_ext_disk_horiz {a b y M : ℝ} {f : ℂ → ℝ}
    (hf_c : ContinuousOn f (closure unitDisk)) (hM0 : 0 ≤ M) (hM : ∀ z ∈ closure unitDisk, ‖f z‖ ≤ M) :
    IntegrableOn (fun x : ℝ => if ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 then f ((x : ℂ) + (y : ℂ) * Complex.I) else 0) (Ioo a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hc_e : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
  have hcl : IsClosed {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} := isClosed_le hc_e.norm continuous_const
  have hcm : ContinuousOn (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} :=
    hf_c.comp hc_e.continuousOn fun x hx => by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hx
  refine (integrable_const M).mono' ?_ (Eventually.of_forall fun x => by
    by_cases hx : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1
    · rw [ite_eq_left hx]; exact hM _ (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hx)
    · rw [ite_eq_right hx, norm_zero]; exact hM0)
  have hle_m : (volume.restrict (Ioo a b)).restrict {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} ≤
      volume.restrict {x : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} := by
    rw [Measure.restrict_restrict hcl.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
  exact ((aestronglyMeasurable_indicator_iff hcl.measurableSet).2
    ((hcm.aestronglyMeasurable hcl.measurableSet).mono_measure hle_m)).congr
    (Eventually.of_forall fun x => by rfl)

lemma integrableOn_ext_disk_vert {a b x M : ℝ} {f : ℂ → ℝ}
    (hf_c : ContinuousOn f (closure unitDisk)) (hM0 : 0 ≤ M) (hM : ∀ z ∈ closure unitDisk, ‖f z‖ ≤ M) :
    IntegrableOn (fun y : ℝ => if ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 then f ((x : ℂ) + (y : ℂ) * Complex.I) else 0) (Ioo a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hc_e : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcl : IsClosed {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} := isClosed_le hc_e.norm continuous_const
  have hcm : ContinuousOn (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} :=
    hf_c.comp hc_e.continuousOn fun y hy => by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hy
  refine (integrable_const M).mono' ?_ (Eventually.of_forall fun y => by
    by_cases hy : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1
    · rw [ite_eq_left hy]; exact hM _ (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hy)
    · rw [ite_eq_right hy, norm_zero]; exact hM0)
  have hle_m : (volume.restrict (Ioo a b)).restrict {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} ≤
      volume.restrict {y : ℝ | ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1} := by
    rw [Measure.restrict_restrict hcl.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
  exact ((aestronglyMeasurable_indicator_iff hcl.measurableSet).2
    ((hcm.aestronglyMeasurable hcl.measurableSet).mono_measure hle_m)).congr
    (Eventually.of_forall fun y => by rfl)

noncomputable def gXSet (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset ℝ :=
  S.biUnion fun p => {(p.1 : ℝ) * d - t, ((p.1 : ℝ) + 1) * d + t}
noncomputable def gYSet (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset ℝ :=
  S.biUnion fun p => {(p.2 : ℝ) * d - t, ((p.2 : ℝ) + 1) * d + t}
noncomputable def gXs (S : Finset (ℤ × ℤ)) (d t : ℝ) : List ℝ := (gXSet S d t).sort (· ≤ ·)
noncomputable def gYs (S : Finset (ℤ × ℤ)) (d t : ℝ) : List ℝ := (gYSet S d t).sort (· ≤ ·)
noncomputable def gNx (S : Finset (ℤ × ℤ)) (d t : ℝ) : ℕ := (gXs S d t).length
noncomputable def gNy (S : Finset (ℤ × ℤ)) (d t : ℝ) : ℕ := (gYs S d t).length
noncomputable def gXPos (S : Finset (ℤ × ℤ)) (d t : ℝ) (i : ℤ) : ℝ := (gXs S d t).getD i.toNat 0
noncomputable def gYPos (S : Finset (ℤ × ℤ)) (d t : ℝ) (j : ℤ) : ℝ := (gYs S d t).getD j.toNat 0
noncomputable def gPos (S : Finset (ℤ × ℤ)) (d t : ℝ) (v : GVert) : ℂ :=
  (gXPos S d t v.1 : ℂ) + (gYPos S d t v.2 : ℂ) * Complex.I
noncomputable def gIsIn (S : Finset (ℤ × ℤ)) (d t : ℝ) (i j : ℤ) : Bool :=
  decide (0 ≤ i ∧ i + 1 < (gNx S d t : ℤ) ∧ 0 ≤ j ∧ j + 1 < (gNy S d t : ℤ) ∧
    ∃ p ∈ S, (p.1 : ℝ) * d - t ≤ gXPos S d t i ∧ gXPos S d t (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t ∧
              (p.2 : ℝ) * d - t ≤ gYPos S d t j ∧ gYPos S d t (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t)
noncomputable def gCH (S : Finset (ℤ × ℤ)) (d t : ℝ) (i j : ℤ) : ℤ :=
  (if gIsIn S d t i j then 1 else 0) - (if gIsIn S d t i (j - 1) then 1 else 0)
noncomputable def gCV (S : Finset (ℤ × ℤ)) (d t : ℝ) (i j : ℤ) : ℤ :=
  (if gIsIn S d t (i - 1) j then 1 else 0) - (if gIsIn S d t i j then 1 else 0)
noncomputable def gCells (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset GVert :=
  Finset.Ico (0 : ℤ) (gNx S d t) ×ˢ Finset.Ico (0 : ℤ) (gNy S d t)
noncomputable def gEHp (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset DEdge :=
  ((gCells S d t).filter fun q => gCH S d t q.1 q.2 = 1).image fun q => (q, (q.1 + 1, q.2))
noncomputable def gEHn (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset DEdge :=
  ((gCells S d t).filter fun q => gCH S d t q.1 q.2 = -1).image fun q => ((q.1 + 1, q.2), q)
noncomputable def gEVp (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset DEdge :=
  ((gCells S d t).filter fun q => gCV S d t q.1 q.2 = 1).image fun q => (q, (q.1, q.2 + 1))
noncomputable def gEVn (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset DEdge :=
  ((gCells S d t).filter fun q => gCV S d t q.1 q.2 = -1).image fun q => ((q.1, q.2 + 1), q)
noncomputable def gEdges (S : Finset (ℤ × ℤ)) (d t : ℝ) : Finset DEdge :=
  gEHp S d t ∪ gEHn S d t ∪ gEVp S d t ∪ gEVn S d t

lemma grid_green_and_valid {S : Finset (ℤ × ℤ)} {d t : ℝ} (hd : 0 < d) (ht : t ∈ Ioo (0 : ℝ) (d / 2))
    (hSne : S.Nonempty)
    {F φ g : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F unitDisk) (hF_c : ContinuousOn F (closure unitDisk))
    (hF_rad : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧ ∀ z ∈ closure unitDisk, F z = G (‖z‖ ^ 2))
    (hF_zero : ∀ z : ℂ, ‖z‖ = 1 → F z = 0)
    (hφ : ContDiffOn ℝ 2 φ unitDisk)
    (hdxφ_c : ContinuousOn (dx φ) (closure unitDisk))
    (hdyφ_c : ContinuousOn (dy φ) (closure unitDisk))
    (hdxF_bd : ∃ M : ℝ, ∀ z ∈ unitDisk, ‖dx F z‖ ≤ M ∧ ‖dy F z‖ ≤ M)
    (hg_c : ContinuousOn g (closure unitDisk)) (hg_nn : ∀ z ∈ unitDisk, 0 ≤ g z)
    (hg_dom : ∀ z ∈ unitDisk,
      (∀ p ∈ S, ¬ ((p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
                    (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d)) →
      dx φ z ^ 2 + dy φ z ^ 2 ≤ g z) :
    let xPos := gXPos S d t; let yPos := gYPos S d t
    let nx := gNx S d t; let ny := gNy S d t
    let cH := gCH S d t; let cV := gCV S d t
    let cells := gCells S d t; let E := gEdges S d t
    let T : Set ℂ := {z : ℂ | ∃ p ∈ S,
      (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t}
    let Fe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then F z else 0
    let dxφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dx φ z else 0
    let dyφe : ℂ → ℝ := fun z => if ‖z‖ ≤ 1 then dy φ z else 0
    let ge_xy : ℝ → ℝ → ℝ := fun x y => if (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk then g ((x : ℂ) + (y : ℂ) * Complex.I) else 0
    let edgeInt : DEdge → ℝ := fun e =>
      if e.1.2 = e.2.2 ∧ e.1.1 < e.2.1 then
        ∫ x in Ioo (xPos e.1.1) (xPos e.2.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I)
      else if e.1.2 = e.2.2 ∧ e.2.1 < e.1.1 then
        -(∫ x in Ioo (xPos e.2.1) (xPos e.1.1), Fe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I) * dxφe ((x : ℂ) + (yPos e.1.2 : ℂ) * Complex.I))
      else if e.1.1 = e.2.1 ∧ e.1.2 < e.2.2 then
        ∫ y in Ioo (yPos e.1.2) (yPos e.2.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I)
      else if e.1.1 = e.2.1 ∧ e.2.2 < e.1.2 then
        -(∫ y in Ioo (yPos e.2.2) (yPos e.1.2), Fe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I) * dyφe ((xPos e.1.1 : ℂ) + (y : ℂ) * Complex.I))
      else 0
    (∀ v : GVert, (E.filter fun e => e.1 = v).card = (E.filter fun e => e.2 = v).card) ∧
    (∀ (w : DEdge → ℝ), ∑ e ∈ E, w e =
      (∑ q ∈ cells, (if cH q.1 q.2 = 1 then w (q, (q.1 + 1, q.2))
                     else if cH q.1 q.2 = -1 then w ((q.1 + 1, q.2), q) else 0)) +
      (∑ q ∈ cells, (if cV q.1 q.2 = 1 then w (q, (q.1, q.2 + 1))
                     else if cV q.1 q.2 = -1 then w ((q.1, q.2 + 1), q) else 0))) ∧
    (∀ a b y : ℝ, IntegrableOn (fun x => ge_xy x y) (Ioo a b) volume) ∧
    (∀ a b x : ℝ, IntegrableOn (fun y => ge_xy x y) (Ioo a b) volume) ∧
    (∀ a b y : ℝ, IntegrableOn (fun x => Real.sqrt (ge_xy x y)) (Ioo a b) volume) ∧
    (∀ a b x : ℝ, IntegrableOn (fun y => Real.sqrt (ge_xy x y)) (Ioo a b) volume) ∧
    (∀ e ∈ E, ∀ z : ℂ, z ∈ unitDisk →
      ((e.1.2 = e.2.2 ∧ z.im = yPos e.1.2 ∧ min (xPos e.1.1) (xPos e.2.1) < z.re ∧ z.re < max (xPos e.1.1) (xPos e.2.1)) ∨
       (e.1.1 = e.2.1 ∧ z.re = xPos e.1.1 ∧ min (yPos e.1.2) (yPos e.2.2) < z.im ∧ z.im < max (yPos e.1.2) (yPos e.2.2))) →
      dx φ z ^ 2 + dy φ z ^ 2 ≤ g z) ∧
    (∫ z in T ∩ unitDisk, (dx F z * dy φ z - dy F z * dx φ z) = ∑ e ∈ E, edgeInt e) ∧
    (∀ e ∈ E,
      0 ≤ e.1.1 ∧ e.1.1 < nx ∧ 0 ≤ e.1.2 ∧ e.1.2 < ny ∧
      0 ≤ e.2.1 ∧ e.2.1 < nx ∧ 0 ≤ e.2.2 ∧ e.2.2 < ny ∧
      ((e.1.2 = e.2.2 ∧ (e.2.1 = e.1.1 + 1 ∨ e.1.1 = e.2.1 + 1)) ∨
       (e.1.1 = e.2.1 ∧ (e.2.2 = e.1.2 + 1 ∨ e.1.2 = e.2.2 + 1)))) := by
  have _ := hd; have _ := hSne
  intro xPos yPos nx ny cH cV cells E T Fe dxφe dyφe ge_xy edgeInt
  let xSet : Finset ℝ := gXSet S d t
  let ySet : Finset ℝ := gYSet S d t
  let xs : List ℝ := gXs S d t
  let ys : List ℝ := gYs S d t
  let pos : GVert → ℂ := gPos S d t
  let isIn : ℤ → ℤ → Bool := gIsIn S d t
  let EHp : Finset DEdge := gEHp S d t
  let EHn : Finset DEdge := gEHn S d t
  let EVp : Finset DEdge := gEVp S d t
  let EVn : Finset DEdge := gEVn S d t
  have hxs_nd : xs.Nodup := xSet.sort_nodup _
  have hys_nd : ys.Nodup := ySet.sort_nodup _
  have hxs_s : xs.Pairwise (· ≤ ·) := xSet.pairwise_sort _
  have hys_s : ys.Pairwise (· ≤ ·) := ySet.pairwise_sort _
  have hxs_lt : xs.Pairwise (· < ·) :=
    hxs_s.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne) hxs_nd
  have hys_lt : ys.Pairwise (· < ·) :=
    hys_s.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne) hys_nd
  have hxs_mem : ∀ x : ℝ, x ∈ xs ↔ x ∈ xSet := fun x => xSet.mem_sort _
  have hys_mem : ∀ y : ℝ, y ∈ ys ↔ y ∈ ySet := fun y => ySet.mem_sort _
  have hisIn_iff : ∀ i j : ℤ, isIn i j = true ↔
      0 ≤ i ∧ i + 1 < (nx : ℤ) ∧ 0 ≤ j ∧ j + 1 < (ny : ℤ) ∧
      ∃ p ∈ S, (p.1 : ℝ) * d - t ≤ xPos i ∧ xPos (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t ∧
                (p.2 : ℝ) * d - t ≤ yPos j ∧ yPos (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t := fun i j => by
    simp [isIn, gIsIn, nx, ny, xPos, yPos]
  have hmono_x : ∀ i : ℤ, 0 ≤ i → i + 1 < (nx : ℤ) → xPos i < xPos (i + 1) := fun i hi0 hi1 => by
    have h1 : i.toNat < xs.length := by dsimp only [xs, nx, gNx] at hi1 ⊢; omega
    have h2 : (i + 1).toNat < xs.length := by dsimp only [xs, nx, gNx] at hi1 ⊢; omega
    have hlt : i.toNat < (i + 1).toNat := by omega
    have hpw := List.pairwise_iff_getElem.1 hxs_lt i.toNat (i + 1).toNat h1 h2 hlt
    change xs.getD i.toNat 0 < xs.getD (i + 1).toNat 0
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
  have hmono_y : ∀ j : ℤ, 0 ≤ j → j + 1 < (ny : ℤ) → yPos j < yPos (j + 1) := fun j hj0 hj1 => by
    have h1 : j.toNat < ys.length := by dsimp only [ys, ny, gNy] at hj1 ⊢; omega
    have h2 : (j + 1).toNat < ys.length := by dsimp only [ys, ny, gNy] at hj1 ⊢; omega
    have hlt : j.toNat < (j + 1).toNat := by omega
    have hpw := List.pairwise_iff_getElem.1 hys_lt j.toNat (j + 1).toNat h1 h2 hlt
    change ys.getD j.toNat 0 < ys.getD (j + 1).toNat 0
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
  let cH : ℤ → ℤ → ℤ := fun i j => (if isIn i j then 1 else 0) - (if isIn i (j - 1) then 1 else 0)
  let cV : ℤ → ℤ → ℤ := fun i j => (if isIn (i - 1) j then 1 else 0) - (if isIn i j then 1 else 0)
  set cells : Finset GVert := Finset.Ico (0 : ℤ) nx ×ˢ Finset.Ico (0 : ℤ) ny
  set EHp : Finset DEdge := (cells.filter fun q => cH q.1 q.2 = 1).image fun q => (q, (q.1 + 1, q.2))
  set EHn : Finset DEdge := (cells.filter fun q => cH q.1 q.2 = -1).image fun q => ((q.1 + 1, q.2), q)
  set EVp : Finset DEdge := (cells.filter fun q => cV q.1 q.2 = 1).image fun q => (q, (q.1, q.2 + 1))
  set EVn : Finset DEdge := (cells.filter fun q => cV q.1 q.2 = -1).image fun q => ((q.1, q.2 + 1), q)
  set E : Finset DEdge := EHp ∪ EHn ∪ EVp ∪ EVn
  have hcH_zero : ∀ i j : ℤ, (i, j) ∉ cells → cH i j = 0 := fun i j hnot => by
    have h1 : isIn i j = false := Bool.eq_false_iff.2 fun h => hnot (by
      have := (hisIn_iff i j).1 h; simp [cells]; exact ⟨⟨this.1, by omega⟩, ⟨this.2.2.1, by omega⟩⟩)
    have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun h => hnot (by
      have := (hisIn_iff i (j - 1)).1 h; simp [cells]; exact ⟨⟨this.1, by omega⟩, ⟨by omega, by omega⟩⟩)
    simp [cH, h1, h2]
  have hcV_zero : ∀ i j : ℤ, (i, j) ∉ cells → cV i j = 0 := fun i j hnot => by
    have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun h => hnot (by
      have := (hisIn_iff (i - 1) j).1 h; simp [cells]; exact ⟨⟨by omega, by omega⟩, ⟨this.2.2.1, by omega⟩⟩)
    have h2 : isIn i j = false := Bool.eq_false_iff.2 fun h => hnot (by
      have := (hisIn_iff i j).1 h; simp [cells]; exact ⟨⟨this.1, by omega⟩, ⟨this.2.2.1, by omega⟩⟩)
    simp [cV, h1, h2]
  -- Balance: outdeg(v) - indeg(v) = cH a b - cH (a-1) b + cV a b - cV a (b-1) = 0!
  have hd12 : Disjoint EHp EHn := Finset.disjoint_left.2 fun e h1 h2 => by
    simp only [EHp, EHn, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1; obtain ⟨q2, _, heq⟩ := h2
    have ha := congrArg (fun p : DEdge => p.1.1) heq; have hb := congrArg (fun p : DEdge => p.2.1) heq; dsimp only at ha hb; omega
  have hd13 : Disjoint EHp EVp := Finset.disjoint_left.2 fun e h1 h2 => by
    simp only [EHp, EVp, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1; obtain ⟨q2, _, heq⟩ := h2
    have ha := congrArg (fun p : DEdge => p.1.1) heq; have hb := congrArg (fun p : DEdge => p.2.1) heq; dsimp only at ha hb; omega
  have hd14 : Disjoint EHp EVn := Finset.disjoint_left.2 fun e h1 h2 => by
    simp only [EHp, EVn, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1; obtain ⟨q2, _, heq⟩ := h2
    have ha := congrArg (fun p : DEdge => p.1.1) heq; have hb := congrArg (fun p : DEdge => p.2.1) heq; dsimp only at ha hb; omega
  have hd23 : Disjoint EHn EVp := Finset.disjoint_left.2 fun e h1 h2 => by
    simp only [EHn, EVp, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1; obtain ⟨q2, _, heq⟩ := h2
    have ha := congrArg (fun p : DEdge => p.1.1) heq; have hb := congrArg (fun p : DEdge => p.2.1) heq; dsimp only at ha hb; omega
  have hd24 : Disjoint EHn EVn := Finset.disjoint_left.2 fun e h1 h2 => by
    simp only [EHn, EVn, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1; obtain ⟨q2, _, heq⟩ := h2
    have ha := congrArg (fun p : DEdge => p.1.1) heq; have hb := congrArg (fun p : DEdge => p.2.1) heq; dsimp only at ha hb; omega
  have hd34 : Disjoint EVp EVn := Finset.disjoint_left.2 fun e h1 h2 => by
    simp only [EVp, EVn, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1; obtain ⟨q2, _, heq⟩ := h2
    have ha := congrArg (fun p : DEdge => p.1.2) heq; have hb := congrArg (fun p : DEdge => p.2.2) heq; dsimp only at ha hb; omega
  have hbal : ∀ v : GVert, (E.filter fun e => e.1 = v).card = (E.filter fun e => e.2 = v).card := fun ⟨a, b⟩ => by
    have hcard_f : ∀ (p : DEdge → Prop) [DecidablePred p],
        (E.filter p).card = (EHp.filter p).card + (EHn.filter p).card + (EVp.filter p).card + (EVn.filter p).card := fun p _ => by
      simp only [E, Finset.filter_union]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hd14.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _), hd24.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩, hd34.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _), hd23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩),
          Finset.card_union_of_disjoint (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hcnt : ∀ (c : GVert → ℤ) (val : ℤ), val ≠ 0 → (∀ q, q ∉ cells → c q = 0) →
        ∀ (f : GVert → DEdge) (proj : DEdge → GVert) (q0 : GVert),
        (∀ q, proj (f q) = (a, b) ↔ q = q0) →
        ((((cells.filter fun q => c q = val).image f).filter fun e => proj e = (a, b)).card : ℤ) =
        if c q0 = val then 1 else 0 := fun c val hvnz hzero f proj q0 hiff => by
      by_cases hcv : c q0 = val
      · rw [ite_eq_left hcv]
        have hmem : q0 ∈ cells := by by_contra hm; exact hvnz (hcv.symm.trans (hzero q0 hm))
        have heq : ((cells.filter fun q => c q = val).image f).filter (fun e => proj e = (a, b)) = {f q0} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨⟨q, _, hfq⟩, h1⟩ => by rw [← hfq, (hiff q).1 (hfq ▸ h1)],
            fun he => by subst he; exact ⟨⟨q0, ⟨hmem, hcv⟩, rfl⟩, (hiff q0).2 rfl⟩⟩
        rw [heq]; simp
      · rw [ite_eq_right hcv]
        have heq : ((cells.filter fun q => c q = val).image f).filter (fun e => proj e = (a, b)) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          intro ⟨q, ⟨_, hq⟩, hfq⟩ h1; rw [(hiff q).1 (hfq ▸ h1)] at hq; exact hcv hq
        rw [heq]; simp
    have o1 := hcnt (fun q => cH q.1 q.2) 1 (by norm_num) (fun q h => hcH_zero q.1 q.2 h) (fun q => (q, (q.1 + 1, q.2))) Prod.fst (a, b) (by simp)
    have o2 := hcnt (fun q => cH q.1 q.2) (-1) (by norm_num) (fun q h => hcH_zero q.1 q.2 h) (fun q => ((q.1 + 1, q.2), q)) Prod.fst (a - 1, b) (fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; omega)
    have o3 := hcnt (fun q => cV q.1 q.2) 1 (by norm_num) (fun q h => hcV_zero q.1 q.2 h) (fun q => (q, (q.1, q.2 + 1))) Prod.fst (a, b) (by simp)
    have o4 := hcnt (fun q => cV q.1 q.2) (-1) (by norm_num) (fun q h => hcV_zero q.1 q.2 h) (fun q => ((q.1, q.2 + 1), q)) Prod.fst (a, b - 1) (fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; omega)
    have i1 := hcnt (fun q => cH q.1 q.2) 1 (by norm_num) (fun q h => hcH_zero q.1 q.2 h) (fun q => (q, (q.1 + 1, q.2))) Prod.snd (a - 1, b) (fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; omega)
    have i2 := hcnt (fun q => cH q.1 q.2) (-1) (by norm_num) (fun q h => hcH_zero q.1 q.2 h) (fun q => ((q.1 + 1, q.2), q)) Prod.snd (a, b) (by simp)
    have i3 := hcnt (fun q => cV q.1 q.2) 1 (by norm_num) (fun q h => hcV_zero q.1 q.2 h) (fun q => (q, (q.1, q.2 + 1))) Prod.snd (a, b - 1) (fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; omega)
    have i4 := hcnt (fun q => cV q.1 q.2) (-1) (by norm_num) (fun q h => hcV_zero q.1 q.2 h) (fun q => ((q.1, q.2 + 1), q)) Prod.snd (a, b) (by simp)
    have hc1 := hcard_f (fun e => e.1 = (a, b))
    have hc2 := hcard_f (fun e => e.2 = (a, b))
    have hcz : ((E.filter fun e => e.1 = (a, b)).card : ℤ) = ((E.filter fun e => e.2 = (a, b)).card : ℤ) := by
      have hc1' : ((E.filter fun e => e.1 = (a, b)).card : ℤ) =
          (EHp.filter (fun e => e.1 = (a, b))).card + (EHn.filter (fun e => e.1 = (a, b))).card +
          (EVp.filter (fun e => e.1 = (a, b))).card + (EVn.filter (fun e => e.1 = (a, b))).card := by exact_mod_cast hc1
      have hc2' : ((E.filter fun e => e.2 = (a, b)).card : ℤ) =
          (EHp.filter (fun e => e.2 = (a, b))).card + (EHn.filter (fun e => e.2 = (a, b))).card +
          (EVp.filter (fun e => e.2 = (a, b))).card + (EVn.filter (fun e => e.2 = (a, b))).card := by exact_mod_cast hc2
      rw [hc1', hc2']
      dsimp only [EHp, EHn, EVp, EVn, gEHp, gEHn, gEVp, gEVn]
      rw [o1, o2, o3, o4, i1, i2, i3, i4]
      dsimp only [cH, cV, gCH, gCV]
      have hbool : ∀ b1 b2 b3 b4 : Bool,
          (((if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = 1 then (1 : ℤ) else 0) +
            (if ((if b3 then (1 : ℤ) else 0) - (if b4 then 1 else 0)) = -1 then 1 else 0)) +
           (if ((if b3 then (1 : ℤ) else 0) - (if b1 then 1 else 0)) = 1 then 1 else 0)) +
          (if ((if b4 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = -1 then 1 else 0) =
          (((if ((if b3 then (1 : ℤ) else 0) - (if b4 then 1 else 0)) = 1 then (1 : ℤ) else 0) +
            (if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = -1 then 1 else 0)) +
           (if ((if b4 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = 1 then 1 else 0)) +
          (if ((if b3 then (1 : ℤ) else 0) - (if b1 then 1 else 0)) = -1 then 1 else 0) := by decide
      exact hbool (isIn a b) (isIn a (b - 1)) (isIn (a - 1) b) (isIn (a - 1) (b - 1))
    exact_mod_cast hcz
  have hE_sum : ∀ (w : DEdge → ℝ), ∑ e ∈ E, w e =
      (∑ q ∈ cells, (if cH q.1 q.2 = 1 then w (q, (q.1 + 1, q.2))
                     else if cH q.1 q.2 = -1 then w ((q.1 + 1, q.2), q) else 0)) +
      (∑ q ∈ cells, (if cV q.1 q.2 = 1 then w (q, (q.1, q.2 + 1))
                     else if cV q.1 q.2 = -1 then w ((q.1, q.2 + 1), q) else 0)) := fun w => by
    have hu : ∑ e ∈ E, w e = (∑ e ∈ EHp, w e) + (∑ e ∈ EHn, w e) + (∑ e ∈ EVp, w e) + (∑ e ∈ EVn, w e) := by
      simp only [E]
      rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hd14, hd24⟩, hd34⟩),
          Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd13, hd23⟩),
          Finset.sum_union hd12]
    change (∑ e ∈ E, w e) = _
    rw [hu]
    dsimp only [EHp, EHn, EVp, EVn, gEHp, gEHn, gEVp, gEVn]
    rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h),
        Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h),
        Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h),
        Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h),
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => by
        by_cases h1 : cH q.1 q.2 = 1
        · simp [h1]
        · by_cases h2 : cH q.1 q.2 = -1 <;> simp [h1, h2]
    · refine Finset.sum_congr rfl fun q _ => by
        by_cases h1 : cV q.1 q.2 = 1
        · simp [h1]
        · by_cases h2 : cV q.1 q.2 = -1 <;> simp [h1, h2]
  -- Helper: integrability of Fe, dxφe, dyφe, ge_xy, sqrt ge_xy on any bounded interval
  have hcont_x := cont_ext_ball (by norm_num : (0 : ℝ) < 1) (hF_c.mono (by rw [unitDisk_closure])) (hdxφ_c.mono (by rw [unitDisk_closure])) hF_zero
  have hcont_y := cont_ext_ball (by norm_num : (0 : ℝ) < 1) (hF_c.mono (by rw [unitDisk_closure])) (hdyφ_c.mono (by rw [unitDisk_closure])) hF_zero
  obtain ⟨Mg, hMg⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hg_c
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg 0 (subset_closure (by simp [unitDisk])))
  have hge_nn : ∀ x y : ℝ, 0 ≤ ge_xy x y := fun x y => by dsimp only [ge_xy]; split_ifs with h; exact hg_nn _ h; exact le_rfl
  have hge_hi : ∀ a b y : ℝ, IntegrableOn (fun x => ge_xy x y) (Ioo a b) volume := fun a b y => by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hc_e : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
    have hop : IsOpen {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := unitDisk_isOpen.preimage hc_e
    refine (integrable_const Mg).mono' ?_ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hge_nn x y)]; dsimp only [ge_xy]; split_ifs with h
      · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg _ (subset_closure h))
      · exact hMg0)
    have hcm : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) {x | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} :=
      hg_c.comp hc_e.continuousOn fun _ hx => subset_closure hx
    have hle_m : (volume.restrict (Ioo a b)).restrict {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} ≤
        volume.restrict {x : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := by
      rw [Measure.restrict_restrict hop.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
    exact ((aestronglyMeasurable_indicator_iff hop.measurableSet).2
      ((hcm.aestronglyMeasurable hop.measurableSet).mono_measure hle_m)).congr
      (Eventually.of_forall fun x => by dsimp only [ge_xy]; by_cases hx : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk <;> simp [hx])
  have hge_vi : ∀ a b x : ℝ, IntegrableOn (fun y => ge_xy x y) (Ioo a b) volume := fun a b x => by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hc_e : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hop : IsOpen {y : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := unitDisk_isOpen.preimage hc_e
    refine (integrable_const Mg).mono' ?_ (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hge_nn x y)]; dsimp only [ge_xy]; split_ifs with h
      · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg _ (subset_closure h))
      · exact hMg0)
    have hcm : ContinuousOn (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) {y | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} :=
      hg_c.comp hc_e.continuousOn fun _ hy => subset_closure hy
    have hle_m : (volume.restrict (Ioo a b)).restrict {y : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} ≤
        volume.restrict {y : ℝ | (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk} := by
      rw [Measure.restrict_restrict hop.measurableSet]; exact Measure.restrict_mono inter_subset_left le_rfl
    exact ((aestronglyMeasurable_indicator_iff hop.measurableSet).2
      ((hcm.aestronglyMeasurable hop.measurableSet).mono_measure hle_m)).congr
      (Eventually.of_forall fun y => by dsimp only [ge_xy]; by_cases hy : (x : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk <;> simp [hy])
  have hsq_hi : ∀ a b y : ℝ, IntegrableOn (fun x => Real.sqrt (ge_xy x y)) (Ioo a b) volume := fun a b y => by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (Real.sqrt Mg)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hge_hi a b y).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; dsimp only [ge_xy]; split_ifs with h
        · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg _ (subset_closure h))
        · exact hMg0)
  have hsq_vi : ∀ a b x : ℝ, IntegrableOn (fun y => Real.sqrt (ge_xy x y)) (Ioo a b) volume := fun a b x => by
    have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (Real.sqrt Mg)).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hge_vi a b x).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_; dsimp only [ge_xy]; split_ifs with h
        · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg _ (subset_closure h))
        · exact hMg0)
  -- Key fact: every point on any edge e ∈ E that lies in unitDisk avoids every unexpanded cell Q(p)!
  have hdom_edge : ∀ e ∈ E, ∀ z : ℂ, z ∈ unitDisk →
      ((e.1.2 = e.2.2 ∧ z.im = yPos e.1.2 ∧ min (xPos e.1.1) (xPos e.2.1) < z.re ∧ z.re < max (xPos e.1.1) (xPos e.2.1)) ∨
       (e.1.1 = e.2.1 ∧ z.re = xPos e.1.1 ∧ min (yPos e.1.2) (yPos e.2.2) < z.im ∧ z.im < max (yPos e.1.2) (yPos e.2.2))) →
      dx φ z ^ 2 + dy φ z ^ 2 ≤ g z := fun e he z hz hpos => by
    refine hg_dom z hz fun p hp hcell => ?_
    have hxlo : (p.1 : ℝ) * d - t ∈ xSet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
    have hxhi : ((p.1 : ℝ) + 1) * d + t ∈ xSet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
    have hylo : (p.2 : ℝ) * d - t ∈ ySet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
    have hyhi : ((p.2 : ℝ) + 1) * d + t ∈ ySet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
    have hfind_x : ∀ r : ℝ, r ∈ xSet → ∃ i : ℤ, 0 ≤ i ∧ i < nx ∧ xPos i = r := fun r hr => by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.1 ((hxs_mem r).2 hr)
      exact ⟨k, by omega, by exact_mod_cast hk, by change xs.getD k 0 = r; rw [List.getD_eq_getElem _ _ hk, heq]⟩
    have hfind_y : ∀ r : ℝ, r ∈ ySet → ∃ j : ℤ, 0 ≤ j ∧ j < ny ∧ yPos j = r := fun r hr => by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.1 ((hys_mem r).2 hr)
      exact ⟨k, by omega, by exact_mod_cast hk, by change ys.getD k 0 = r; rw [List.getD_eq_getElem _ _ hk, heq]⟩
    have hx_strict : (p.1 : ℝ) * d - t < z.re ∧ z.re < ((p.1 : ℝ) + 1) * d + t := ⟨by linarith [ht.1, hcell.1], by linarith [ht.1, hcell.2.1]⟩
    have hy_strict : (p.2 : ℝ) * d - t < z.im ∧ z.im < ((p.2 : ℝ) + 1) * d + t := ⟨by linarith [ht.1, hcell.2.2.1], by linarith [ht.1, hcell.2.2.2]⟩
    have hcell_in : ∀ i j : ℤ, 0 ≤ i → i + 1 < nx → 0 ≤ j → j + 1 < ny →
        (p.1 : ℝ) * d - t ≤ xPos i → xPos (i + 1) ≤ ((p.1 : ℝ) + 1) * d + t →
        (p.2 : ℝ) * d - t ≤ yPos j → yPos (j + 1) ≤ ((p.2 : ℝ) + 1) * d + t → isIn i j = true :=
      fun i j h1 h2 h3 h4 h5 h6 h7 h8 => (hisIn_iff i j).2 ⟨h1, h2, h3, h4, p, hp, h5, h6, h7, h8⟩
    have hnx_eq : nx = xs.length := rfl
    have hny_eq : ny = ys.length := rfl
    have hpos_le_x : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < nx → xPos a ≤ xPos b := fun a b ha hab hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 : a.toNat < xs.length := by omega
        have h2 : b.toNat < xs.length := by omega
        have hpw := (List.pairwise_iff_getElem.1 hxs_lt a.toNat b.toNat h1 h2 (by omega)).le
        change xs.getD a.toNat 0 ≤ xs.getD b.toNat 0
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
    have hpos_le_y : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < ny → yPos a ≤ yPos b := fun a b ha hab hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have h1 : a.toNat < ys.length := by omega
        have h2 : b.toNat < ys.length := by omega
        have hpw := (List.pairwise_iff_getElem.1 hys_lt a.toNat b.toNat h1 h2 (by omega)).le
        change ys.getD a.toNat 0 ≤ ys.getD b.toNat 0
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]; exact hpw
    have hhe_cases : e ∈ EHp ∨ e ∈ EHn ∨ e ∈ EVp ∨ e ∈ EVn := by
      have he' : e ∈ EHp ∪ EHn ∪ EVp ∪ EVn := he
      simp only [Finset.mem_union] at he'
      rcases he' with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨ia, hia0, hia1, hia⟩ := hfind_x _ hxlo
    obtain ⟨ib, hib0, hib1, hib⟩ := hfind_x _ hxhi
    obtain ⟨ja, hja0, hja1, hja⟩ := hfind_y _ hylo
    obtain ⟨jb, hjb0, hjb1, hjb⟩ := hfind_y _ hyhi
    rcases hhe_cases with h | h | h | h
    · simp only [EHp, Finset.mem_image, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_Ico] at h
      obtain ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩ := h
      rcases hpos with ⟨_, hy_eq, hx1, hx2⟩ | ⟨hbad, _⟩
      · have hi1' : i + 1 < nx := by
          by_contra hg
          have h1 : isIn i j = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff i j).1 ht).2.1
          have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff i (j - 1)).1 ht).2.1
          dsimp only [cH] at hc; rw [h1, h2] at hc; norm_num at hc
        dsimp only at hy_eq hx1 hx2
        rw [min_eq_left (hmono_x i hi0 hi1').le] at hx1
        rw [max_eq_right (hmono_x i hi0 hi1').le] at hx2
        have hjb_gt : j < jb := by by_contra hle; push Not at hle; have := hpos_le_y jb j hjb0 hle hj1; linarith [hjb, hy_eq, hy_strict.2]
        have hja_lt : ja < j := by by_contra hle; push Not at hle; have := hpos_le_y j ja hj0 hle hja1; linarith [hja, hy_eq, hy_strict.1]
        have hia_le : ia ≤ i := by by_contra hgt; push Not at hgt; have := hpos_le_x (i + 1) ia (by omega) (by omega) hia1; linarith [hia, hx2, hx_strict.1]
        have hib_ge : i + 1 ≤ ib := by by_contra hgt; push Not at hgt; have := hpos_le_x ib i hib0 (by omega) hi1; linarith [hib, hx1, hx_strict.2]
        have hm1 : isIn i (j - 1) = true := hcell_in i (j - 1) hi0 hi1' (by omega) (by omega)
          (hia ▸ hpos_le_x ia i hia0 hia_le hi1) (hib ▸ hpos_le_x (i + 1) ib (by omega) hib_ge hib1)
          (hja ▸ hpos_le_y ja (j - 1) hja0 (by omega) (by omega)) (by rw [show j - 1 + 1 = j by omega]; exact hjb ▸ hpos_le_y j jb hj0 hjb_gt.le hjb1)
        dsimp only [cH] at hc; rw [hm1, ite_eq_left rfl] at hc; split_ifs at hc <;> norm_num at hc
      · dsimp only at hbad; omega
    · simp only [EHn, Finset.mem_image, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_Ico] at h
      obtain ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩ := h
      rcases hpos with ⟨_, hy_eq, hx1, hx2⟩ | ⟨hbad, _⟩
      · have hi1' : i + 1 < nx := by
          by_contra hg
          have h1 : isIn i j = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff i j).1 ht).2.1
          have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff i (j - 1)).1 ht).2.1
          dsimp only [cH] at hc; rw [h1, h2] at hc; norm_num at hc
        dsimp only at hy_eq hx1 hx2
        rw [min_eq_right (hmono_x i hi0 hi1').le] at hx1
        rw [max_eq_left (hmono_x i hi0 hi1').le] at hx2
        have hjb_gt : j < jb := by by_contra hle; push Not at hle; have := hpos_le_y jb j hjb0 hle hj1; linarith [hjb, hy_eq, hy_strict.2]
        have hja_lt : ja < j := by by_contra hle; push Not at hle; have := hpos_le_y j ja hj0 hle hja1; linarith [hja, hy_eq, hy_strict.1]
        have hia_le : ia ≤ i := by by_contra hgt; push Not at hgt; have := hpos_le_x (i + 1) ia (by omega) (by omega) hia1; linarith [hia, hx2, hx_strict.1]
        have hib_ge : i + 1 ≤ ib := by by_contra hgt; push Not at hgt; have := hpos_le_x ib i hib0 (by omega) hi1; linarith [hib, hx1, hx_strict.2]
        have hm1 : isIn i j = true := hcell_in i j hi0 hi1' hj0 (by omega)
          (hia ▸ hpos_le_x ia i hia0 hia_le hi1) (hib ▸ hpos_le_x (i + 1) ib (by omega) hib_ge hib1)
          (hja ▸ hpos_le_y ja j hja0 hja_lt.le hj1) (hjb ▸ hpos_le_y (j + 1) jb (by omega) (by omega) hjb1)
        dsimp only [cH] at hc; rw [hm1, ite_eq_left rfl] at hc; split_ifs at hc <;> norm_num at hc
      · dsimp only at hbad; omega
    · simp only [EVp, Finset.mem_image, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_Ico] at h
      obtain ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩ := h
      rcases hpos with ⟨hbad, _⟩ | ⟨_, hx_eq, hy1, hy2⟩
      · dsimp only at hbad; omega
      · have hj1' : j + 1 < ny := by
          by_contra hg
          have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff (i - 1) j).1 ht).2.2.2.1
          have h2 : isIn i j = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff i j).1 ht).2.2.2.1
          dsimp only [cV] at hc; rw [h1, h2] at hc; norm_num at hc
        dsimp only at hx_eq hy1 hy2
        rw [min_eq_left (hmono_y j hj0 hj1').le] at hy1
        rw [max_eq_right (hmono_y j hj0 hj1').le] at hy2
        have hib_gt : i < ib := by by_contra hle; push Not at hle; have := hpos_le_x ib i hib0 hle hi1; linarith [hib, hx_eq, hx_strict.2]
        have hia_lt : ia < i := by by_contra hle; push Not at hle; have := hpos_le_x i ia hi0 hle hia1; linarith [hia, hx_eq, hx_strict.1]
        have hja_le : ja ≤ j := by by_contra hgt; push Not at hgt; have := hpos_le_y (j + 1) ja (by omega) (by omega) hja1; linarith [hja, hy2, hy_strict.1]
        have hjb_ge : j + 1 ≤ jb := by by_contra hgt; push Not at hgt; have := hpos_le_y jb j hjb0 (by omega) hj1; linarith [hjb, hy1, hy_strict.2]
        have hm1 : isIn i j = true := hcell_in i j hi0 (by omega) hj0 hj1'
          (hia ▸ hpos_le_x ia i hia0 hia_lt.le hi1) (hib ▸ hpos_le_x (i + 1) ib (by omega) (by omega) hib1)
          (hja ▸ hpos_le_y ja j hja0 hja_le hj1) (hjb ▸ hpos_le_y (j + 1) jb (by omega) hjb_ge hjb1)
        dsimp only [cV] at hc; rw [hm1, ite_eq_left rfl] at hc; split_ifs at hc <;> norm_num at hc
    · simp only [EVn, Finset.mem_image, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_Ico] at h
      obtain ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩ := h
      rcases hpos with ⟨hbad, _⟩ | ⟨_, hx_eq, hy1, hy2⟩
      · dsimp only at hbad; omega
      · have hj1' : j + 1 < ny := by
          by_contra hg
          have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff (i - 1) j).1 ht).2.2.2.1
          have h2 : isIn i j = false := Bool.eq_false_iff.2 fun ht => hg ((hisIn_iff i j).1 ht).2.2.2.1
          dsimp only [cV] at hc; rw [h1, h2] at hc; norm_num at hc
        dsimp only at hx_eq hy1 hy2
        rw [min_eq_right (hmono_y j hj0 hj1').le] at hy1
        rw [max_eq_left (hmono_y j hj0 hj1').le] at hy2
        have hib_gt : i < ib := by by_contra hle; push Not at hle; have := hpos_le_x ib i hib0 hle hi1; linarith [hib, hx_eq, hx_strict.2]
        have hia_lt : ia < i := by by_contra hle; push Not at hle; have := hpos_le_x i ia hi0 hle hia1; linarith [hia, hx_eq, hx_strict.1]
        have hja_le : ja ≤ j := by by_contra hgt; push Not at hgt; have := hpos_le_y (j + 1) ja (by omega) (by omega) hja1; linarith [hja, hy2, hy_strict.1]
        have hjb_ge : j + 1 ≤ jb := by by_contra hgt; push Not at hgt; have := hpos_le_y jb j hjb0 (by omega) hj1; linarith [hjb, hy1, hy_strict.2]
        have hm1 : isIn (i - 1) j = true := hcell_in (i - 1) j (by omega) (by omega) hj0 hj1'
          (hia ▸ hpos_le_x ia (i - 1) hia0 (by omega) (by omega)) (by rw [show i - 1 + 1 = i by omega]; exact hib ▸ hpos_le_x i ib hi0 hib_gt.le hib1)
          (hja ▸ hpos_le_y ja j hja0 hja_le hj1) (hjb ▸ hpos_le_y (j + 1) jb (by omega) hjb_ge hjb1)
        dsimp only [cV] at hc; rw [hm1, ite_eq_left rfl] at hc; split_ifs at hc <;> norm_num at hc
  -- Sum of Green's identity over all active cells equals ∑_{e ∈ E} edgeInt e!
  have hgreen_eq : ∫ z in T ∩ unitDisk, (dx F z * dy φ z - dy F z * dx φ z) = ∑ e ∈ E, edgeInt e := by
    have hvp := Complex.volume_preserving_equiv_real_prod.symm
    set f_int : ℝ × ℝ → ℝ := fun z =>
      if (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk then
        dx F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dy φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) -
        dy F ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * dx φ ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
      else 0
    set active : Finset GVert := cells.filter fun q => isIn q.1 q.2 = true
    set R_of : GVert → Set (ℝ × ℝ) := fun q => Ioo (xPos q.1) (xPos (q.1 + 1)) ×ˢ Ioo (yPos q.2) (yPos (q.2 + 1))
    have hnx_eq : nx = xs.length := rfl
    have hny_eq : ny = ys.length := rfl
    have hdisj : Set.Pairwise (↑active : Set GVert) fun q1 q2 => Disjoint (R_of q1) (R_of q2) := by
      intro q1 hq1 q2 hq2 hne
      refine Set.disjoint_left.2 fun p hp1 hp2 => hne ?_
      have hx_eq : q1.1 = q2.1 := by
        by_contra hxne
        have h1 : 0 ≤ q1.1 ∧ q1.1 + 1 < nx := by
          have := (hisIn_iff q1.1 q1.2).1 (Finset.mem_filter.1 hq1).2; exact ⟨this.1, this.2.1⟩
        have h2 : 0 ≤ q2.1 ∧ q2.1 + 1 < nx := by
          have := (hisIn_iff q2.1 q2.2).1 (Finset.mem_filter.1 hq2).2; exact ⟨this.1, this.2.1⟩
        rcases lt_or_gt_of_ne hxne with h | h
        · have hle : xPos (q1.1 + 1) ≤ xPos q2.1 := by
            rcases eq_or_lt_of_le (show q1.1 + 1 ≤ q2.1 by omega) with he | hlt
            · rw [he]
            · have ha : (q1.1 + 1).toNat < xs.length := by omega
              have hb : q2.1.toNat < xs.length := by omega
              have hpw := (List.pairwise_iff_getElem.1 hxs_lt (q1.1 + 1).toNat q2.1.toNat ha hb (by omega)).le
              change xs.getD (q1.1 + 1).toNat 0 ≤ xs.getD q2.1.toNat 0
              rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]; exact hpw
          linarith [hp1.1.2, hp2.1.1]
        · have hle : xPos (q2.1 + 1) ≤ xPos q1.1 := by
            rcases eq_or_lt_of_le (show q2.1 + 1 ≤ q1.1 by omega) with he | hlt
            · rw [he]
            · have ha : (q2.1 + 1).toNat < xs.length := by omega
              have hb : q1.1.toNat < xs.length := by omega
              have hpw := (List.pairwise_iff_getElem.1 hxs_lt (q2.1 + 1).toNat q1.1.toNat ha hb (by omega)).le
              change xs.getD (q2.1 + 1).toNat 0 ≤ xs.getD q1.1.toNat 0
              rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]; exact hpw
          linarith [hp2.1.2, hp1.1.1]
      have hy_eq : q1.2 = q2.2 := by
        by_contra hyne
        have h1 : 0 ≤ q1.2 ∧ q1.2 + 1 < ny := by
          have := (hisIn_iff q1.1 q1.2).1 (Finset.mem_filter.1 hq1).2; exact ⟨this.2.2.1, this.2.2.2.1⟩
        have h2 : 0 ≤ q2.2 ∧ q2.2 + 1 < ny := by
          have := (hisIn_iff q2.1 q2.2).1 (Finset.mem_filter.1 hq2).2; exact ⟨this.2.2.1, this.2.2.2.1⟩
        rcases lt_or_gt_of_ne hyne with h | h
        · have hle : yPos (q1.2 + 1) ≤ yPos q2.2 := by
            rcases eq_or_lt_of_le (show q1.2 + 1 ≤ q2.2 by omega) with he | hlt
            · rw [he]
            · have ha : (q1.2 + 1).toNat < ys.length := by omega
              have hb : q2.2.toNat < ys.length := by omega
              have hpw := (List.pairwise_iff_getElem.1 hys_lt (q1.2 + 1).toNat q2.2.toNat ha hb (by omega)).le
              change ys.getD (q1.2 + 1).toNat 0 ≤ ys.getD q2.2.toNat 0
              rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]; exact hpw
          linarith [hp1.2.2, hp2.2.1]
        · have hle : yPos (q2.2 + 1) ≤ yPos q1.2 := by
            rcases eq_or_lt_of_le (show q2.2 + 1 ≤ q1.2 by omega) with he | hlt
            · rw [he]
            · have ha : (q2.2 + 1).toNat < ys.length := by omega
              have hb : q1.2.toNat < ys.length := by omega
              have hpw := (List.pairwise_iff_getElem.1 hys_lt (q2.2 + 1).toNat q1.2.toNat ha hb (by omega)).le
              change ys.getD (q2.2 + 1).toNat 0 ≤ ys.getD q1.2.toNat 0
              rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]; exact hpw
          linarith [hp2.2.2, hp1.2.1]
      exact Prod.ext hx_eq hy_eq
    -- Bound integrand on unitDisk
    obtain ⟨MF, hMF⟩ := hdxF_bd
    obtain ⟨Mdx, hMdx⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hdxφ_c
    obtain ⟨Mdy, hMdy⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hdyφ_c
    have hi_R : ∀ q ∈ active, IntegrableOn f_int (R_of q) volume := fun q _ => by
      have hfin : IsFiniteMeasure (volume.restrict (R_of q)) :=
        ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
      have hc_emb : Continuous (fun z : ℝ × ℝ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have hopen : IsOpen {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk} := unitDisk_isOpen.preimage hc_emb
      have hMF0 : 0 ≤ MF := le_trans (norm_nonneg _) (hMF 0 (mem_ball_self (by norm_num))).1
      have hMdx0 : 0 ≤ Mdx := le_trans (norm_nonneg _) (hMdx 0 (subset_closure (by simp [unitDisk])))
      have hMdy0 : 0 ≤ Mdy := le_trans (norm_nonneg _) (hMdy 0 (subset_closure (by simp [unitDisk])))
      refine (integrable_const (MF * Mdy + MF * Mdx)).mono' ?_ (Eventually.of_forall fun z => by
        dsimp only [f_int]; by_cases hz : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk
        · rw [ite_eq_left hz]
          exact (norm_sub_le _ _).trans (by
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul (hMF _ hz).1 (hMdy _ (subset_closure hz)) (norm_nonneg _) hMF0)
              (mul_le_mul (hMF _ hz).2 (hMdx _ (subset_closure hz)) (norm_nonneg _) hMF0))
        · rw [ite_eq_right hz, norm_zero]; positivity)
      have hdxF_c : ContinuousOn (dx F) unitDisk := fun w hw => by
        have hcd := hF.contDiffAt (unitDisk_isOpen.mem_nhds hw)
        have hev : dx F =ᶠ[𝓝 w] fun u => (fderiv ℝ F u) 1 :=
          Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu => by
            change ContDiffAt ℝ 1 F u at hu
            exact dx_eq_fderiv (hu.differentiableAt (by norm_num))
        exact (((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
      have hdyF_c : ContinuousOn (dy F) unitDisk := fun w hw => by
        have hcd := hF.contDiffAt (unitDisk_isOpen.mem_nhds hw)
        have hev : dy F =ᶠ[𝓝 w] fun u => (fderiv ℝ F u) Complex.I :=
          Filter.eventually_of_mem (hcd.eventually (by norm_num)) fun u hu => by
            change ContDiffAt ℝ 1 F u at hu
            exact dy_eq_fderiv (hu.differentiableAt (by norm_num))
        exact (((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const).congr hev.symm).continuousWithinAt
      have hcm := ((hdxF_c.mul (hdyφ_c.mono subset_closure)).sub (hdyF_c.mul (hdxφ_c.mono subset_closure))).comp
        (s := {z : ℝ × ℝ | (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk}) hc_emb.continuousOn fun _ hz => hz
      have hms : AEStronglyMeasurable f_int volume :=
        ((aestronglyMeasurable_indicator_iff hopen.measurableSet).2 (hcm.aestronglyMeasurable hopen.measurableSet)).congr
          (Eventually.of_forall fun z => by dsimp only [f_int]; by_cases hz : (z.1 : ℂ) + (z.2 : ℂ) * Complex.I ∈ unitDisk <;> simp [hz])
      exact hms.mono_measure Measure.restrict_le_self
    have hae_eq : (Complex.measurableEquivRealProd.symm ⁻¹' T : Set (ℝ × ℝ)) =ᵐ[volume]
        ⋃ q ∈ active, R_of q := by
      -- Symmetric difference is contained in the finite union of grid lines x ∈ xSet or y ∈ ySet (measure 0!)
      have hnull_lines : volume ({p : ℝ × ℝ | p.1 ∈ xSet} ∪ {p : ℝ × ℝ | p.2 ∈ ySet}) = 0 := by
        have hnx0 : volume {p : ℝ × ℝ | p.1 ∈ xSet} = 0 := by
          refine measure_mono_null (fun p hp => hp) ?_
          have : {p : ℝ × ℝ | p.1 ∈ xSet} = ⋃ x ∈ xSet, ({x} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext p; simp
          rw [this]
          exact measure_biUnion_null_iff xSet.countable_toSet |>.2 fun x _ => by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
        have hny0 : volume {p : ℝ × ℝ | p.2 ∈ ySet} = 0 := by
          have : {p : ℝ × ℝ | p.2 ∈ ySet} = ⋃ y ∈ ySet, (univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by ext p; simp
          rw [this]
          exact measure_biUnion_null_iff ySet.countable_toSet |>.2 fun y _ => by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
        exact measure_union_null hnx0 hny0
      have hdiff_sub : ∀ p : ℝ × ℝ, p.1 ∉ xSet → p.2 ∉ ySet →
          (p ∈ Complex.measurableEquivRealProd.symm ⁻¹' T ↔ p ∈ ⋃ q ∈ active, R_of q) := by
        intro ⟨px, py⟩ hpx hpy
        simp only [mem_preimage, mem_iUnion, active, Finset.mem_filter, cells, Finset.mem_product,
          Finset.mem_Ico, R_of, mem_prod, mem_Ioo, T]
        constructor
        · intro ⟨p, hp, h1, h2, h3, h4⟩
          have hfind_x : ∀ r : ℝ, r ∈ xSet → ∃ i : ℤ, 0 ≤ i ∧ i < nx ∧ xPos i = r := fun r hr => by
            obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.1 ((hxs_mem r).2 hr)
            exact ⟨k, by omega, by exact_mod_cast hk, by change xs.getD k 0 = r; rw [List.getD_eq_getElem _ _ hk, heq]⟩
          have hfind_y : ∀ r : ℝ, r ∈ ySet → ∃ j : ℤ, 0 ≤ j ∧ j < ny ∧ yPos j = r := fun r hr => by
            obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.1 ((hys_mem r).2 hr)
            exact ⟨k, by omega, by exact_mod_cast hk, by change ys.getD k 0 = r; rw [List.getD_eq_getElem _ _ hk, heq]⟩
          have hxlo : (p.1 : ℝ) * d - t ∈ xSet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
          have hxhi : ((p.1 : ℝ) + 1) * d + t ∈ xSet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
          have hylo : (p.2 : ℝ) * d - t ∈ ySet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
          have hyhi : ((p.2 : ℝ) + 1) * d + t ∈ ySet := Finset.mem_biUnion.2 ⟨p, hp, by simp⟩
          obtain ⟨ia, hia0, hia1, hia⟩ := hfind_x _ hxlo
          obtain ⟨ib, hib0, hib1, hib⟩ := hfind_x _ hxhi
          obtain ⟨ja, hja0, hja1, hja⟩ := hfind_y _ hylo
          obtain ⟨jb, hjb0, hjb1, hjb⟩ := hfind_y _ hyhi
          have hx_str : (p.1 : ℝ) * d - t < px ∧ px < ((p.1 : ℝ) + 1) * d + t :=
            ⟨lt_of_le_of_ne h1 (fun he => hpx (he ▸ hxlo)), lt_of_le_of_ne h2 (fun he => hpx (he ▸ hxhi))⟩
          have hy_str : (p.2 : ℝ) * d - t < py ∧ py < ((p.2 : ℝ) + 1) * d + t :=
            ⟨lt_of_le_of_ne h3 (fun he => hpy (he ▸ hylo)), lt_of_le_of_ne h4 (fun he => hpy (he ▸ hyhi))⟩
          have hbr_x : ∀ (k : ℤ), ia ≤ k → k < ib → xPos k < px →
              ∃ i : ℤ, ia ≤ i ∧ i + 1 ≤ ib ∧ xPos i < px ∧ px < xPos (i + 1) := by
            intro k hka hkb hxk
            induction hdiff : (ib - k).toNat generalizing k with
            | zero => omega
            | succ m ih =>
              by_cases hlt : px < xPos (k + 1)
              · exact ⟨k, hka, by omega, hxk, hlt⟩
              · have hne : xPos (k + 1) ≠ px := fun he => hpx ((hxs_mem _).1 (by
                  have hk1 : (k + 1).toNat < xs.length := by omega
                  rw [← he]; change xs.getD (k + 1).toNat 0 ∈ xs; rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem hk1))
                exact ih (k + 1) (by omega) (lt_of_le_of_ne (by omega) fun heq => hlt (by rw [heq, hib]; exact hx_str.2))
                  (lt_of_le_of_ne (not_lt.1 hlt) hne) (by omega)
          have hbr_y : ∀ (k : ℤ), ja ≤ k → k < jb → yPos k < py →
              ∃ j : ℤ, ja ≤ j ∧ j + 1 ≤ jb ∧ yPos j < py ∧ py < yPos (j + 1) := by
            intro k hka hkb hyk
            induction hdiff : (jb - k).toNat generalizing k with
            | zero => omega
            | succ m ih =>
              by_cases hlt : py < yPos (k + 1)
              · exact ⟨k, hka, by omega, hyk, hlt⟩
              · have hne : yPos (k + 1) ≠ py := fun he => hpy ((hys_mem _).1 (by
                  have hk1 : (k + 1).toNat < ys.length := by omega
                  rw [← he]; change ys.getD (k + 1).toNat 0 ∈ ys; rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem hk1))
                exact ih (k + 1) (by omega) (lt_of_le_of_ne (by omega) fun heq => hlt (by rw [heq, hjb]; exact hy_str.2))
                  (lt_of_le_of_ne (not_lt.1 hlt) hne) (by omega)
          have hpx_le : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < nx → xPos a ≤ xPos b := fun a b ha hab hb => by
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have ha' : a.toNat < xs.length := by omega
              have hb' : b.toNat < xs.length := by omega
              have hpw := (List.pairwise_iff_getElem.1 hxs_lt a.toNat b.toNat ha' hb' (by omega)).le
              change xs.getD a.toNat 0 ≤ xs.getD b.toNat 0
              rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']; exact hpw
          have hpy_le : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < ny → yPos a ≤ yPos b := fun a b ha hab hb => by
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have ha' : a.toNat < ys.length := by omega
              have hb' : b.toNat < ys.length := by omega
              have hpw := (List.pairwise_iff_getElem.1 hys_lt a.toNat b.toNat ha' hb' (by omega)).le
              change ys.getD a.toNat 0 ≤ ys.getD b.toNat 0
              rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']; exact hpw
          have hlt_abx : ia < ib := by
            by_contra hle; push Not at hle; have := hpx_le ib ia hib0 hle hia1; linarith [hia, hib, hx_str.1, hx_str.2]
          have hlt_aby : ja < jb := by
            by_contra hle; push Not at hle; have := hpy_le jb ja hjb0 hle hja1; linarith [hja, hjb, hy_str.1, hy_str.2]
          obtain ⟨i, hi1, hi2, hix1, hix2⟩ := hbr_x ia le_rfl hlt_abx (hia ▸ hx_str.1)
          obtain ⟨j, hj1, hj2, hjy1, hjy2⟩ := hbr_y ja le_rfl hlt_aby (hja ▸ hy_str.1)
          refine ⟨(i, j), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, (hisIn_iff i j).2 ⟨by omega, by omega, by omega, by omega, p, hp,
            hia ▸ hpx_le ia i hia0 hi1 (by omega), hib ▸ hpx_le (i + 1) ib (by omega) hi2 hib1,
            hja ▸ hpy_le ja j hja0 hj1 (by omega), hjb ▸ hpy_le (j + 1) jb (by omega) hj2 hjb1⟩⟩, ⟨hix1, hix2⟩, ⟨hjy1, hjy2⟩⟩
        · intro ⟨⟨i, j⟩, ⟨_, hinv⟩, ⟨hix1, hix2⟩, ⟨hjy1, hjy2⟩⟩
          obtain ⟨_, _, _, _, qbox, hqbox, h1, h2, h3, h4⟩ := (hisIn_iff i j).1 hinv
          dsimp only at hix1 hix2 hjy1 hjy2
          have hre_p : (Complex.measurableEquivRealProd.symm (px, py)).re = px := by simp
          have him_p : (Complex.measurableEquivRealProd.symm (px, py)).im = py := by simp
          exact ⟨qbox, hqbox, by linarith, by linarith, by linarith, by linarith⟩
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · exact measure_mono_null (fun p hp => by
          by_contra hn; rw [mem_union, not_or] at hn
          exact hp.2 ((hdiff_sub p hn.1 hn.2).1 hp.1)) hnull_lines
      · exact measure_mono_null (fun p hp => by
          by_contra hn; rw [mem_union, not_or] at hn
          exact hp.2 ((hdiff_sub p hn.1 hn.2).2 hp.1)) hnull_lines
    -- Actually integrate f_int over T (not T ∩ unitDisk), since f_int = 0 outside unitDisk!
    have hmap : ∫ z in T ∩ unitDisk, (dx F z * dy φ z - dy F z * dx φ z) =
        ∫ p in (Complex.measurableEquivRealProd.symm ⁻¹' T : Set (ℝ × ℝ)), f_int p := by
      rw [← hvp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
      rw [show (Complex.measurableEquivRealProd.symm ⁻¹' (T ∩ unitDisk)) =
          (Complex.measurableEquivRealProd.symm ⁻¹' T) ∩ (Complex.measurableEquivRealProd.symm ⁻¹' unitDisk) from rfl]
      have hT_m : MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹' T) := by
        have : T = ⋃ p ∈ S, {z : ℂ | (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
            (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t} := by
          ext z; simp only [T, mem_ofPred_eq, mem_iUnion, exists_prop]
        rw [this]
        exact Complex.measurableEquivRealProd.symm.measurable (MeasurableSet.biUnion S.countable_toSet fun _ _ =>
          (isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
          ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
          ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
            (isClosed_le Complex.continuous_im continuous_const).measurableSet)))
      have hD_m : MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹' unitDisk) := by
        have heq_s : Complex.measurableEquivRealProd.symm ⁻¹' unitDisk = {p : ℝ × ℝ | (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk} := by
          ext p; simp only [mem_preimage, mem_ofPred_eq]
          rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by apply Complex.ext <;> simp]
        rw [heq_s]
        exact (unitDisk_isOpen.preimage ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).measurableSet
      rw [← integral_indicator (hT_m.inter hD_m), ← integral_indicator hT_m]
      congr 1; funext p; dsimp only [f_int]
      have heq_p : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by apply Complex.ext <;> simp
      by_cases hpT : p ∈ Complex.measurableEquivRealProd.symm ⁻¹' T
      · by_cases hpD : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ unitDisk
        · rw [indicator_of_mem (show p ∈ (Complex.measurableEquivRealProd.symm ⁻¹' T) ∩ (Complex.measurableEquivRealProd.symm ⁻¹' unitDisk) from ⟨hpT, by simpa [mem_preimage, heq_p] using hpD⟩),
              indicator_of_mem hpT, ite_eq_left hpD, heq_p]
        · rw [indicator_of_notMem (fun h => hpD (by simpa [mem_preimage, heq_p] using h.2)),
              indicator_of_mem hpT, ite_eq_right hpD]
      · rw [indicator_of_notMem (show p ∉ (Complex.measurableEquivRealProd.symm ⁻¹' T) ∩ (Complex.measurableEquivRealProd.symm ⁻¹' unitDisk) from fun h => hpT h.1), indicator_of_notMem hpT]
    rw [hmap]
    -- Now hae_eq on T alone!
    have hsum_cells : ∫ p in (⋃ q ∈ active, R_of q), f_int p =
        ∑ q ∈ active, ∫ p in R_of q, f_int p :=
      integral_biUnion_finset active (fun _ _ => measurableSet_Ioo.prod measurableSet_Ioo) hdisj hi_R
    have hcell_val : ∀ q ∈ active, ∫ p in R_of q, f_int p =
        edgeInt (q, (q.1 + 1, q.2)) + edgeInt ((q.1 + 1, q.2), (q.1 + 1, q.2 + 1)) +
        edgeInt ((q.1 + 1, q.2 + 1), (q.1, q.2 + 1)) + edgeInt ((q.1, q.2 + 1), q) := by
      intro q hq
      have hinv := (hisIn_iff q.1 q.2).1 (Finset.mem_filter.1 hq).2
      have hmx := hmono_x q.1 hinv.1 hinv.2.1
      have hmy := hmono_y q.2 hinv.2.2.1 hinv.2.2.2.1
      have hr := rect_green_unitDisk hmx.le hmy.le hF hF_c hF_rad hF_zero hφ hdxφ_c hdyφ_c ⟨MF, hMF⟩
      simp only [edgeInt, and_true, and_false, lt_irrefl,
        lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
        show ¬ q.1 + 1 < q.1 by omega, show ¬ q.2 + 1 < q.2 by omega,
        show ¬ q.2 = q.2 + 1 by omega, show ¬ q.2 + 1 = q.2 by omega]
      dsimp only [Fe, dxφe, dyφe, R_of, f_int] at hr ⊢
      rw [hr]; ring
    have hregroup : ∑ q ∈ active, ∫ p in R_of q, f_int p = ∑ e ∈ E, edgeInt e := by
      rw [Finset.sum_congr rfl hcell_val, hE_sum edgeInt]
      have hact_sum : ∀ (w : GVert → ℝ), ∑ q ∈ active, w q = ∑ q ∈ cells, (if isIn q.1 q.2 then w q else 0) :=
        fun w => Finset.sum_filter _ _
      simp_rw [hact_sum]
      have hsplit : ∑ q ∈ cells, (if isIn q.1 q.2 then
          edgeInt (q, (q.1 + 1, q.2)) + edgeInt ((q.1 + 1, q.2), (q.1 + 1, q.2 + 1)) +
          edgeInt ((q.1 + 1, q.2 + 1), (q.1, q.2 + 1)) + edgeInt ((q.1, q.2 + 1), q) else 0) =
          (∑ q ∈ cells, (if isIn q.1 q.2 then edgeInt (q, (q.1 + 1, q.2)) else 0)) +
          (∑ q ∈ cells, (if isIn q.1 q.2 then edgeInt ((q.1 + 1, q.2 + 1), (q.1, q.2 + 1)) else 0)) +
          ((∑ q ∈ cells, (if isIn q.1 q.2 then edgeInt ((q.1 + 1, q.2), (q.1 + 1, q.2 + 1)) else 0)) +
           (∑ q ∈ cells, (if isIn q.1 q.2 then edgeInt ((q.1, q.2 + 1), q) else 0))) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      have hneg_H : ∀ i j : ℤ, edgeInt ((i + 1, j), (i, j)) = -edgeInt ((i, j), (i + 1, j)) := fun i j => by
        simp [edgeInt, show i < i + 1 by omega, show ¬ i + 1 < i by omega]
      have hneg_V : ∀ i j : ℤ, edgeInt ((i, j + 1), (i, j)) = -edgeInt ((i, j), (i, j + 1)) := fun i j => by
        simp [edgeInt, show j < j + 1 by omega, show ¬ j + 1 < j by omega]
      rw [hsplit]
      congr 1
      · have hs2 : ∑ q ∈ cells, (if isIn q.1 q.2 then edgeInt ((q.1 + 1, q.2 + 1), (q.1, q.2 + 1)) else 0) =
            ∑ q ∈ cells, (if isIn q.1 (q.2 - 1) then -edgeInt (q, (q.1 + 1, q.2)) else 0) := by
          refine Finset.sum_bij_ne_zero (fun q _ _ => (q.1, q.2 + 1)) ?_ ?_ ?_ ?_
          · intro q hq hne
            have hin : isIn q.1 q.2 = true := by by_contra hf; simp [Bool.eq_false_iff.2 hf] at hne
            have hinv := (hisIn_iff q.1 q.2).1 hin
            simp only [cells, Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨hinv.1, by omega⟩, ⟨by omega, by omega⟩⟩
          · intro a _ _ b _ _ h
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            dsimp only at h1 h2; exact Prod.ext h1 (by omega)
          · intro q hq hne
            have hin : isIn q.1 (q.2 - 1) = true := by by_contra hf; simp [Bool.eq_false_iff.2 hf] at hne
            have hinv := (hisIn_iff q.1 (q.2 - 1)).1 hin
            refine ⟨(q.1, q.2 - 1), ?_, ?_, Prod.ext rfl (by omega)⟩
            · simp only [cells, Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨hinv.1, by omega⟩, ⟨hinv.2.2.1, by omega⟩⟩
            · dsimp only
              rw [show q.2 - 1 + 1 = q.2 by omega, ite_eq_left hin, hneg_H]
              rw [ite_eq_left hin] at hne; exact hne
          · intro q _ _; simp [hneg_H]
        rw [hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by
          dsimp only [cH]
          have hpair : ∀ b1 b2 : Bool, ∀ v : ℝ,
              ((if b1 then v else 0) + (if b2 then -v else 0)) =
              (if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = 1 then v
               else if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = -1 then -v else 0) := by
            intro b1 b2 v; cases b1 <;> cases b2 <;> norm_num
          simpa [hneg_H] using hpair (isIn q.1 q.2) (isIn q.1 (q.2 - 1)) (edgeInt (q, (q.1 + 1, q.2)))
      · have hs2 : ∑ q ∈ cells, (if isIn q.1 q.2 then edgeInt ((q.1 + 1, q.2), (q.1 + 1, q.2 + 1)) else 0) =
            ∑ q ∈ cells, (if isIn (q.1 - 1) q.2 then edgeInt (q, (q.1, q.2 + 1)) else 0) := by
          refine Finset.sum_bij_ne_zero (fun q _ _ => (q.1 + 1, q.2)) ?_ ?_ ?_ ?_
          · intro q hq hne
            have hin : isIn q.1 q.2 = true := by by_contra hf; simp [Bool.eq_false_iff.2 hf] at hne
            have hinv := (hisIn_iff q.1 q.2).1 hin
            simp only [cells, Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, ⟨hinv.2.2.1, by omega⟩⟩
          · intro a _ _ b _ _ h
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            dsimp only at h1 h2; exact Prod.ext (by omega) h2
          · intro q hq hne
            have hin : isIn (q.1 - 1) q.2 = true := by by_contra hf; simp [Bool.eq_false_iff.2 hf] at hne
            have hinv := (hisIn_iff (q.1 - 1) q.2).1 hin
            refine ⟨(q.1 - 1, q.2), ?_, ?_, Prod.ext (by omega) rfl⟩
            · simp only [cells, Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨hinv.1, by omega⟩, ⟨hinv.2.2.1, by omega⟩⟩
            · dsimp only
              rw [show q.1 - 1 + 1 = q.1 by omega, ite_eq_left hin]
              rw [ite_eq_left hin] at hne; exact hne
          · intro q _ _; simp
        rw [hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by
          dsimp only [cV]
          have hpair : ∀ b1 b2 : Bool, ∀ v : ℝ,
              ((if b1 then v else 0) + (if b2 then -v else 0)) =
              (if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = 1 then v
               else if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0)) = -1 then -v else 0) := by
            intro b1 b2 v; cases b1 <;> cases b2 <;> norm_num
          simpa [hneg_V] using hpair (isIn (q.1 - 1) q.2) (isIn q.1 q.2) (edgeInt (q, (q.1, q.2 + 1)))
    rw [setIntegral_congr_set hae_eq, hsum_cells, hregroup]
  -- Helper: every edge e ∈ E has valid endpoint indices in [0, nx) × [0, ny) and unit-step grid coordinates
  have hE_valid : ∀ e ∈ E,
      0 ≤ e.1.1 ∧ e.1.1 < nx ∧ 0 ≤ e.1.2 ∧ e.1.2 < ny ∧
      0 ≤ e.2.1 ∧ e.2.1 < nx ∧ 0 ≤ e.2.2 ∧ e.2.2 < ny ∧
      ((e.1.2 = e.2.2 ∧ (e.2.1 = e.1.1 + 1 ∨ e.1.1 = e.2.1 + 1)) ∨
       (e.1.1 = e.2.1 ∧ (e.2.2 = e.1.2 + 1 ∨ e.1.2 = e.2.2 + 1))) := fun e he => by
    simp only [E, EHp, EHn, EVp, EVn, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      cells, Finset.mem_product, Finset.mem_Ico] at he
    rcases he with (((⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩ |
      ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩) |
      ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩) |
      ⟨⟨i, j⟩, ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩, hc⟩, rfl⟩)
    · have hi1' : i + 1 < nx := by
        by_contra hg; have h1 : isIn i j = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff i j).1 h).2.1
        have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff i (j - 1)).1 h).2.1
        dsimp only [cH] at hc; rw [h1, h2] at hc; norm_num at hc
      exact ⟨hi0, hi1, hj0, hj1, by dsimp only; omega, by dsimp only; exact hi1', hj0, hj1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · have hi1' : i + 1 < nx := by
        by_contra hg; have h1 : isIn i j = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff i j).1 h).2.1
        have h2 : isIn i (j - 1) = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff i (j - 1)).1 h).2.1
        dsimp only [cH] at hc; rw [h1, h2] at hc; norm_num at hc
      exact ⟨by dsimp only; omega, by dsimp only; exact hi1', hj0, hj1, hi0, hi1, hj0, hj1, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · have hj1' : j + 1 < ny := by
        by_contra hg; have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff (i - 1) j).1 h).2.2.2.1
        have h2 : isIn i j = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff i j).1 h).2.2.2.1
        dsimp only [cV] at hc; rw [h1, h2] at hc; norm_num at hc
      exact ⟨hi0, hi1, hj0, hj1, hi0, hi1, by dsimp only; omega, by dsimp only; exact hj1', Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · have hj1' : j + 1 < ny := by
        by_contra hg; have h1 : isIn (i - 1) j = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff (i - 1) j).1 h).2.2.2.1
        have h2 : isIn i j = false := Bool.eq_false_iff.2 fun h => hg ((hisIn_iff i j).1 h).2.2.2.1
        dsimp only [cV] at hc; rw [h1, h2] at hc; norm_num at hc
      exact ⟨hi0, hi1, by dsimp only; omega, by dsimp only; exact hj1', hi0, hi1, hj0, hj1, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  exact ⟨hbal, hE_sum, hge_hi, hge_vi, hsq_hi, hsq_vi, hdom_edge, hgreen_eq, hE_valid⟩

end SingleWellRefute
