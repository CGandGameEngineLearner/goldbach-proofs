module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem strictMonotoneLe {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strict.monotone h
theorem padicValRatNonneg (a : L) : 0 ≤ val a := CompleteRankLattice.val_bot (L := L) ▸ strictMonotoneLe bot_le
theorem leTopOrdNonnegLe (a : L) : val a ≤ totalRank L := strictMonotoneLe le_top

instance (x y : L2Filtration L) : IsFiniteMeasure (jointRankMeasure x y) := (exists_jointRankMeasure x y).choose_spec.1
instance (x : L2Filtration L) : IsFiniteMeasure x.rankMeasure := by unfold rankMeasure; infer_instance
theorem jointRankMeasure_Ici_prod_Ici (x y : L2Filtration L) (a b : ℝ) : (jointRankMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_jointRankMeasure x y).choose_spec.2 a b

theorem tendstoGtStep_4 (y : L2Filtration L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (totalRank L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := RealValuedLattice.up _ mono ⟨totalRank L, by rintro _ ⟨n, rfl⟩; exact leTopOrdNonnegLe _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendstoGtStep_11 (S : L) (y : L2Filtration L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - totalRank L) atTop (𝓝 (val S)) := by
    simpa using ((tendstoGtStep_4 y).const_add (val S)).sub_const (totalRank L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => strictMonotoneLe inf_le_left
  have := RealValuedLattice.val_sup_add_val_inf S (y.step (-n))
  have := leTopOrdNonnegLe (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem genMeasurableSpaceEq {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem measureIdentity (x y : L2Filtration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointRankMeasure x y = μ :=
  genMeasurableSpaceEq fun a b => by rw [jointRankMeasure_Ici_prod_Ici, h]

theorem measureIdentity_8 (x y : L2Filtration L) : jointRankMeasure y x = (jointRankMeasure x y).map Prod.swap :=
  measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      jointRankMeasure_Ici_prod_Ici, inf_comm]

private theorem tendstoGtReal_7 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem iciEqUniv : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem monotoneGtIci : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem measureEqStep_2 (x y : L2Filtration L) (a : ℝ) : (jointRankMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendstoGtReal_7 (jointRankMeasure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (monotoneGtIci h)
  rw [← prod_iUnion, iciEqUniv] at lim
  simp only [jointRankMeasure_Ici_prod_Ici] at lim
  exact tendsto_nhds_unique lim (tendstoGtStep_11 _ y)

theorem measureEqStep_3 (x y : L2Filtration L) (b : ℝ) : (jointRankMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [measureIdentity_8 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, measureEqStep_2]

private theorem measureEqStep_4 (x y : L2Filtration L) (a : ℝ) : ((jointRankMeasure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, measureEqStep_2]

theorem rankMeasure_Ici_eq_val_step (x : L2Filtration L) (a : ℝ) : x.rankMeasure.real (Ici a) = val (x.step a) := measureEqStep_4 x x a

theorem rankMeasure_univ (x : L2Filtration L) : x.rankMeasure.real univ = totalRank L := by
  have lim := tendstoGtReal_7 x.rankMeasure monotoneGtIci
  rw [iciEqUniv] at lim
  simp only [rankMeasure_Ici_eq_val_step] at lim
  exact tendsto_nhds_unique lim (tendstoGtStep_4 x)

theorem measureExtOfIciEq (x : L2Filtration L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.rankMeasure = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [rankMeasure_Ici_eq_val_step, h])

theorem map_fst_jointRankMeasure (x y : L2Filtration L) : (jointRankMeasure x y).map Prod.fst = x.rankMeasure := (measureExtOfIciEq x (measureEqStep_4 x y)).symm

theorem map_snd_jointRankMeasure (x y : L2Filtration L) : (jointRankMeasure x y).map Prod.snd = y.rankMeasure := by
  rw [measureIdentity_8 y x, Measure.map_map measurable_snd measurable_swap]
  exact map_fst_jointRankMeasure y x

theorem measureIdentity_5 (x y : L2Filtration L) : (jointRankMeasure x y).real univ = totalRank L := by
  rw [← rankMeasure_univ x, ← map_fst_jointRankMeasure x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem realEqStep_2 (x : L2Filtration L) (a : ℝ) : x.rankMeasure.real (Iio a) = totalRank L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, rankMeasure_univ, rankMeasure_Ici_eq_val_step]

private theorem ioiStrictBound {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLpInProof_7 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem memLpInProof (x : L2Filtration L) : MemLp (fun a : ℝ => a) 2 x.rankMeasure := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.rankMeasure := by
    refine memLpInProof_7 m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioiStrictBound x.integrableOn_Ioi_mul_val fun t ht => ?_)
    rw [← rankMeasure_Ici_eq_val_step]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.rankMeasure := by
    refine memLpInProof_7 m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (totalRank L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.integrableOn_Iio_mul_sub_val
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioiStrictBound int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← realEqStep_2, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem memLpGtMeasure (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (jointRankMeasure x y) := by
  have := memLpInProof x
  rw [← map_fst_jointRankMeasure x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem memLpGtMeasure_2 (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (jointRankMeasure x y) := by
  have := memLpInProof y
  rw [← map_snd_jointRankMeasure x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end L2Filtration

end ArithmeticProofFramework
