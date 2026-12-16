module

public import EHP.CircleIntegral

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace EHP

theorem lintegral_real_curve_interval (f df : ℂ → ℂ) (a b : ℝ)
    (hm : Measurable f)
    (hinj : InjOn f (Complex.ofReal '' Icc a b))
    (hd : ∀ t ∈ Icc a b, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t ∈ Icc a b, df t≠0)
    (hdfc : ContinuousOn df (Complex.ofReal '' Icc a b))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' (Complex.ofReal '' Icc a b), g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖df (t:ℂ)‖*g (f t) := by
  let S := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S<⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real,Real.volume_Icc]
  have hder (w : ℂ) (hw : w∈S) : HasStrictDerivAt f (df w) w := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hd t ht
  have hne (w : ℂ) (hw : w∈S) : df w≠0 := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hdf t ht
  have he := weighted_hausdorff_image f df S hS hfinite hinj hm hdfc hder hne g hg
  rw [←map_ofReal_restrict (Icc a b)] at he
  have hdfm : AEMeasurable (fun z : ℂ => (‖df z‖₊:ℝ≥0∞)*g (f z))
      (Measure.map Complex.ofReal (volume.restrict (Icc a b))) := by
    rw [map_ofReal_restrict]
    exact hdfc.eNorm.aemeasurable hS.measurableSet |>.mul ((hg.comp hm).aemeasurable)
  rw [lintegral_map' hdfm Complex.continuous_ofReal.measurable.aemeasurable] at he
  simpa only [ENNReal.coe_nnreal_eq,coe_nnNorm] using he

theorem inverse_real_curve_interval_length (p : ℂ[X]) (hn : 0<p.natDegree)
    (f df : ℂ → ℂ) (a b : ℝ) (hm : Measurable f)
    (hinj : InjOn f (Complex.ofReal '' Icc a b))
    (hd : ∀ t ∈ Icc a b, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t ∈ Icc a b, df t≠0)
    (hdfc : ContinuousOn df (Complex.ofReal '' Icc a b)) :
    μH[1] (p.eval ⁻¹' (f '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
  let S := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hder (w : ℂ) (hw : w∈S) : HasStrictDerivAt f (df w) w := by
    rcases hw with ⟨t,ht,rfl⟩
    exact hd t ht
  have hc : ContinuousOn f S := fun w hw => (hder w hw).hasDerivAt.continuousAt.continuousWithinAt
  have hfin : μH[1] (f '' S)<⊤ := by
    apply hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS
    · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
      simp [hausdorffMeasure_real,Real.volume_Icc]
    · exact fun w hw => ⟨df w,hder w hw⟩
  rw [inverse_length_compact p hn _ (hS.image_of_continuousOn hc) hfin]
  exact lintegral_real_curve_interval f df a b hm hinj hd hdf hdfc
    (inverseSpeed p) (inverseSpeed_measurable p hn)

/-- A complete real target parameter, exhausted by compact intervals.
Critical fibres are included by the inverse-image length formula. -/
theorem inverse_real_curve_length (p : ℂ[X]) (hn : 0<p.natDegree)
    (f df : ℂ → ℂ) (hm : Measurable f)
    (hinj : InjOn f (range Complex.ofReal))
    (hd : ∀ t : ℝ, HasStrictDerivAt f (df t) (t:ℂ))
    (hdf : ∀ t : ℝ, df t≠0)
    (hdfc : ContinuousOn df (range Complex.ofReal)) :
    μH[1] (p.eval ⁻¹' (f '' range Complex.ofReal)) =
      ∫⁻ t : ℝ, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
  let S : ℕ → Set ℝ := fun k => Icc (-(k:ℝ)) (k:ℝ)
  have hSm : Monotone S := by
    intro j k hjk
    have hh : (j:ℝ)≤k := by exact_mod_cast hjk
    exact Icc_subset_Icc (by linarith) hh
  have hcover : (⋃ k, S k)=univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨k,hk⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨k,abs_le.mp ((le_abs_self t).trans hk |> fun _ => hk)⟩
  let T : ℕ → Set ℂ := fun k => p.eval ⁻¹' (f '' (Complex.ofReal '' S k))
  have hTm : Monotone T := fun j k hjk => preimage_mono (image_mono (image_mono (hSm hjk)))
  have hTcover : (⋃ k,T k)=p.eval ⁻¹' (f '' range Complex.ofReal) := by
    simp only [T,←preimage_iUnion,←image_iUnion,hcover,image_univ]
  have hlim := setLIntegral_iUnion_of_directed (μ:=volume)
    (fun t : ℝ => ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t)) hSm.directed_le
  rw [hcover,Measure.restrict_univ] at hlim
  calc
    _=⨆ k,μH[1] (T k) := by rw [←hTcover]; exact hTm.measure_iUnion
    _=⨆ k,∫⁻ t in S k, ENNReal.ofReal ‖df (t:ℂ)‖*inverseSpeed p (f t) := by
      apply iSup_congr
      intro k
      have hsub : Complex.ofReal '' S k⊆range Complex.ofReal := image_subset_range _ _
      exact inverse_real_curve_interval_length p hn f df _ _ hm
        (hinj.mono hsub) (fun t _ => hd t) (fun t _ => hdf t) (hdfc.mono hsub)
    _=_ := hlim.symm

end EHP
