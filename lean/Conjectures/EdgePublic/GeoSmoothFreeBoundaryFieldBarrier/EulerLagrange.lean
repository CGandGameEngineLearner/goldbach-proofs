import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace EL

/-- `Y_*(z) = a(z) B(U)(z) - H(z)`. (In B1/paper.md, `Y_* = a B_* - H`.) -/
noncomputable def Yfield (a H : ℂ → ℝ) (U : Field) (z : ℂ) : ℝ :=
  a z * B U z - H z

lemma contDiff_Yfield {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hc : CoeffsOk Ω k a s q H) (hU : okS U) :
    ContDiff ℝ smTop (Yfield a H U) :=
  (hc.2.1.mul (contDiff_B hU)).sub hc.2.2.2.2.1

/-- 2D divergence theorem in the `x`-direction for a `C¹` function vanishing on `frontier Ω`. -/
lemma integral_dx_eq_zero {Ω : Set ℂ} (hΩ : SmoothDom Ω) {f : ℂ → ℝ}
    (hf : ContDiff ℝ smTop f) (hfr : ∀ z ∈ frontier Ω, f z = 0) :
    ∫ z in Ω, dx f z = 0 := by
  classical
  let g : ℂ → ℝ := fun z => if z ∈ Ω then f z else 0
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ Ω
    · exact (hf.continuous.continuousAt).congr
        (Filter.eventually_of_mem (hΩ.1.mem_nhds hz) fun w hw => by simp [g, hw])
    · by_cases hcl : z ∈ closure Ω
      · have hfz : f z = 0 := hfr z ⟨hcl, by rwa [hΩ.1.interior_eq]⟩
        rw [ContinuousAt, show g z = 0 by simp [g, hz], Metric.tendsto_nhds]
        intro ε hε
        have hf_t := (Metric.tendsto_nhds.mp (hf.continuous.continuousAt (x := z)).tendsto) ε hε
        exact hf_t.mono fun w hw => by
          dsimp [g]; split_ifs
          · simpa [hfz] using hw
          · simpa [Real.dist_eq] using hε
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hcl) fun w hw => by
            have : w ∉ Ω := fun h => hw (subset_closure h)
            simp [g, this])
  have hint_Ω : IntegrableOn (dx f) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dx hf).continuous.continuousOn
  have hmp : MeasurePreserving Complex.measurableEquivRealProd (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  let Ω' : Set (ℝ × ℝ) := Complex.measurableEquivRealProd '' Ω
  have hΩ'_open : IsOpen Ω' := Complex.equivRealProdCLM.toHomeomorph.isOpenMap Ω hΩ.1
  have hΩ'_bdd : Bornology.IsBounded Ω' :=
    (Complex.equivRealProdCLM.toHomeomorph.isCompact_image.mpr hΩ.2.2.1).isBounded.subset
      (Set.image_mono subset_closure)
  let h : ℝ × ℝ → ℝ := fun p => dx f (p.1 + p.2 * Complex.I)
  have h_eq : ∫ z in Ω, dx f z = ∫ p in Ω', h p := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' Ω' = Ω :=
      Complex.measurableEquivRealProd.injective.preimage_image Ω
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding h Ω'
    rw [← h1]
    refine setIntegral_congr_fun (hpre.symm ▸ hΩ.1.measurableSet) fun z _ => ?_
    dsimp [h, Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
    exact congrArg (dx f) (Complex.re_add_im z).symm
  rw [h_eq]
  have hint_Ω' : IntegrableOn h Ω' := by
    have h1 : Integrable (fun z : ℂ => Ω'.indicator h (Complex.measurableEquivRealProd z)) := by
      have heq : (fun z : ℂ => Ω'.indicator h (Complex.measurableEquivRealProd z)) = Ω.indicator (dx f) := by
        ext z
        by_cases hz : z ∈ Ω
        · have hz' : Complex.measurableEquivRealProd z ∈ Ω' := ⟨z, hz, rfl⟩
          rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
          dsimp [h, Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
          exact congrArg (dx f) (Complex.re_add_im z)
        · have hz' : Complex.measurableEquivRealProd z ∉ Ω' := fun ⟨w, hw, hwe⟩ =>
            hz (Complex.measurableEquivRealProd.injective hwe ▸ hw)
          rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
      rw [heq]; exact (integrable_indicator_iff hΩ.1.measurableSet).mpr hint_Ω
    have h2 : Integrable (Ω'.indicator h) :=
      (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp h1
    exact (integrable_indicator_iff hΩ'_open.measurableSet).mp h2
  have hprod_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hind_int : Integrable (Ω'.indicator h) (volume.prod volume) := by
    rw [← hprod_eq]; exact (integrable_indicator_iff hΩ'_open.measurableSet).mpr hint_Ω'
  rw [← integral_indicator hΩ'_open.measurableSet, hprod_eq, integral_prod_symm _ hind_int]
  have hae_int : ∀ᵐ y : ℝ, Integrable (fun x : ℝ => Ω'.indicator h (x, y)) := hind_int.prod_left_ae
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_int] with y hy
  let Uy : Set ℝ := {x : ℝ | (x, y) ∈ Ω'}
  have hUy_open : IsOpen Uy := hΩ'_open.preimage (continuous_id.prodMk continuous_const)
  have hUy_bdd : Bornology.IsBounded Uy := by
    obtain ⟨R, hR⟩ := hΩ'_bdd.subset_closedBall (0 : ℝ × ℝ)
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨R, fun x hx => ?_⟩
    have := hR hx
    rw [Metric.mem_closedBall, Prod.dist_eq] at this
    rw [Metric.mem_closedBall]
    exact (le_max_left _ _).trans this
  have hslice_eq : (fun x : ℝ => Ω'.indicator h (x, y)) = Uy.indicator (fun x => h (x, y)) := by
    ext x
    by_cases hx : x ∈ Uy
    · have hx' : (x, y) ∈ Ω' := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    · have hx' : (x, y) ∉ Ω' := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hslice_eq, integral_indicator hUy_open.measurableSet]
  have hy_int : IntegrableOn (fun x => h (x, y)) Uy :=
    (integrable_indicator_iff hUy_open.measurableSet).mp (hslice_eq ▸ hy)
  refine integral_deriv_open_eq_zero hUy_open hUy_bdd
    (f := fun x : ℝ => g (x + y * Complex.I))
    (f' := fun x : ℝ => h (x, y))
    (hg_cont.comp (Complex.continuous_ofReal.add continuous_const))
    (fun x hx => by
      have hnot : (x : ℂ) + y * Complex.I ∉ Ω := fun hm => hx ⟨_, hm, by
        apply Prod.ext <;> simp [Complex.measurableEquivRealProd]⟩
      simp [g, hnot])
    (fun x hx => by
      have ⟨w, hwΩ, hweq⟩ := hx
      have hwx : (x : ℂ) + y * Complex.I = w := by
        apply Complex.ext
        · have := congrArg Prod.fst hweq; simpa [Complex.measurableEquivRealProd] using this.symm
        · have := congrArg Prod.snd hweq; simpa [Complex.measurableEquivRealProd] using this.symm
      have hmem : (x : ℂ) + y * Complex.I ∈ Ω := hwx.symm ▸ hwΩ
      have hderiv_f : HasDerivAt (fun t : ℝ => f ((t : ℂ) + y * Complex.I)) (h (x, y)) x := by
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
        have hcomp : HasDerivAt (f ∘ fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I)
            (fderiv ℝ f ((x : ℂ) + (y : ℂ) * Complex.I) 1) x :=
          (hf.differentiable smTop_ne_zero ((x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt x hlin
        have hdx_eq : fderiv ℝ f ((x : ℂ) + (y : ℂ) * Complex.I) 1 = h (x, y) := by
          dsimp [h]; rw [dx_eq_fderiv (hf.differentiable smTop_ne_zero _)]
        rw [hdx_eq] at hcomp; exact hcomp
      exact hderiv_f.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUy_open.mem_nhds hx) fun t ht => by
          obtain ⟨w', hw'Ω, hw'eq⟩ := ht
          have hwt : (t : ℂ) + y * Complex.I = w' := by
            apply Complex.ext
            · have := congrArg Prod.fst hw'eq; simpa [Complex.measurableEquivRealProd] using this.symm
            · have := congrArg Prod.snd hw'eq; simpa [Complex.measurableEquivRealProd] using this.symm
          simp [g, hwt.symm ▸ hw'Ω]))
    hy_int

/-- 2D divergence theorem in the `y`-direction for a `C¹` function vanishing on `frontier Ω`. -/
lemma integral_dy_eq_zero {Ω : Set ℂ} (hΩ : SmoothDom Ω) {f : ℂ → ℝ}
    (hf : ContDiff ℝ smTop f) (hfr : ∀ z ∈ frontier Ω, f z = 0) :
    ∫ z in Ω, dy f z = 0 := by
  classical
  let g : ℂ → ℝ := fun z => if z ∈ Ω then f z else 0
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ Ω
    · exact (hf.continuous.continuousAt).congr
        (Filter.eventually_of_mem (hΩ.1.mem_nhds hz) fun w hw => by simp [g, hw])
    · by_cases hcl : z ∈ closure Ω
      · have hfz : f z = 0 := hfr z ⟨hcl, by rwa [hΩ.1.interior_eq]⟩
        rw [ContinuousAt, show g z = 0 by simp [g, hz], Metric.tendsto_nhds]
        intro ε hε
        have hf_t := (Metric.tendsto_nhds.mp (hf.continuous.continuousAt (x := z)).tendsto) ε hε
        exact hf_t.mono fun w hw => by
          dsimp [g]; split_ifs
          · simpa [hfz] using hw
          · simpa [Real.dist_eq] using hε
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hcl) fun w hw => by
            have : w ∉ Ω := fun h => hw (subset_closure h)
            simp [g, this])
  have hint_Ω : IntegrableOn (dy f) Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dy hf).continuous.continuousOn
  have hmp : MeasurePreserving Complex.measurableEquivRealProd (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  let Ω' : Set (ℝ × ℝ) := Complex.measurableEquivRealProd '' Ω
  have hΩ'_open : IsOpen Ω' := Complex.equivRealProdCLM.toHomeomorph.isOpenMap Ω hΩ.1
  have hΩ'_bdd : Bornology.IsBounded Ω' :=
    (Complex.equivRealProdCLM.toHomeomorph.isCompact_image.mpr hΩ.2.2.1).isBounded.subset
      (Set.image_mono subset_closure)
  let h : ℝ × ℝ → ℝ := fun p => dy f (p.1 + p.2 * Complex.I)
  have h_eq : ∫ z in Ω, dy f z = ∫ p in Ω', h p := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' Ω' = Ω :=
      Complex.measurableEquivRealProd.injective.preimage_image Ω
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding h Ω'
    rw [← h1]
    refine setIntegral_congr_fun (hpre.symm ▸ hΩ.1.measurableSet) fun z _ => ?_
    dsimp [h, Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
    exact congrArg (dy f) (Complex.re_add_im z).symm
  rw [h_eq]
  have hint_Ω' : IntegrableOn h Ω' := by
    have h1 : Integrable (fun z : ℂ => Ω'.indicator h (Complex.measurableEquivRealProd z)) := by
      have heq : (fun z : ℂ => Ω'.indicator h (Complex.measurableEquivRealProd z)) = Ω.indicator (dy f) := by
        ext z
        by_cases hz : z ∈ Ω
        · have hz' : Complex.measurableEquivRealProd z ∈ Ω' := ⟨z, hz, rfl⟩
          rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
          dsimp [h, Complex.measurableEquivRealProd, Complex.equivRealProdCLM]
          exact congrArg (dy f) (Complex.re_add_im z)
        · have hz' : Complex.measurableEquivRealProd z ∉ Ω' := fun ⟨w, hw, hwe⟩ =>
            hz (Complex.measurableEquivRealProd.injective hwe ▸ hw)
          rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
      rw [heq]; exact (integrable_indicator_iff hΩ.1.measurableSet).mpr hint_Ω
    exact (integrable_indicator_iff hΩ'_open.measurableSet).mp
      ((hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp h1)
  have hprod_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hind_int : Integrable (Ω'.indicator h) (volume.prod volume) := by
    rw [← hprod_eq]; exact (integrable_indicator_iff hΩ'_open.measurableSet).mpr hint_Ω'
  rw [← integral_indicator hΩ'_open.measurableSet, hprod_eq, integral_prod _ hind_int]
  have hae_int : ∀ᵐ x : ℝ, Integrable (fun y : ℝ => Ω'.indicator h (x, y)) := hind_int.prod_right_ae
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_int] with x hx
  let Ux : Set ℝ := {y : ℝ | (x, y) ∈ Ω'}
  have hUx_open : IsOpen Ux := hΩ'_open.preimage (continuous_const.prodMk continuous_id)
  have hUx_bdd : Bornology.IsBounded Ux := by
    obtain ⟨R, hR⟩ := hΩ'_bdd.subset_closedBall (0 : ℝ × ℝ)
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mpr ⟨R, fun y hy => ?_⟩
    have := hR hy
    rw [Metric.mem_closedBall, Prod.dist_eq] at this
    rw [Metric.mem_closedBall]
    exact (le_max_right _ _).trans this
  have hslice_eq : (fun y : ℝ => Ω'.indicator h (x, y)) = Ux.indicator (fun y => h (x, y)) := by
    ext y
    by_cases hy : y ∈ Ux
    · have hy' : (x, y) ∈ Ω' := hy
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
    · have hy' : (x, y) ∉ Ω' := hy
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  rw [hslice_eq, integral_indicator hUx_open.measurableSet]
  have hx_int : IntegrableOn (fun y => h (x, y)) Ux :=
    (integrable_indicator_iff hUx_open.measurableSet).mp (hslice_eq ▸ hx)
  refine integral_deriv_open_eq_zero hUx_open hUx_bdd
    (f := fun y : ℝ => g (x + y * Complex.I))
    (f' := fun y : ℝ => h (x, y))
    (hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    (fun y hy => by
      have hnot : (x : ℂ) + y * Complex.I ∉ Ω := fun hm => hy ⟨_, hm, by
        apply Prod.ext <;> simp [Complex.measurableEquivRealProd]⟩
      simp [g, hnot])
    (fun y hy => by
      have ⟨w, hwΩ, hweq⟩ := hy
      have hderiv_f : HasDerivAt (fun t : ℝ => f ((x : ℂ) + t * Complex.I)) (h (x, y)) y := by
        have hlin : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
          simpa using this
        have hcomp := (hf.differentiable smTop_ne_zero ((x : ℂ) + y * Complex.I)).hasFDerivAt.comp_hasDerivAt y hlin
        have hdy_eq : fderiv ℝ f ((x : ℂ) + y * Complex.I) Complex.I = h (x, y) := by
          dsimp [h]; rw [dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]
        rw [hdy_eq] at hcomp; exact hcomp
      exact hderiv_f.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUx_open.mem_nhds hy) fun t ht => by
          obtain ⟨w', hw'Ω, hw'eq⟩ := ht
          have hwt : (x : ℂ) + t * Complex.I = w' := by
            apply Complex.ext
            · have := congrArg Prod.fst hw'eq; simpa [Complex.measurableEquivRealProd] using this.symm
            · have := congrArg Prod.snd hw'eq; simpa [Complex.measurableEquivRealProd] using this.symm
          simp [g, hwt.symm ▸ hw'Ω]))
    hx_int

lemma dx_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (z : ℂ) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  have hdf := hf.differentiable smTop_ne_zero z
  have hdg := hg.differentiable smTop_ne_zero z
  change dx (f * g) z = _
  rw [dx_eq_fderiv (hdf.mul hdg), dx_eq_fderiv hdf, dx_eq_fderiv hdg,
    (hdf.hasFDerivAt.mul hdg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

lemma dy_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (z : ℂ) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  have hdf := hf.differentiable smTop_ne_zero z
  have hdg := hg.differentiable smTop_ne_zero z
  change dy (f * g) z = _
  rw [dy_eq_fderiv (hdf.mul hdg), dy_eq_fderiv hdf, dy_eq_fderiv hdg,
    (hdf.hasFDerivAt.mul hdg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

lemma integral_mul_dx_eq_neg {Ω : Set ℂ} (hΩ : SmoothDom Ω) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hfr : ∀ z ∈ frontier Ω, f z * g z = 0) :
    ∫ z in Ω, f z * dx g z = -∫ z in Ω, dx f z * g z := by
  have h0 := integral_dx_eq_zero hΩ (hf.mul hg) hfr
  have hi1 := intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hf).continuous.mul hg.continuous).continuousOn
  have hi2 := intOn_of_contOn_compact hΩ.2.2.1 (hf.continuous.mul (contDiff_dx hg).continuous).continuousOn
  have hadd := MeasureTheory.integral_add hi1 hi2
  rw [show ∫ z in Ω, dx (fun w => f w * g w) z = ∫ z in Ω, (dx f z * g z + f z * dx g z) from
    setIntegral_congr_fun hΩ.1.measurableSet fun z _ => dx_mul hf hg z] at h0
  change ∫ z in Ω, (dx f z * g z + f z * dx g z) =
    (∫ z in Ω, dx f z * g z) + ∫ z in Ω, f z * dx g z at hadd
  linarith

lemma integral_mul_dy_eq_neg {Ω : Set ℂ} (hΩ : SmoothDom Ω) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hfr : ∀ z ∈ frontier Ω, f z * g z = 0) :
    ∫ z in Ω, f z * dy g z = -∫ z in Ω, dy f z * g z := by
  have h0 := integral_dy_eq_zero hΩ (hf.mul hg) hfr
  have hi1 := intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hf).continuous.mul hg.continuous).continuousOn
  have hi2 := intOn_of_contOn_compact hΩ.2.2.1 (hf.continuous.mul (contDiff_dy hg).continuous).continuousOn
  have hadd := MeasureTheory.integral_add hi1 hi2
  rw [show ∫ z in Ω, dy (fun w => f w * g w) z = ∫ z in Ω, (dy f z * g z + f z * dy g z) from
    setIntegral_congr_fun hΩ.1.measurableSet fun z _ => dy_mul hf hg z] at h0
  change ∫ z in Ω, (dy f z * g z + f z * dy g z) =
    (∫ z in Ω, dy f z * g z) + ∫ z in Ω, f z * dy g z at hadd
  linarith

/-- Fundamental lemma of calculus of variations on an open set `Ω ⊆ ℂ`. -/
lemma eq_zero_on_closure_of_integral_mul_eq_zero {Ω : Set ℂ} (hΩ : SmoothDom Ω) {F : ℂ → ℝ}
    (hF : ContinuousOn F (closure Ω))
    (hzero : ∀ η : ℂ → ℝ, ContDiff ℝ smTop η → HasCompactSupport η →
      (∀ z ∉ Ω, η z = 0) → ∫ z in Ω, F z * η z = 0) :
    ∀ z ∈ closure Ω, F z = 0 := by
  have hΩ_eq : ∀ z ∈ Ω, F z = 0 := by
    intro z hz
    by_contra hne
    have hpos_or_neg : 0 < F z ∨ F z < 0 := lt_or_gt_of_ne (Ne.symm hne)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.1 z hz
    have hcont_at : ContinuousAt F z := hF.continuousAt (Filter.mem_of_superset (hΩ.1.mem_nhds hz) subset_closure)
    obtain ⟨r', hr', hr'_sign⟩ : ∃ r' : ℝ, 0 < r' ∧ r' < r ∧
        (∀ w ∈ Metric.ball z r', (0 < F z → 0 < F w) ∧ (F z < 0 → F w < 0)) := by
      rcases hpos_or_neg with hp | hn
      · obtain ⟨δ1, hδ1, hδ1b⟩ := Metric.continuousAt_iff.mp hcont_at (F z / 2) (by linarith)
        refine ⟨min (r / 2) δ1, by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith), fun w hw => ?_⟩
        refine ⟨fun _ => ?_, fun h => absurd hp (not_lt.mpr h.le)⟩
        have hd := hδ1b ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
        rw [Real.dist_eq, abs_lt] at hd; linarith
      · obtain ⟨δ1, hδ1, hδ1b⟩ := Metric.continuousAt_iff.mp hcont_at (-F z / 2) (by linarith)
        refine ⟨min (r / 2) δ1, by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith), fun w hw => ?_⟩
        refine ⟨fun h => absurd hn (not_lt.mpr h.le), fun _ => ?_⟩
        have hd := hδ1b ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
        rw [Real.dist_eq, abs_lt] at hd; linarith
    let φ : ContDiffBump z := ⟨r' / 4, r' / 2, by linarith, by linarith⟩
    have hφ_cd : ContDiff ℝ smTop φ := φ.contDiff (n := (⊤ : ℕ∞))
    have hφ_supp : HasCompactSupport φ := φ.hasCompactSupport
    have hφ_out : ∀ w ∉ Ω, φ w = 0 := fun w hw => by
      refine φ.zero_of_le_dist (le_of_not_gt fun hlt => hw (hball (Metric.mem_ball.mpr ?_)))
      exact hlt.trans (by change r' / 2 < r; linarith)
    have hint0 := hzero φ hφ_cd hφ_supp hφ_out
    have hint_Fφ : IntegrableOn (fun w => F w * φ w) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (hF.mul hφ_cd.continuous.continuousOn)
    have hball_sub : Metric.ball z (r' / 4) ⊆ Ω :=
      (Metric.ball_subset_ball (by linarith : r' / 4 ≤ r)).trans hball
    rcases hpos_or_neg with hp | hn
    · obtain ⟨δ2, hδ2, hδ2b⟩ := Metric.continuousAt_iff.mp hcont_at (F z / 2) (by linarith)
      let ρ := min (r' / 4) δ2
      have hρ_pos : 0 < ρ := by positivity
      have hρ_sub : Metric.ball z ρ ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub
      have hge2 : (F z / 2) * (volume (Metric.ball z ρ)).toReal ≤ ∫ w in Metric.ball z ρ, F w * φ w := by
        have hconst : IntegrableOn (fun _ : ℂ => F z / 2) (Metric.ball z ρ) :=
          integrableOn_const (measure_ball_lt_top).ne
        calc (F z / 2) * (volume (Metric.ball z ρ)).toReal
            = ∫ _ in Metric.ball z ρ, F z / 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ w in Metric.ball z ρ, F w * φ w :=
              setIntegral_mono_on hconst (hint_Fφ.mono_set hρ_sub) Metric.isOpen_ball.measurableSet fun w hw => by
                have hφ1 : φ w = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall.mpr
                  ((Metric.mem_ball.mp hw).le.trans (min_le_left _ _)))
                have hd := hδ2b ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
                rw [Real.dist_eq, abs_lt] at hd; rw [hφ1, mul_one]; linarith
      have hge3 : ∫ w in Metric.ball z ρ, F w * φ w ≤ ∫ w in Ω, F w * φ w :=
        setIntegral_mono_set hint_Fφ (Filter.Eventually.of_forall fun w => by
          change 0 ≤ F w * φ w
          by_cases hw : dist w z < r'
          · exact mul_nonneg (hr'_sign.2 w (Metric.mem_ball.mpr hw) |>.1 hp).le φ.nonneg
          · have hge_r : φ.rOut ≤ dist w z := by change r' / 2 ≤ dist w z; linarith [le_of_not_gt hw]
            rw [φ.zero_of_le_dist hge_r]; simp)
          (Filter.Eventually.of_forall fun _ h => hρ_sub h)
      have hvρ : 0 < (volume (Metric.ball z ρ)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume z hρ_pos).ne' measure_ball_lt_top.ne
      linarith [mul_pos (show 0 < F z / 2 by linarith) hvρ]
    · obtain ⟨δ2, hδ2, hδ2b⟩ := Metric.continuousAt_iff.mp hcont_at (-F z / 2) (by linarith)
      let ρ := min (r' / 4) δ2
      have hρ_pos : 0 < ρ := by positivity
      have hρ_sub : Metric.ball z ρ ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub
      have hle2 : ∫ w in Metric.ball z ρ, F w * φ w ≤ (F z / 2) * (volume (Metric.ball z ρ)).toReal := by
        have hconst : IntegrableOn (fun _ : ℂ => F z / 2) (Metric.ball z ρ) :=
          integrableOn_const (measure_ball_lt_top).ne
        calc ∫ w in Metric.ball z ρ, F w * φ w
            ≤ ∫ _ in Metric.ball z ρ, F z / 2 :=
              setIntegral_mono_on (hint_Fφ.mono_set hρ_sub) hconst Metric.isOpen_ball.measurableSet fun w hw => by
                have hφ1 : φ w = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall.mpr
                  ((Metric.mem_ball.mp hw).le.trans (min_le_left _ _)))
                have hd := hδ2b ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
                rw [Real.dist_eq, abs_lt] at hd; rw [hφ1, mul_one]; linarith
          _ = (F z / 2) * (volume (Metric.ball z ρ)).toReal := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      have hle3 : ∫ w in Ω, F w * φ w ≤ ∫ w in Metric.ball z ρ, F w * φ w := by
        have hnp : ∀ w : ℂ, F w * φ w ≤ 0 := fun w => by
          by_cases hw : dist w z < r'
          · exact mul_nonpos_of_nonpos_of_nonneg (hr'_sign.2 w (Metric.mem_ball.mpr hw) |>.2 hn).le φ.nonneg
          · have hge_r : φ.rOut ≤ dist w z := by change r' / 2 ≤ dist w z; linarith [le_of_not_gt hw]
            rw [φ.zero_of_le_dist hge_r]; simp
        have h1 := setIntegral_mono_set hint_Fφ.neg
          (Filter.Eventually.of_forall fun w => show 0 ≤ -(F w * φ w) from neg_nonneg.mpr (hnp w))
          (Filter.Eventually.of_forall fun _ h => hρ_sub h)
        change ∫ x in Metric.ball z ρ, -(F x * φ x) ≤ ∫ x in Ω, -(F x * φ x) at h1
        rw [integral_neg, integral_neg] at h1; linarith
      have hvρ : 0 < (volume (Metric.ball z ρ)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume z hρ_pos).ne' measure_ball_lt_top.ne
      linarith [mul_neg_of_neg_of_pos (show F z / 2 < 0 by linarith) hvρ]
  intro z hz
  have hcl : IsClosed (closure Ω ∩ F ⁻¹' {0}) :=
    hF.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  exact (closure_minimal (fun w hw => (⟨subset_closure hw, hΩ_eq w hw⟩ : w ∈ closure Ω ∩ F ⁻¹' {0})) hcl hz).2

/-- First variation of `energy` with respect to the gauge potential `A`. -/
lemma first_var_A {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W)
    {α₁ α₂ : ℂ → ℝ} (hα₁ : ContDiff ℝ smTop α₁) (hα₂ : ContDiff ℝ smTop α₂) :
    ∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z -
      k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z -
      Yfield a H U z * (dy α₁ z - dx α₂ z)) = 0 := by
  let W : ℝ → Field := fun t => (U.1, fun z => U.2.1 z + t * α₁ z, fun z => U.2.2 z + t * α₂ z)
  have hW_ok : ∀ t : ℝ, okS (W t) := fun t =>
    ⟨hU.1, hU.2.1.add (contDiff_const.mul hα₁), hU.2.2.add (contDiff_const.mul hα₂)⟩
  let f : ℝ → ℝ := fun t => energy Ω k a s q H (W t)
  let c₁ : ℂ → ℝ := fun z => -k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z -
      k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z -
      Yfield a H U z * (dy α₁ z - dx α₂ z)
  let c₂ : ℂ → ℝ := fun z => (k z * (α₁ z ^ 2 + α₂ z ^ 2) * ‖U.1 z‖ ^ 2 +
      a z * (dx α₂ z - dy α₁ z) ^ 2) / 2
  have hquad : ∀ t : ℝ, ∀ z ∈ Ω, dens k a s q H (W t) z = dens k a s q H U z + t * c₁ z + t ^ 2 * c₂ z := by
    intro t z hz
    have hX : covX (W t) z = covX U z - Complex.I * ((t * α₁ z : ℝ) : ℂ) * U.1 z := by
      unfold covX; dsimp [W]; push_cast; ring
    have hY : covY (W t) z = covY U z - Complex.I * ((t * α₂ z : ℝ) : ℂ) * U.1 z := by
      unfold covY; dsimp [W]; push_cast; ring
    have hB : B (W t) z = B U z + t * (dx α₂ z - dy α₁ z) := by
      unfold B; dsimp [W]
      have hd1 : dx (fun w => U.2.2 w + t * α₂ w) z = dx U.2.2 z + t * dx α₂ z := by
        rw [dx_eq_fderiv ((hU.2.2.add (contDiff_const.mul hα₂)).differentiable smTop_ne_zero z),
            dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z),
            dx_eq_fderiv (hα₂.differentiable smTop_ne_zero z)]
        have hf := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.add
          ((hα₂.differentiable smTop_ne_zero z).hasFDerivAt.const_mul t)
        change (fderiv ℝ (U.2.2 + fun y => t * α₂ y) z) 1 = _
        rw [hf.fderiv]; simp [smul_eq_mul]
      have hd2 : dy (fun w => U.2.1 w + t * α₁ w) z = dy U.2.1 z + t * dy α₁ z := by
        rw [dy_eq_fderiv ((hU.2.1.add (contDiff_const.mul hα₁)).differentiable smTop_ne_zero z),
            dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z),
            dy_eq_fderiv (hα₁.differentiable smTop_ne_zero z)]
        have hf := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.add
          ((hα₁.differentiable smTop_ne_zero z).hasFDerivAt.const_mul t)
        change (fderiv ℝ (U.2.1 + fun y => t * α₁ y) z) Complex.I = _
        rw [hf.fderiv]; simp [smul_eq_mul]
      rw [hd1, hd2]; ring
    have hXn : ‖covX (W t) z‖ ^ 2 = ‖covX U z‖ ^ 2 -
        2 * t * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z + t ^ 2 * (α₁ z ^ 2 * ‖U.1 z‖ ^ 2) := by
      rw [hX, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
    have hYn : ‖covY (W t) z‖ ^ 2 = ‖covY U z‖ ^ 2 -
        2 * t * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z + t ^ 2 * (α₂ z ^ 2 * ‖U.1 z‖ ^ 2) := by
      rw [hY, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
    have ha_pos : 0 < a z := (hc.2.2.2.2.2 z (subset_closure hz)).2.1
    unfold dens; rw [hXn, hYn, hB]
    dsimp only [c₁, c₂, W, Yfield]; field_simp [ha_pos.ne']; ring
  have hI0 := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens hc hU)
  have hI1 : IntegrableOn c₁ Ω := by
    refine intOn_of_contOn_compact hΩ.2.2.1 ?_
    have hX := (contDiff_covX hU).continuous
    have hY := (contDiff_covY hU).continuous
    have hP := hU.1.continuous
    have hYf := (contDiff_Yfield hc hU).continuous
    have h1 := ((hc.1.continuous.neg.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hP).mul hX))).mul hα₁.continuous)
    have h2 := ((hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hP).mul hY))).mul hα₂.continuous)
    have h3 := hYf.mul ((contDiff_dy hα₁).continuous.sub (contDiff_dx hα₂).continuous)
    exact ((h1.sub h2).sub h3).continuousOn
  have hI2 : IntegrableOn c₂ Ω := by
    refine intOn_of_contOn_compact hΩ.2.2.1 ?_
    have h1 := (hc.1.continuous.mul ((hα₁.continuous.pow 2).add (hα₂.continuous.pow 2))).mul (hU.1.continuous.norm.pow 2)
    have h2 := hc.2.1.continuous.mul (((contDiff_dx hα₂).continuous.sub (contDiff_dy hα₁).continuous).pow 2)
    exact ((h1.add h2).div_const 2).continuousOn
  have hf_eq : ∀ t : ℝ, f t = f 0 + t * (∫ z in Ω, c₁ z) + t ^ 2 * (∫ z in Ω, c₂ z) := by
    intro t
    have hf0 : f 0 = ∫ z in Ω, dens k a s q H U z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hquad 0 z hz]; ring
    dsimp [f, energy]
    have hcongr : ∫ z in Ω, dens k a s q H (W t) z =
        ∫ z in Ω, (dens k a s q H U z + (t * c₁ z + t ^ 2 * c₂ z)) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hquad t z hz]; ring
    have ha1 := MeasureTheory.integral_add hI0 ((hI1.const_mul t).add (hI2.const_mul (t ^ 2)))
    have ha2 := MeasureTheory.integral_add (hI1.const_mul t) (hI2.const_mul (t ^ 2))
    have hc1 := MeasureTheory.integral_const_mul t c₁ (μ := volume.restrict Ω)
    have hc2 := MeasureTheory.integral_const_mul (t ^ 2) c₂ (μ := volume.restrict Ω)
    change ∫ z in Ω, (dens k a s q H U z + (t * c₁ z + t ^ 2 * c₂ z)) =
      (∫ z in Ω, dens k a s q H U z) + ∫ z in Ω, (t * c₁ z + t ^ 2 * c₂ z) at ha1
    change ∫ z in Ω, (t * c₁ z + t ^ 2 * c₂ z) =
      (∫ z in Ω, t * c₁ z) + ∫ z in Ω, t ^ 2 * c₂ z at ha2
    have hf0' : ∫ z in Ω, dens k a s q H (W 0) z = ∫ z in Ω, dens k a s q H U z := hf0
    rw [hcongr, ha1, ha2, hc1, hc2, hf0']; ring
  have hmin_t : ∀ t : ℝ, 0 ≤ t * (∫ z in Ω, c₁ z) + t ^ 2 * (∫ z in Ω, c₂ z) := fun t => by
    have := hmin (W t) (hW_ok t)
    have h0 : energy Ω k a s q H U = f 0 :=
      (setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hquad 0 z hz]; ring).symm
    rw [h0] at this; change f 0 ≤ f t at this; rw [hf_eq t] at this; linarith
  set I1 := ∫ z in Ω, c₁ z
  set I2 := ∫ z in Ω, c₂ z
  by_contra hne
  have hpos := hmin_t (-I1 / (2 * (|I2| + 1)))
  have hden : 0 < 2 * (|I2| + 1) := by positivity
  have hval : (-I1 / (2 * (|I2| + 1))) * I1 + (-I1 / (2 * (|I2| + 1))) ^ 2 * I2 < 0 := by
    have h1 : I2 ≤ |I2| + 1 := by linarith [le_abs_self I2]
    have h2 : (-I1 / (2 * (|I2| + 1))) ^ 2 * I2 ≤ (-I1 / (2 * (|I2| + 1))) ^ 2 * (|I2| + 1) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h3 : (-I1 / (2 * (|I2| + 1))) * I1 + (-I1 / (2 * (|I2| + 1))) ^ 2 * (|I2| + 1) =
        -(I1 ^ 2 / (4 * (|I2| + 1))) := by field_simp [hden.ne']; ring
    have h4 : 0 < I1 ^ 2 / (4 * (|I2| + 1)) := div_pos (sq_pos_of_ne_zero hne) (by positivity)
    linarith [h2, h3, h4]
  linarith

/-- Strong A-variation Euler-Lagrange equation (x-component): `dy Y_* = k Im(P̄ X)`. -/
lemma dy_Yfield_eq {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W) :
    ∀ z ∈ closure Ω, dy (Yfield a H U) z = k z * (starRingEnd ℂ (U.1 z) * covX U z).im := by
  classical
  have hYf_cd := contDiff_Yfield hc hU
  have hcont : ContinuousOn (fun z => dy (Yfield a H U) z - k z * (starRingEnd ℂ (U.1 z) * covX U z).im) (closure Ω) :=
    ((contDiff_dy hYf_cd).continuous.sub
      (hc.1.continuous.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covX hU).continuous)))).continuousOn
  have h0 := eq_zero_on_closure_of_integral_mul_eq_zero hΩ hcont fun η hη _ hη_out => by
    have hfr : ∀ z ∈ frontier Ω, Yfield a H U z * η z = 0 := fun z hz => by
      have : z ∉ Ω := fun h => hz.2 (by rwa [hΩ.1.interior_eq])
      rw [hη_out z this, mul_zero]
    have hv := first_var_A hΩ hc hU hmin hη (contDiff_const (c := (0 : ℝ)))
    simp only [mul_zero, sub_zero, dx, deriv_const] at hv
    have hibp := integral_mul_dy_eq_neg hΩ hYf_cd hη hfr
    have hsplit : ∫ z in Ω, (dy (Yfield a H U) z - k z * (starRingEnd ℂ (U.1 z) * covX U z).im) * η z =
        ∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z - Yfield a H U z * dy η z) := by
      have h1 := intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hYf_cd).continuous.mul hη.continuous).continuousOn
      have h2 := intOn_of_contOn_compact hΩ.2.2.1
        ((hc.1.continuous.mul (Complex.continuous_im.comp
          ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covX hU).continuous))).mul hη.continuous).continuousOn
      have h3 := intOn_of_contOn_compact hΩ.2.2.1 (hYf_cd.continuous.mul (contDiff_dy hη).continuous).continuousOn
      have hl : ∫ z in Ω, (dy (Yfield a H U) z - k z * (starRingEnd ℂ (U.1 z) * covX U z).im) * η z =
          (∫ z in Ω, dy (Yfield a H U) z * η z) -
          ∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z := by
        have hsub := MeasureTheory.integral_sub h1 h2
        change ∫ z in Ω, (dy (Yfield a H U) z * η z - k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z) =
          (∫ z in Ω, dy (Yfield a H U) z * η z) -
          ∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z at hsub
        rw [← hsub]; exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
      have hr : ∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z - Yfield a H U z * dy η z) =
          -(∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z) -
          ∫ z in Ω, Yfield a H U z * dy η z := by
        have h2n : IntegrableOn (fun z => -k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z) Ω :=
          h2.neg.congr_fun (fun z _ => by
            change -(k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z) = _
            ring) hΩ.1.measurableSet
        have hsub := MeasureTheory.integral_sub h2n h3
        change ∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z - Yfield a H U z * dy η z) =
          (∫ z in Ω, -k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z) -
          ∫ z in Ω, Yfield a H U z * dy η z at hsub
        rw [hsub,
          show ∫ z in Ω, -k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z =
            -(∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covX U z).im * η z) by
              rw [← MeasureTheory.integral_neg]; exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring]
      rw [hl, hr, hibp]; ring
    rw [hsplit]; exact hv
  intro z hz; linarith [h0 z hz]

/-- Strong A-variation Euler-Lagrange equation (y-component): `dx Y_* = -k Im(P̄ Y)`. -/
lemma dx_Yfield_eq {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W) :
    ∀ z ∈ closure Ω, dx (Yfield a H U) z = -k z * (starRingEnd ℂ (U.1 z) * covY U z).im := by
  classical
  have hYf_cd := contDiff_Yfield hc hU
  have hcont : ContinuousOn (fun z => dx (Yfield a H U) z + k z * (starRingEnd ℂ (U.1 z) * covY U z).im) (closure Ω) :=
    ((contDiff_dx hYf_cd).continuous.add
      (hc.1.continuous.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covY hU).continuous)))).continuousOn
  have h0 := eq_zero_on_closure_of_integral_mul_eq_zero hΩ hcont fun η hη _ hη_out => by
    have hfr : ∀ z ∈ frontier Ω, Yfield a H U z * η z = 0 := fun z hz => by
      have : z ∉ Ω := fun h => hz.2 (by rwa [hΩ.1.interior_eq])
      rw [hη_out z this, mul_zero]
    have hv := first_var_A hΩ hc hU hmin (contDiff_const (c := (0 : ℝ))) hη
    simp only [mul_zero, zero_sub, dy, deriv_const] at hv
    have hibp := integral_mul_dx_eq_neg hΩ hYf_cd hη hfr
    have h1 := intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hYf_cd).continuous.mul hη.continuous).continuousOn
    have h2 := intOn_of_contOn_compact hΩ.2.2.1
      ((hc.1.continuous.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covY hU).continuous))).mul hη.continuous).continuousOn
    have h3 := intOn_of_contOn_compact hΩ.2.2.1 (hYf_cd.continuous.mul (contDiff_dx hη).continuous).continuousOn
    have hl : ∫ z in Ω, (dx (Yfield a H U) z + k z * (starRingEnd ℂ (U.1 z) * covY U z).im) * η z =
        (∫ z in Ω, dx (Yfield a H U) z * η z) +
        ∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z := by
      have ha := MeasureTheory.integral_add h1 h2
      change ∫ z in Ω, (dx (Yfield a H U) z * η z + k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z) =
        (∫ z in Ω, dx (Yfield a H U) z * η z) +
        ∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z at ha
      rw [← ha]
      exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
    have hr : ∫ z in Ω, (-(k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z) + Yfield a H U z * dx η z) =
        -(∫ z in Ω, k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z) +
        ∫ z in Ω, Yfield a H U z * dx η z := by
      have ha := MeasureTheory.integral_add h2.neg h3
      change ∫ z in Ω, (-(k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z) + Yfield a H U z * dx η z) =
        (∫ z in Ω, -(k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z)) +
        ∫ z in Ω, Yfield a H U z * dx η z at ha
      rw [ha, MeasureTheory.integral_neg]
    have hv' : ∫ z in Ω, (-(k z * (starRingEnd ℂ (U.1 z) * covY U z).im * η z) + Yfield a H U z * dx η z) = 0 := by
      rw [← hv]; exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
    rw [hr, hibp] at hv'
    rw [hl]; linarith
  intro z hz; linarith [h0 z hz]

/-- Core boundary-vanishing lemma when a defining function satisfies `0 < dx f z₀`. -/
private lemma dx_line_ftc {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g) (y a b : ℝ) :
    ∫ x in a..b, dx g ((x : ℂ) + y * Complex.I) =
      g ((b : ℂ) + y * Complex.I) - g ((a : ℂ) + y * Complex.I) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => g ((x : ℂ) + y * Complex.I))
    (f' := fun x : ℝ => dx g ((x : ℂ) + y * Complex.I))
    (fun x _ => by
      have hd : DifferentiableAt ℝ g ((x : ℂ) + y * Complex.I) :=
        hg.differentiable smTop_ne_zero _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
      have hhd : HasDerivAt (g ∘ fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I)
          (fderiv ℝ g ((x : ℂ) + y * Complex.I) 1) x :=
        hd.hasFDerivAt.comp_hasDerivAt x hlin
      exact (dx_eq_fderiv hd).symm ▸ hhd)
    (((contDiff_dx hg).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable _ _)

private lemma zero_of_sign_integral {g_y : ℝ → ℝ} {y₀ η' v₀ : ℝ}
    (hη'_pos : 0 < η') (hne : v₀ ≠ 0) (hg_int : Integrable g_y) (hIg_zero : ∫ y : ℝ, g_y y = 0)
    (hsign : (0 < v₀ → ∀ y, 0 ≤ g_y y) ∧ (v₀ < 0 → ∀ y, g_y y ≤ 0))
    (hlow_on : ∀ y ∈ Set.Icc (y₀ - η') (y₀ + η'),
      (0 < v₀ → v₀ / 2 ≤ g_y y) ∧ (v₀ < 0 → g_y y ≤ v₀ / 2)) : False := by
  have hvol_pos : 0 < (volume (Set.Icc (y₀ - η') (y₀ + η'))).toReal := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; linarith
  rcases lt_or_gt_of_ne (Ne.symm hne) with hp | hn
  · have h1 : ∫ y in Set.Icc (y₀ - η') (y₀ + η'), g_y y ≤ ∫ y : ℝ, g_y y :=
      setIntegral_le_integral hg_int (Filter.Eventually.of_forall (hsign.1 hp))
    have h2 : (v₀ / 2) * (volume (Set.Icc (y₀ - η') (y₀ + η'))).toReal ≤
        ∫ y in Set.Icc (y₀ - η') (y₀ + η'), g_y y := by
      calc (v₀ / 2) * (volume (Set.Icc (y₀ - η') (y₀ + η'))).toReal
          = ∫ _ in Set.Icc (y₀ - η') (y₀ + η'), (v₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ y in Set.Icc (y₀ - η') (y₀ + η'), g_y y :=
            setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              hg_int.integrableOn measurableSet_Icc (fun y hy => (hlow_on y hy).1 hp)
    linarith [mul_pos (show 0 < v₀ / 2 by linarith) hvol_pos]
  · have h1 : ∫ y : ℝ, g_y y ≤ ∫ y in Set.Icc (y₀ - η') (y₀ + η'), g_y y := by
      have := setIntegral_le_integral (s := Set.Icc (y₀ - η') (y₀ + η')) hg_int.neg
        (Filter.Eventually.of_forall fun y => neg_nonneg.mpr (hsign.2 hn y))
      change ∫ x in Set.Icc (y₀ - η') (y₀ + η'), -g_y x ≤ ∫ x, -g_y x at this
      rw [integral_neg, integral_neg] at this; linarith
    have h2 : ∫ y in Set.Icc (y₀ - η') (y₀ + η'), g_y y ≤
        (v₀ / 2) * (volume (Set.Icc (y₀ - η') (y₀ + η'))).toReal := by
      calc ∫ y in Set.Icc (y₀ - η') (y₀ + η'), g_y y
          ≤ ∫ _ in Set.Icc (y₀ - η') (y₀ + η'), (v₀ / 2) :=
            setIntegral_mono_on hg_int.integrableOn
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc (fun y hy => (hlow_on y hy).2 hn)
        _ = (v₀ / 2) * (volume (Set.Icc (y₀ - η') (y₀ + η'))).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    linarith [mul_neg_of_neg_of_pos (show v₀ / 2 < 0 by linarith) hvol_pos]

private lemma boundary_zero_low_bound {f Y₀ : ℂ → ℝ} {z₀ : ℂ} {δ η r2 : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hη_δ : η ≤ δ) (hne : Y₀ z₀ ≠ 0)
    (hf : ContDiff ℝ smTop f) (hfz : f z₀ = 0)
    (hf_inc : ∀ y : ℝ, |y - z₀.im| ≤ δ → StrictMonoOn (fun x : ℝ => f ((x : ℂ) + y * Complex.I)) (Set.Icc (z₀.re - δ) (z₀.re + δ)))
    (hxs_ex : ∀ y : ℝ, |y - z₀.im| ≤ η → ∃ xs ∈ Set.Icc (z₀.re - δ) (z₀.re + δ), f ((xs : ℂ) + y * Complex.I) = 0)
    (hr2_Y : ∀ ⦃x : ℂ⦄, dist x z₀ < r2 → dist (Y₀ x) (Y₀ z₀) < |Y₀ z₀| / 2)
    (hrect_r2 : ∀ (x y : ℝ), |x - z₀.re| ≤ δ → |y - z₀.im| ≤ η → dist ((x : ℂ) + y * Complex.I) z₀ < r2)
    (φ : ℂ → ℝ) (hφ_one : ∀ w : ℂ, ‖w - z₀‖ ≤ η / 4 → φ w = 1) :
    let g_y : ℝ → ℝ := fun y =>
      if hy : |y - z₀.im| ≤ η then
        let xs := Classical.choose (hxs_ex y hy)
        Y₀ ((xs : ℂ) + y * Complex.I) * φ ((xs : ℂ) + y * Complex.I)
      else 0
    ∃ η' : ℝ, 0 < η' ∧ η' ≤ η / 8 ∧
      ∀ y ∈ Set.Icc (z₀.im - η') (z₀.im + η'),
        (0 < Y₀ z₀ → Y₀ z₀ / 2 ≤ g_y y) ∧ (Y₀ z₀ < 0 → g_y y ≤ Y₀ z₀ / 2) := by
  intro g_y
  have h0_eq : f ((z₀.re : ℂ) + z₀.im * Complex.I) = 0 := by simpa [Complex.re_add_im] using hfz
  have hfL' : f (((z₀.re - η / 8 : ℝ) : ℂ) + z₀.im * Complex.I) < 0 := by
    have := hf_inc z₀.im (by simp [hδ.le]) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : z₀.re - η / 8 < z₀.re)
    linarith
  have hfR' : 0 < f (((z₀.re + η / 8 : ℝ) : ℂ) + z₀.im * Complex.I) := by
    have := hf_inc z₀.im (by simp [hδ.le]) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : z₀.re < z₀.re + η / 8)
    linarith
  have hcL : Continuous (fun y : ℝ => f (((z₀.re - η / 8 : ℝ) : ℂ) + y * Complex.I)) :=
    hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hcR : Continuous (fun y : ℝ => f (((z₀.re + η / 8 : ℝ) : ℂ) + y * Complex.I)) :=
    hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨e1, he1, hb1⟩ := Metric.continuousAt_iff.mp hcL.continuousAt (-f (((z₀.re - η / 8 : ℝ) : ℂ) + z₀.im * Complex.I) / 2) (by linarith)
  obtain ⟨e2, he2, hb2⟩ := Metric.continuousAt_iff.mp hcR.continuousAt (f (((z₀.re + η / 8 : ℝ) : ℂ) + z₀.im * Complex.I) / 2) (by linarith)
  let η' := min (η / 8) (min (e1 / 2) (e2 / 2))
  have hη'_pos : 0 < η' := by positivity
  have hη'_le : η' ≤ η / 8 := min_le_left _ _
  have hη'_L : ∀ y, |y - z₀.im| ≤ η' → f (((z₀.re - η / 8 : ℝ) : ℂ) + y * Complex.I) < 0 := fun y hy => by
    have hd := hb1 (show dist y z₀.im < e1 by
      rw [Real.dist_eq]; linarith [min_le_right (η / 8) (min (e1 / 2) (e2 / 2)), min_le_left (e1 / 2) (e2 / 2)])
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hη'_R : ∀ y, |y - z₀.im| ≤ η' → 0 < f (((z₀.re + η / 8 : ℝ) : ℂ) + y * Complex.I) := fun y hy => by
    have hd := hb2 (show dist y z₀.im < e2 by
      rw [Real.dist_eq]; linarith [min_le_right (η / 8) (min (e1 / 2) (e2 / 2)), min_le_right (e1 / 2) (e2 / 2)])
    rw [Real.dist_eq, abs_lt] at hd; linarith
  refine ⟨η', hη'_pos, hη'_le, fun y hy_mem => ?_⟩
  have hy_abs : |y - z₀.im| ≤ η' := abs_le.mpr ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
  have hy : |y - z₀.im| ≤ η := by linarith
  have hxs_spec := Classical.choose_spec (hxs_ex y hy)
  set xs := Classical.choose (hxs_ex y hy)
  have hxs_lo : z₀.re - η / 8 < xs := by
    by_contra hle; push Not at hle
    have h1 : f (((z₀.re - η / 8 : ℝ) : ℂ) + y * Complex.I) ≥ f ((xs : ℂ) + y * Complex.I) := by
      rcases eq_or_lt_of_le hle with hxeq | hlt
      · rw [hxeq]
      · exact (hf_inc y (hy.trans hη_δ) hxs_spec.1 ⟨by linarith, by linarith⟩ hlt).le
    linarith [hη'_L y hy_abs, hxs_spec.2]
  have hxs_hi : xs < z₀.re + η / 8 := by
    by_contra hge; push Not at hge
    have h1 : f ((xs : ℂ) + y * Complex.I) ≥ f (((z₀.re + η / 8 : ℝ) : ℂ) + y * Complex.I) := by
      rcases eq_or_lt_of_le hge with hxeq | hlt
      · rw [hxeq]
      · exact (hf_inc y (hy.trans hη_δ) ⟨by linarith, by linarith⟩ hxs_spec.1 hlt).le
    linarith [hη'_R y hy_abs, hxs_spec.2]
  have hφ1 : φ ((xs : ℂ) + y * Complex.I) = 1 := hφ_one _ <| by
    have heq : ((xs : ℂ) + y * Complex.I) - z₀ = ((xs - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [heq]
    have htri := norm_add_le ((xs - z₀.re : ℝ) : ℂ) (((y - z₀.im : ℝ) : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have hx' : |xs - z₀.re| ≤ η / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hdY : |Y₀ ((xs : ℂ) + y * Complex.I) - Y₀ z₀| < |Y₀ z₀| / 2 := by
    have hd := hr2_Y (hrect_r2 xs y (abs_le.mpr ⟨by linarith [hxs_spec.1.1], by linarith [hxs_spec.1.2]⟩) hy)
    simpa [Real.dist_eq] using hd
  have hgy_eq : g_y y = Y₀ ((xs : ℂ) + y * Complex.I) := by
    simp only [g_y, hy, ↓reduceDIte]; rw [show Classical.choose (hxs_ex y hy) = xs from rfl, hφ1, mul_one]
  rw [hgy_eq]
  constructor
  · intro hp; rw [abs_of_pos hp, abs_lt] at hdY; linarith
  · intro hn; rw [abs_of_neg hn, abs_lt] at hdY; linarith

private lemma boundary_zero_core {Ω₀ : Set ℂ} {Y₀ : ℂ → ℝ} (z₀ : ℂ)
    (hΩ₀ : IsOpen Ω₀) (hY₀ : ContDiff ℝ smTop Y₀)
    (hdiv : ∀ α : ℂ → ℝ, ContDiff ℝ smTop α → ∫ w in Ω₀, dx (fun u => Y₀ u * α u) w = 0)
    (hdef : ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ smTop f ∧ f z₀ = 0 ∧ 0 < dx f z₀ ∧
      ∀ w ∈ Metric.ball z₀ r, (w ∈ Ω₀ ↔ f w < 0)) :
    Y₀ z₀ = 0 := by
  classical
  obtain ⟨f, r, hr, hf, hfz, hdx_pos, hiff⟩ := hdef
  by_contra hne
  -- Choose small rectangle where `dx f > 0`, `f(x_L, y) < 0 < f(x_R, y)`, and `Y₀` keeps strict sign
  obtain ⟨r1, hr1, hr1_d⟩ := Metric.continuousAt_iff.mp ((contDiff_dx hf).continuous.continuousAt)
    (dx f z₀ / 2) (by linarith)
  obtain ⟨r2, hr2, hr2_Y⟩ := Metric.continuousAt_iff.mp (hY₀.continuous.continuousAt (x := z₀))
    (|Y₀ z₀| / 2) (by positivity)
  let ρ := min (min r r1) r2 / 2
  have hρ : 0 < ρ := by positivity
  have hρ_r : ρ < r := by
    have : ρ < min (min r r1) r2 := half_lt_self (lt_min (lt_min hr hr1) hr2)
    exact this.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_r1 : ρ < r1 := by
    have : ρ < min (min r r1) r2 := half_lt_self (lt_min (lt_min hr hr1) hr2)
    exact this.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_r2 : ρ < r2 := by
    have : ρ < min (min r r1) r2 := half_lt_self (lt_min (lt_min hr hr1) hr2)
    exact this.trans_le (min_le_right _ _)
  let δ := ρ / 2
  have hδ : 0 < δ := by positivity
  have hf_inc : ∀ y, |y - z₀.im| ≤ δ → StrictMonoOn (fun x : ℝ => f (x + y * Complex.I))
      (Set.Icc (z₀.re - δ) (z₀.re + δ)) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx => ?_
    · exact (hf.continuous.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
    · have hx' : x ∈ Set.Ioo (z₀.re - δ) (z₀.re + δ) := by
        simpa [interior_Icc] using hx
      have hdist : dist ((x : ℂ) + y * Complex.I) z₀ < r1 := by
        calc dist ((x : ℂ) + y * Complex.I) z₀
            ≤ |x - z₀.re| + |y - z₀.im| := by
              have heq : ((x : ℂ) + y * Complex.I) - z₀ = ((x - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * Complex.I := by
                apply Complex.ext <;> simp
              rw [dist_eq_norm, heq]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ δ + δ := by
              have : |x - z₀.re| ≤ δ := abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
              linarith
          _ = ρ := by dsimp [δ]; ring
          _ < r1 := hρ_r1
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
      have hhd : HasDerivAt (f ∘ fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I)
          (fderiv ℝ f ((x : ℂ) + (y : ℂ) * Complex.I) 1) x :=
        (hf.differentiable smTop_ne_zero ((x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt x hlin
      rw [show deriv (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * Complex.I)) x =
          fderiv ℝ f ((x : ℂ) + (y : ℂ) * Complex.I) 1 from hhd.deriv,
        ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _)]
      have hd := hr1_d hdist
      rw [Real.dist_eq, abs_lt] at hd; linarith
  have hfL : f ((z₀.re - δ : ℝ) + z₀.im * Complex.I) < 0 := by
    have h0 : f ((z₀.re : ℂ) + z₀.im * Complex.I) = 0 := by
      simpa [Complex.re_add_im] using hfz
    have hlt := hf_inc z₀.im (by simp [hδ.le]) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : z₀.re - δ < z₀.re)
    linarith
  have hfR : 0 < f ((z₀.re + δ : ℝ) + z₀.im * Complex.I) := by
    have h0 : f ((z₀.re : ℂ) + z₀.im * Complex.I) = 0 := by
      simpa [Complex.re_add_im] using hfz
    have hlt := hf_inc z₀.im (by simp [hδ.le]) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : z₀.re < z₀.re + δ)
    linarith
  obtain ⟨η, hη, hη_δ, hη_L, hη_R⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
      (∀ y, |y - z₀.im| ≤ η → f ((z₀.re - δ : ℝ) + y * Complex.I) < 0) ∧
      (∀ y, |y - z₀.im| ≤ η → 0 < f ((z₀.re + δ : ℝ) + y * Complex.I)) := by
    have hcL : Continuous (fun y : ℝ => f ((z₀.re - δ : ℝ) + y * Complex.I)) :=
      hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hcR : Continuous (fun y : ℝ => f ((z₀.re + δ : ℝ) + y * Complex.I)) :=
      hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    obtain ⟨η1, hη1, hb1⟩ := Metric.continuousAt_iff.mp hcL.continuousAt (-f ((z₀.re - δ : ℝ) + z₀.im * Complex.I) / 2) (by linarith)
    obtain ⟨η2, hη2, hb2⟩ := Metric.continuousAt_iff.mp hcR.continuousAt (f ((z₀.re + δ : ℝ) + z₀.im * Complex.I) / 2) (by linarith)
    let η := min δ (min (η1 / 2) (η2 / 2))
    refine ⟨η, by positivity, min_le_left _ _, fun y hy => ?_, fun y hy => ?_⟩
    · have hd := hb1 (show dist y z₀.im < η1 by
        rw [Real.dist_eq]; linarith [min_le_right δ (min (η1 / 2) (η2 / 2)), min_le_left (η1 / 2) (η2 / 2)])
      rw [Real.dist_eq, abs_lt] at hd; linarith
    · have hd := hb2 (show dist y z₀.im < η2 by
        rw [Real.dist_eq]; linarith [min_le_right δ (min (η1 / 2) (η2 / 2)), min_le_right (η1 / 2) (η2 / 2)])
      rw [Real.dist_eq, abs_lt] at hd; linarith
  -- Build smooth bump `α ≥ 0` supported in the rectangle `B(z₀, η/2)` with `α z₀ = 1`
  let φ : ContDiffBump z₀ := ⟨η / 4, η / 2, by linarith, by linarith⟩
  have hφ_cd : ContDiff ℝ smTop φ := φ.contDiff (n := (⊤ : ℕ∞))
  have hrect_sub : ∀ x y : ℝ, |x - z₀.re| ≤ δ → |y - z₀.im| ≤ η →
      dist ((x : ℂ) + y * Complex.I) z₀ < ρ := by
    intro x y hx hy
    have heq : ((x : ℂ) + y * Complex.I) - z₀ = ((x - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hd1 : dist ((x : ℂ) + y * Complex.I) z₀ ≤ |x - z₀.re| + |y - z₀.im| := by
      rw [dist_eq_norm, heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    -- shrink η to δ / 2 if needed — wait: handle using `‖a + b i‖ ≤ sqrt(2) * δ`!
    have hsq : ‖((x - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (x - z₀.re) ^ 2 + (y - z₀.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hle : (x - z₀.re) ^ 2 + (y - z₀.im) ^ 2 ≤ 2 * δ ^ 2 := by
      nlinarith [sq_abs (x - z₀.re), sq_abs (y - z₀.im), abs_nonneg (x - z₀.re), abs_nonneg (y - z₀.im), hy.trans hη_δ]
    have hlt : 2 * δ ^ 2 < ρ ^ 2 := by dsimp [δ]; nlinarith [hρ]
    rw [dist_eq_norm, heq]
    nlinarith [norm_nonneg (((x - z₀.re : ℝ) : ℂ) + ((y - z₀.im : ℝ) : ℂ) * Complex.I), hρ]
  -- Compute `∫_{Ω₀} dx(Y₀ * φ)` by Fubini + 1D FTC
  have heq_0 := hdiv φ hφ_cd
  let hfun : ℝ × ℝ → ℝ := fun p => if (p.1 : ℂ) + p.2 * Complex.I ∈ Ω₀
      then dx (fun u => Y₀ u * φ u) ((p.1 : ℂ) + p.2 * Complex.I) else 0
  have hdx_zero_of_gt : ∀ w : ℂ, φ.rOut < dist w z₀ → dx (fun u => Y₀ u * φ u) w = 0 := fun w hw => by
    have hzero_nb : (fun u => Y₀ u * φ u) =ᶠ[nhds w] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hw)
        fun u hu => by
          have hu' : φ.rOut < dist u z₀ := hu
          change Y₀ u * φ u = 0
          rw [φ.zero_of_le_dist hu'.le, mul_zero]
    have hd : DifferentiableAt ℝ (fun u => Y₀ u * φ u) w := (hY₀.mul hφ_cd).differentiable smTop_ne_zero w
    rw [dx_eq_fderiv hd, hzero_nb.fderiv_eq]; simp
  have hh_int : Integrable hfun (volume.prod volume) := by
    have hcd := contDiff_dx (hY₀.mul hφ_cd)
    have hcomp_s : HasCompactSupport (dx (fun u => Y₀ u * φ u)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (η / 2)) fun w hw => ?_
      by_contra hnot
      have hd : φ.rOut < dist w z₀ := lt_of_not_ge (by simpa [Metric.mem_closedBall, φ] using hnot)
      exact hw (hdx_zero_of_gt w hd)
    have hiC : Integrable (dx (fun u => Y₀ u * φ u)) :=
      hcd.continuous.integrable_of_hasCompactSupport hcomp_s
    have hiΩ : Integrable (Ω₀.indicator (dx (fun u => Y₀ u * φ u))) :=
      hiC.indicator hΩ₀.measurableSet
    rw [← Measure.volume_eq_prod ℝ ℝ]
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    refine ((hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hiΩ).congr
      (Filter.Eventually.of_forall fun p => ?_)
    have hpe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I := by
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    change Ω₀.indicator (dx (fun u => Y₀ u * φ u)) (Complex.measurableEquivRealProd.symm p) = hfun p
    rw [hpe]; by_cases hmem : (p.1 : ℂ) + p.2 * Complex.I ∈ Ω₀ <;>
      simp [hfun, Set.indicator, hmem]
  have hI_eq : ∫ w in Ω₀, dx (fun u => Y₀ u * φ u) w =
      ∫ y : ℝ, ∫ x : ℝ, hfun (x, y) := by
    rw [← integral_indicator hΩ₀.measurableSet]
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have h1 : ∫ w : ℂ, Ω₀.indicator (dx (fun u => Y₀ u * φ u)) w =
        ∫ p : ℝ × ℝ, hfun p := by
      rw [← hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding
        (Ω₀.indicator (dx (fun u => Y₀ u * φ u)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have hpe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + p.2 * Complex.I := by
        apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
      change Ω₀.indicator (dx (fun u => Y₀ u * φ u)) (Complex.measurableEquivRealProd.symm p) = hfun p
      rw [hpe]; by_cases hmem : (p.1 : ℂ) + p.2 * Complex.I ∈ Ω₀ <;>
        simp [hfun, Set.indicator, hmem]
    rw [h1, Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hh_int]
  -- Evaluate inner integral `∫ x, hfun (x, y)` for each `y`
  have hxs_ex : ∀ y : ℝ, |y - z₀.im| ≤ η →
      ∃ xs ∈ Set.Icc (z₀.re - δ) (z₀.re + δ), f ((xs : ℂ) + y * Complex.I) = 0 := fun y hy =>
    intermediate_value_Icc (show z₀.re - δ ≤ z₀.re + δ by linarith)
      (hf.continuous.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
      ⟨(hη_L y hy).le, (hη_R y hy).le⟩
  let g_y : ℝ → ℝ := fun y =>
    if hy : |y - z₀.im| ≤ η then
      let xs := Classical.choose (hxs_ex y hy)
      Y₀ ((xs : ℂ) + y * Complex.I) * φ ((xs : ℂ) + y * Complex.I)
    else 0
  have hinner : ∀ y : ℝ, ∫ x : ℝ, hfun (x, y) = g_y y := by
    intro y
    by_cases hy : |y - z₀.im| ≤ η
    · have hxs_spec := Classical.choose_spec (hxs_ex y hy)
      set xs := Classical.choose (hxs_ex y hy)
      have hxs_Icc : xs ∈ Set.Icc (z₀.re - δ) (z₀.re + δ) := hxs_spec.1
      have hfxs : f ((xs : ℂ) + y * Complex.I) = 0 := hxs_spec.2
      have hslice_eq : (fun x : ℝ => hfun (x, y)) =
          (Set.Ico (z₀.re - δ) xs).indicator (fun x => dx (fun u => Y₀ u * φ u) ((x : ℂ) + y * Complex.I)) := by
        ext x
        by_cases hx_mem : x ∈ Set.Ico (z₀.re - δ) xs
        · have hdist : dist ((x : ℂ) + y * Complex.I) z₀ < r :=
            (hrect_sub x y (abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2, hxs_Icc.2]⟩) hy).trans hρ_r
          have hfx_neg : f ((x : ℂ) + y * Complex.I) < 0 := by
            have := hf_inc y (hy.trans hη_δ) ⟨hx_mem.1, hx_mem.2.le.trans hxs_Icc.2⟩ hxs_Icc hx_mem.2
            linarith
          have hin : (x : ℂ) + y * Complex.I ∈ Ω₀ := (hiff _ hdist).mpr hfx_neg
          rw [Set.indicator_of_mem hx_mem]; dsimp [hfun]; simp [hin]
        · rw [Set.indicator_of_notMem hx_mem]
          by_cases hxl : x < z₀.re - δ
          · have hgt : φ.rOut < dist ((x : ℂ) + y * Complex.I) z₀ := by
              have h1 : |x - z₀.re| ≤ ‖((x : ℂ) + y * Complex.I) - z₀‖ := by
                simpa using Complex.abs_re_le_norm (((x : ℂ) + y * Complex.I) - z₀)
              have h2 : δ < |x - z₀.re| := by rw [abs_of_neg (by linarith)]; linarith
              rw [dist_eq_norm]; dsimp [φ]; linarith
            dsimp [hfun]; by_cases hmem : (x : ℂ) + y * Complex.I ∈ Ω₀
            · simp [hmem, hdx_zero_of_gt _ hgt]
            · simp [hmem]
          · have hxs_le : xs ≤ x := by
              by_contra hlt; exact hx_mem ⟨le_of_not_gt hxl, lt_of_not_ge hlt⟩
            by_cases hxr : x ≤ z₀.re + δ
            · have hdist : dist ((x : ℂ) + y * Complex.I) z₀ < r :=
                (hrect_sub x y (abs_le.mpr ⟨by linarith, by linarith⟩) hy).trans hρ_r
              have hf_nn : 0 ≤ f ((x : ℂ) + y * Complex.I) := by
                rcases eq_or_lt_of_le hxs_le with hxeq | hlt
                · rw [← hxeq]; exact hfxs.ge
                · have := hf_inc y (hy.trans hη_δ) hxs_Icc ⟨by linarith, hxr⟩ hlt; linarith
              have hnot : (x : ℂ) + y * Complex.I ∉ Ω₀ := fun hm => by
                linarith [(hiff _ hdist).mp hm]
              dsimp [hfun]; simp [hnot]
            · have hgt : φ.rOut < dist ((x : ℂ) + y * Complex.I) z₀ := by
                have h1 : |x - z₀.re| ≤ ‖((x : ℂ) + y * Complex.I) - z₀‖ := by
                  simpa using Complex.abs_re_le_norm (((x : ℂ) + y * Complex.I) - z₀)
                have h2 : δ < |x - z₀.re| := by rw [abs_of_pos (by linarith)]; linarith
                rw [dist_eq_norm]; dsimp [φ]; linarith
              dsimp [hfun]; by_cases hmem : (x : ℂ) + y * Complex.I ∈ Ω₀
              · simp [hmem, hdx_zero_of_gt _ hgt]
              · simp [hmem]
      rw [hslice_eq, integral_indicator measurableSet_Ico,
        MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (μ := volume) hxs_Icc.1]
      have hftc := dx_line_ftc (hY₀.mul hφ_cd) y (z₀.re - δ) xs
      have hφL : φ (((z₀.re - δ : ℝ) : ℂ) + y * Complex.I) = 0 := by
        refine φ.zero_of_le_dist ?_
        have h1 : |((z₀.re - δ) - z₀.re)| ≤ ‖(((z₀.re - δ : ℝ) : ℂ) + y * Complex.I) - z₀‖ := by
          simpa using Complex.abs_re_le_norm ((((z₀.re - δ : ℝ) : ℂ) + y * Complex.I) - z₀)
        rw [dist_eq_norm]; dsimp [φ]
        have : |(z₀.re - δ) - z₀.re| = δ := by rw [show (z₀.re - δ) - z₀.re = -δ by ring, abs_neg, abs_of_pos hδ]
        linarith
      rw [hftc, hφL, mul_zero, sub_zero]
      simp only [g_y, hy, ↓reduceDIte]; rfl
    · refine (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)).trans
        (by simp only [g_y, hy, ↓reduceDIte])
      have hgt : φ.rOut < dist ((x : ℂ) + y * Complex.I) z₀ := by
        have hy' : η < |y - z₀.im| := lt_of_not_ge hy
        have h1 : |y - z₀.im| ≤ ‖((x : ℂ) + y * Complex.I) - z₀‖ := by
          simpa using Complex.abs_im_le_norm (((x : ℂ) + y * Complex.I) - z₀)
        rw [dist_eq_norm]; change η / 2 < _; linarith
      dsimp only [hfun]; by_cases hmem : (x : ℂ) + y * Complex.I ∈ Ω₀
      · rw [ite_eq_left hmem]; exact hdx_zero_of_gt _ hgt
      · exact ite_eq_right hmem
  have hg_int : Integrable g_y := by
    have h1 := hh_int.integral_prod_right
    simpa only [hinner] using h1
  have hIg_zero : ∫ y : ℝ, g_y y = 0 := by
    have : ∫ y : ℝ, g_y y = ∫ y : ℝ, ∫ x : ℝ, hfun (x, y) := by simp_rw [hinner]
    rw [this, ← hI_eq, heq_0]
  -- Show `g_y` has constant weak sign everywhere and strict magnitude `≥ |Y₀ z₀| / 2` on `[z₀.im - η', z₀.im + η']`
  obtain ⟨η', hη'_pos, _, hlow_on⟩ := boundary_zero_low_bound hδ hη hη_δ hne hf hfz hf_inc hxs_ex hr2_Y
    (fun x y hx hy => (hrect_sub x y hx hy).trans hρ_r2) (fun w => φ w)
    (fun w hw => φ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm, φ] using hw))
  exact zero_of_sign_integral hη'_pos hne hg_int hIg_zero
    ⟨fun hp y => by
      simp only [g_y]; split_ifs with hy
      · have hxs_spec := Classical.choose_spec (hxs_ex y hy)
        set xs := Classical.choose (hxs_ex y hy)
        have hdY := hr2_Y ((hrect_sub xs y (abs_le.mpr ⟨by linarith [hxs_spec.1.1], by linarith [hxs_spec.1.2]⟩) hy).trans hρ_r2)
        rw [Real.dist_eq, abs_of_pos hp, abs_lt] at hdY
        exact mul_nonneg (by linarith) φ.nonneg
      · exact le_rfl,
     fun hn y => by
      simp only [g_y]; split_ifs with hy
      · have hxs_spec := Classical.choose_spec (hxs_ex y hy)
        set xs := Classical.choose (hxs_ex y hy)
        have hdY := hr2_Y ((hrect_sub xs y (abs_le.mpr ⟨by linarith [hxs_spec.1.1], by linarith [hxs_spec.1.2]⟩) hy).trans hρ_r2)
        rw [Real.dist_eq, abs_of_neg hn, abs_lt] at hdY
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) φ.nonneg
      · exact le_rfl⟩ hlow_on

/-- Natural boundary condition: `Y_* = a B - H = 0` on `frontier Ω`. -/
lemma Yfield_zero_on_frontier {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W) :
    ∀ z ∈ frontier Ω, Yfield a H U z = 0 := by
  classical
  have hYf_cd := contDiff_Yfield hc hU
  have hdx_eq := dx_Yfield_eq hΩ hc hU hmin
  have hdy_eq := dy_Yfield_eq hΩ hc hU hmin
  have hdiv_x : ∀ α : ℂ → ℝ, ContDiff ℝ smTop α → ∫ z in Ω, dx (fun w => Yfield a H U w * α w) z = 0 := by
    intro α hα
    have hv := first_var_A hΩ hc hU hmin (contDiff_const (c := (0 : ℝ))) hα
    have heq : ∫ z in Ω, dx (fun w => Yfield a H U w * α w) z =
        ∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * 0 -
          k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α z -
          Yfield a H U z * (dy (fun _ => 0) z - dx α z)) := by
      refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
      rw [dx_mul hYf_cd hα z, hdx_eq z (subset_closure hz)]
      simp [dy, deriv_const]
    rw [heq]; exact hv
  have hdiv_y : ∀ α : ℂ → ℝ, ContDiff ℝ smTop α → ∫ z in Ω, dy (fun w => Yfield a H U w * α w) z = 0 := by
    intro α hα
    have hv := first_var_A hΩ hc hU hmin hα (contDiff_const (c := (0 : ℝ)))
    have heq : ∫ z in Ω, dy (fun w => Yfield a H U w * α w) z =
        -(∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α z -
          k z * (starRingEnd ℂ (U.1 z) * covY U z).im * 0 -
          Yfield a H U z * (dy α z - dx (fun _ => 0) z))) := by
      rw [← MeasureTheory.integral_neg]
      refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
      rw [dy_mul hYf_cd hα z, hdy_eq z (subset_closure hz)]
      simp [dx, deriv_const]; ring
    rw [heq, hv, neg_zero]
  have hcore := @boundary_zero_core
  -- Apply `hcore` via an `ℝ`-linear isometry mapping `∂_x` to `±∂_x` or `±∂_y`
  intro z₀ hz₀
  obtain ⟨f, r, hr, hf, hfz, hgrad, hiff⟩ := hΩ.2.2.2 z₀ hz₀
  -- Case split on signs of `dx f z₀` and `dy f z₀`
  have hmp_neg_conj : MeasurePreserving (fun w : ℂ => -starRingEnd ℂ w) volume volume := by
    let S : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun w => -starRingEnd ℂ w
        invFun := fun w => -starRingEnd ℂ w
        left_inv := fun w => by simp
        right_inv := fun w => by simp
        map_add' := fun a b => by simp; ring
        map_smul' := fun t a => by simp [Complex.real_smul]
        norm_map' := fun w => by simp }
    exact S.measurePreserving
  have hmp_mul_I : MeasurePreserving (fun w : ℂ => -Complex.I * w) volume volume := by
    let S : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun w => -Complex.I * w
        invFun := fun w => Complex.I * w
        left_inv := fun w => by simp [← mul_assoc]
        right_inv := fun w => by simp [← mul_assoc]
        map_add' := fun a b => by ring
        map_smul' := fun t a => by simp [Complex.real_smul]; ring
        norm_map' := fun w => by simp }
    exact S.measurePreserving
  have hmp_mul_negI : MeasurePreserving (fun w : ℂ => Complex.I * w) volume volume := by
    let S : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun w => Complex.I * w
        invFun := fun w => -Complex.I * w
        left_inv := fun w => by simp [← mul_assoc]
        right_inv := fun w => by simp [← mul_assoc]
        map_add' := fun a b => by ring
        map_smul' := fun t a => by simp [Complex.real_smul]; ring
        norm_map' := fun w => by simp }
    exact S.measurePreserving
  rcases hgrad with hdx_ne | hdy_ne
  · rcases lt_or_gt_of_ne hdx_ne with hdx_neg | hdx_pos
    · -- `dx f z₀ < 0`: reflect `x ↦ -x` (`S w = -conj w`)
      let S : ℂ → ℂ := fun w => -starRingEnd ℂ w
      have hS_cd : ContDiff ℝ smTop S := (Complex.conjCLE.contDiff.neg).of_le le_top
      have hS_inv : ∀ w, S (S w) = w := fun w => by simp [S]
      have hdx_S : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → ∀ w, dx (fun u => g (S u)) w = -dx g (S w) := by
        intro g hg w
        have hdg := (hg.differentiable smTop_ne_zero (S w)).hasFDerivAt
        rw [show S w = S (w + ((0 : ℝ) : ℂ)) by simp] at hdg
        have h1 := hdg.comp_hasDerivAt (0 : ℝ)
          (show HasDerivAt (fun t : ℝ => S (w + (t : ℂ))) (-1 : ℂ) 0 by
            have heq : (fun t : ℝ => S (w + (t : ℂ))) = fun t : ℝ => S w - (t : ℂ) := funext fun t => by
              simp [S]; ring
            rw [heq]; simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_sub (S w))
        change deriv (g ∘ fun t : ℝ => S (w + (t : ℂ))) 0 = -dx g (S w)
        rw [h1.deriv, map_neg, show S (w + ((0 : ℝ) : ℂ)) = S w by simp,
          ← dx_eq_fderiv (hg.differentiable smTop_ne_zero (S w))]
      have hΩ₀_open : IsOpen (S '' Ω) := by
        have heq : S '' Ω = S ⁻¹' Ω := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; change S (S u) ∈ Ω; rwa [hS_inv]
          · intro hw; exact ⟨S w, hw, hS_inv w⟩
        rw [heq]; exact hΩ.1.preimage hS_cd.continuous
      have hres := hcore (S z₀) hΩ₀_open (hYf_cd.comp hS_cd)
        (fun α hα => by
          have heq : S ⁻¹' (S '' Ω) = Ω := by
            ext w; exact ⟨fun ⟨u, hu, h⟩ => (show u = w by rw [← hS_inv u, h, hS_inv w]) ▸ hu,
              fun hw => ⟨w, hw, rfl⟩⟩
          have h1 := hmp_neg_conj.setIntegral_preimage_emb
            (show MeasurableEmbedding S from (Homeomorph.mk ⟨S, S, hS_inv, hS_inv⟩ hS_cd.continuous hS_cd.continuous).measurableEmbedding)
            (dx (fun u => Yfield a H U (S u) * α u)) (S '' Ω)
          rw [heq] at h1
          change ∫ w in S '' Ω, dx (fun u => Yfield a H U (S u) * α u) w = 0
          rw [← h1]
          have h2 : ∫ w in Ω, dx (fun u => Yfield a H U (S u) * α u) (S w) =
              -∫ w in Ω, dx (fun u => Yfield a H U u * α (S u)) w := by
            rw [← MeasureTheory.integral_neg]
            refine setIntegral_congr_fun hΩ.1.measurableSet fun w _ => ?_
            have hcomp_eq : (fun u => Yfield a H U (S u) * α (S (S u))) =
                fun u => Yfield a H U (S u) * α u := funext fun u => by rw [hS_inv]
            have hsw := hdx_S (hYf_cd.mul (hα.comp hS_cd)) (S w)
            change dx (fun u => Yfield a H U (S u) * α (S (S u))) (S w) =
              -dx (fun u => Yfield a H U u * α (S u)) (S (S w)) at hsw
            rw [hcomp_eq, hS_inv] at hsw
            exact hsw
          rw [h2, hdiv_x (fun u => α (S u)) (hα.comp hS_cd), neg_zero])
        ⟨f ∘ S, r, hr, hf.comp hS_cd, by simp [Function.comp, hS_inv, hfz],
          by change 0 < dx (fun u => f (S u)) (S z₀); rw [hdx_S hf (S z₀), hS_inv]; linarith,
          fun w hw => by
            have hd : dist (S w) z₀ < r := by
              have hsub_eq : S w - z₀ = S (w - S z₀) := by
                show -starRingEnd ℂ w - z₀ = -starRingEnd ℂ (w - -starRingEnd ℂ z₀)
                simp; ring
              rw [dist_eq_norm, hsub_eq]
              have hnorm : ‖S (w - S z₀)‖ = ‖w - S z₀‖ := by
                show ‖-starRingEnd ℂ (w - S z₀)‖ = ‖w - S z₀‖
                rw [norm_neg, Complex.norm_conj]
              rw [hnorm, ← dist_eq_norm]; exact hw
            constructor
            · rintro ⟨u, hu, rfl⟩; simp [Function.comp, hS_inv]; exact (hiff u (by simpa [hS_inv] using hd)).mp hu
            · intro hlt; exact ⟨S w, (hiff (S w) hd).mpr hlt, hS_inv w⟩⟩
      simpa [hS_inv] using hres
    · exact hcore z₀ hΩ.1 hYf_cd hdiv_x ⟨f, r, hr, hf, hfz, hdx_pos, hiff⟩
  · rcases lt_or_gt_of_ne hdy_ne with hdy_neg | hdy_pos
    · -- `dy f z₀ < 0`: `S w = I * w`, `S⁻¹ u = -I * u`, `dx(g ∘ S⁻¹)(S w) = -dy g w`
      let S : ℂ → ℂ := fun w => Complex.I * w
      let Si : ℂ → ℂ := fun w => -Complex.I * w
      have hS_cd : ContDiff ℝ smTop S := contDiff_const.mul contDiff_id
      have hSi_cd : ContDiff ℝ smTop Si := contDiff_const.mul contDiff_id
      have hSSi : ∀ w, S (Si w) = w := fun w => by simp [S, Si, ← mul_assoc]
      have hSiS : ∀ w, Si (S w) = w := fun w => by simp [S, Si, ← mul_assoc]
      have hdx_Si : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → ∀ w, dx (fun u => g (Si u)) w = -dy g (Si w) := by
        intro g hg w
        have hdg := (hg.differentiable smTop_ne_zero (Si w)).hasFDerivAt
        rw [show Si w = Si (w + ((0 : ℝ) : ℂ)) by simp] at hdg
        have h1 := hdg.comp_hasDerivAt (0 : ℝ)
          (show HasDerivAt (fun t : ℝ => Si (w + (t : ℂ))) (-Complex.I) 0 by
            have heq : (fun t : ℝ => Si (w + (t : ℂ))) = fun t : ℝ => Si w + (-Complex.I) * (t : ℂ) :=
              funext fun t => by simp [Si]; ring
            rw [heq]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-Complex.I)).const_add (Si w))
        change deriv (g ∘ fun t : ℝ => Si (w + (t : ℂ))) 0 = -dy g (Si w)
        rw [h1.deriv, map_neg, show Si (w + ((0 : ℝ) : ℂ)) = Si w by simp,
          ← dy_eq_fderiv (hg.differentiable smTop_ne_zero (Si w))]
      have hΩ₀_open : IsOpen (S '' Ω) := by
        have heq : S '' Ω = Si ⁻¹' Ω := by
          ext w; exact ⟨fun ⟨u, hu, h⟩ => by simpa [← h, hSiS] using hu, fun hw => ⟨Si w, hw, hSSi w⟩⟩
        rw [heq]; exact hΩ.1.preimage hSi_cd.continuous
      have hres := hcore (S z₀) hΩ₀_open (hYf_cd.comp hSi_cd)
        (fun α hα => by
          have heq : S ⁻¹' (S '' Ω) = Ω := by
            ext w; exact ⟨fun ⟨u, hu, h⟩ => by
              have : u = w := by have := congrArg Si h; simpa [hSiS] using this
              rwa [← this], fun hw => ⟨w, hw, rfl⟩⟩
          have h1 := hmp_mul_negI.setIntegral_preimage_emb
            (show MeasurableEmbedding S from (Homeomorph.mk ⟨S, Si, hSiS, hSSi⟩ hS_cd.continuous hSi_cd.continuous).measurableEmbedding)
            (dx (fun u => Yfield a H U (Si u) * α u)) (S '' Ω)
          rw [heq] at h1
          change ∫ w in S '' Ω, dx (fun u => Yfield a H U (Si u) * α u) w = 0
          rw [← h1]
          have h2 : ∫ w in Ω, dx (fun u => Yfield a H U (Si u) * α u) (S w) =
              -∫ w in Ω, dy (fun u => Yfield a H U u * α (S u)) w := by
            rw [← MeasureTheory.integral_neg]
            refine setIntegral_congr_fun hΩ.1.measurableSet fun w _ => ?_
            have hsw := hdx_Si (hYf_cd.mul (hα.comp hS_cd)) (S w)
            have hcomp_eq : (fun u => Yfield a H U (Si u) * α (S (Si u))) =
                fun u => Yfield a H U (Si u) * α u := funext fun u => by rw [hSSi]
            dsimp only [Function.comp] at hsw
            rw [hcomp_eq, hSiS] at hsw; exact hsw
          rw [h2, hdiv_y (fun u => α (S u)) (hα.comp hS_cd), neg_zero])
        ⟨f ∘ Si, r, hr, hf.comp hSi_cd, by simp [Function.comp, hSiS, hfz],
          by change 0 < dx (fun u => f (Si u)) (S z₀); rw [hdx_Si hf (S z₀), hSiS]; linarith,
          fun w hw => by
            have hd : dist (Si w) z₀ < r := by
              have : Si w - z₀ = Si (w - S z₀) := by simp only [Si, S]; ring_nf; rw [Complex.I_sq]; ring
              rw [dist_eq_norm, this]
              have hnorm : ‖Si (w - S z₀)‖ = ‖w - S z₀‖ := by simp [Si]
              rw [hnorm, ← dist_eq_norm]; exact hw
            constructor
            · rintro ⟨u, hu, rfl⟩; simp [Function.comp, hSiS]; exact (hiff u (by simpa [hSiS] using hd)).mp hu
            · intro hlt; exact ⟨Si w, (hiff (Si w) hd).mpr hlt, hSSi w⟩⟩
      simpa [hSiS] using hres
    · -- `dy f z₀ > 0`: `S w = -I * w`, `S⁻¹ u = I * u`, `dx(g ∘ S⁻¹)(S w) = +dy g w`
      let S : ℂ → ℂ := fun w => -Complex.I * w
      let Si : ℂ → ℂ := fun w => Complex.I * w
      have hS_cd : ContDiff ℝ smTop S := contDiff_const.mul contDiff_id
      have hSi_cd : ContDiff ℝ smTop Si := contDiff_const.mul contDiff_id
      have hSSi : ∀ w, S (Si w) = w := fun w => by simp [S, Si, ← mul_assoc]
      have hSiS : ∀ w, Si (S w) = w := fun w => by simp [S, Si, ← mul_assoc]
      have hdx_Si : ∀ {g : ℂ → ℝ}, ContDiff ℝ smTop g → ∀ w, dx (fun u => g (Si u)) w = dy g (Si w) := by
        intro g hg w
        have hdg := (hg.differentiable smTop_ne_zero (Si w)).hasFDerivAt
        rw [show Si w = Si (w + ((0 : ℝ) : ℂ)) by simp] at hdg
        have h1 := hdg.comp_hasDerivAt (0 : ℝ)
          (show HasDerivAt (fun t : ℝ => Si (w + (t : ℂ))) Complex.I 0 by
            have heq : (fun t : ℝ => Si (w + (t : ℂ))) = fun t : ℝ => Si w + Complex.I * (t : ℂ) :=
              funext fun t => by simp [Si]; ring
            rw [heq]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (Si w))
        change deriv (g ∘ fun t : ℝ => Si (w + (t : ℂ))) 0 = dy g (Si w)
        rw [h1.deriv, show Si (w + ((0 : ℝ) : ℂ)) = Si w by simp,
          ← dy_eq_fderiv (hg.differentiable smTop_ne_zero (Si w))]
      have hΩ₀_open : IsOpen (S '' Ω) := by
        have heq : S '' Ω = Si ⁻¹' Ω := by
          ext w; exact ⟨fun ⟨u, hu, h⟩ => by simpa [← h, hSiS] using hu, fun hw => ⟨Si w, hw, hSSi w⟩⟩
        rw [heq]; exact hΩ.1.preimage hSi_cd.continuous
      have hres := hcore (S z₀) hΩ₀_open (hYf_cd.comp hSi_cd)
        (fun α hα => by
          have heq : S ⁻¹' (S '' Ω) = Ω := by
            ext w; exact ⟨fun ⟨u, hu, h⟩ => by
              have : u = w := by have := congrArg Si h; simpa [hSiS] using this
              rwa [← this], fun hw => ⟨w, hw, rfl⟩⟩
          have h1 := hmp_mul_I.setIntegral_preimage_emb
            (show MeasurableEmbedding S from (Homeomorph.mk ⟨S, Si, hSiS, hSSi⟩ hS_cd.continuous hSi_cd.continuous).measurableEmbedding)
            (dx (fun u => Yfield a H U (Si u) * α u)) (S '' Ω)
          rw [heq] at h1
          change ∫ w in S '' Ω, dx (fun u => Yfield a H U (Si u) * α u) w = 0
          rw [← h1]
          have h2 : ∫ w in Ω, dx (fun u => Yfield a H U (Si u) * α u) (S w) =
              ∫ w in Ω, dy (fun u => Yfield a H U u * α (S u)) w := by
            refine setIntegral_congr_fun hΩ.1.measurableSet fun w _ => ?_
            have hsw := hdx_Si (hYf_cd.mul (hα.comp hS_cd)) (S w)
            have hcomp_eq : (fun u => Yfield a H U (Si u) * α (S (Si u))) =
                fun u => Yfield a H U (Si u) * α u := funext fun u => by rw [hSSi]
            dsimp only [Function.comp] at hsw
            rw [hcomp_eq, hSiS] at hsw; exact hsw
          rw [h2, hdiv_y (fun u => α (S u)) (hα.comp hS_cd)])
        ⟨f ∘ Si, r, hr, hf.comp hSi_cd, by simp [Function.comp, hSiS, hfz],
          by change 0 < dx (fun u => f (Si u)) (S z₀); rw [hdx_Si hf (S z₀), hSiS]; exact hdy_pos,
          fun w hw => by
            have hd : dist (Si w) z₀ < r := by
              have : Si w - z₀ = Si (w - S z₀) := by simp only [Si, S]; ring_nf; rw [Complex.I_sq]; ring
              rw [dist_eq_norm, this]
              have hnorm : ‖Si (w - S z₀)‖ = ‖w - S z₀‖ := by simp [Si]
              rw [hnorm, ← dist_eq_norm]; exact hw
            constructor
            · rintro ⟨u, hu, rfl⟩; simp [Function.comp, hSiS]; exact (hiff u (by simpa [hSiS] using hd)).mp hu
            · intro hlt; exact ⟨Si w, (hiff (Si w) hd).mpr hlt, hSSi w⟩⟩
      simpa [hSiS] using hres

/-- Weak P-variation Euler-Lagrange equation (for arbitrary `Q ∈ C^∞(ℂ, ℂ)`). -/
lemma first_var_P {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W)
    {Q : ℂ → ℂ} (hQ : ContDiff ℝ smTop Q) :
    ∫ z in Ω, (k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
      (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) = 0 := by
  let W : ℝ → Field := fun t => (fun z => U.1 z + (t : ℂ) * Q z, U.2.1, U.2.2)
  have hW_ok : ∀ t : ℝ, okS (W t) := fun t => ⟨hU.1.add (contDiff_const.mul hQ), hU.2.1, hU.2.2⟩
  let c₁ : ℂ → ℝ := fun z => k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
      (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re
  let f : ℝ → ℝ := fun t => energy Ω k a s q H (W t)
  have hX_lin : ∀ t z, covX (W t) z = covX U z + (t : ℂ) * covX (Q, U.2.1, U.2.2) z := by
    intro t z; unfold covX; dsimp [W]
    rw [deriv_x_eq_fderiv ((hU.1.add (contDiff_const.mul hQ)).differentiable smTop_ne_zero z),
        deriv_x_eq_fderiv (hU.1.differentiable smTop_ne_zero z),
        deriv_x_eq_fderiv (hQ.differentiable smTop_ne_zero z)]
    have hf := (hU.1.differentiable smTop_ne_zero z).hasFDerivAt.add
      ((hQ.differentiable smTop_ne_zero z).hasFDerivAt.const_mul (t : ℂ))
    change (fderiv ℝ (U.1 + fun y => (t : ℂ) * Q y) z) 1 - _ = _
    rw [hf.fderiv]; simp; ring
  have hY_lin : ∀ t z, covY (W t) z = covY U z + (t : ℂ) * covY (Q, U.2.1, U.2.2) z := by
    intro t z; unfold covY; dsimp [W]
    rw [deriv_y_eq_fderiv ((hU.1.add (contDiff_const.mul hQ)).differentiable smTop_ne_zero z),
        deriv_y_eq_fderiv (hU.1.differentiable smTop_ne_zero z),
        deriv_y_eq_fderiv (hQ.differentiable smTop_ne_zero z)]
    have hf := (hU.1.differentiable smTop_ne_zero z).hasFDerivAt.add
      ((hQ.differentiable smTop_ne_zero z).hasFDerivAt.const_mul (t : ℂ))
    change (fderiv ℝ (U.1 + fun y => (t : ℂ) * Q y) z) Complex.I - _ = _
    rw [hf.fderiv]; simp; ring
  let d₂ : ℂ → ℝ := fun z =>
    (k z * (‖covX (Q, U.2.1, U.2.2) z‖ ^ 2 + ‖covY (Q, U.2.1, U.2.2) z‖ ^ 2) +
      s z / 4 * (4 * (U.1 z * starRingEnd ℂ (Q z)).re ^ 2 - 2 * (q z - ‖U.1 z‖ ^ 2) * ‖Q z‖ ^ 2)) / 2
  let d₃ : ℂ → ℝ := fun z => s z / 2 * (U.1 z * starRingEnd ℂ (Q z)).re * ‖Q z‖ ^ 2
  let d₄ : ℂ → ℝ := fun z => s z / 8 * ‖Q z‖ ^ 4
  have hexp : ∀ t z, dens k a s q H (W t) z =
      dens k a s q H U z + t * c₁ z + t ^ 2 * d₂ z + t ^ 3 * d₃ z + t ^ 4 * d₄ z := by
    intro t z; unfold dens
    rw [hX_lin t z, hY_lin t z]; dsimp [W, c₁, d₂, d₃, d₄]
    rw [show ‖Q z‖ ^ 4 = (‖Q z‖ ^ 2) ^ 2 by ring]
    simp only [B, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hQ_ok : okS (Q, U.2.1, U.2.2) := ⟨hQ, hU.2.1, hU.2.2⟩
  have hI0 := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens hc hU)
  have hI1 : IntegrableOn c₁ Ω := intOn_of_contOn_compact hΩ.2.2.1 (by
    refine Continuous.continuousOn ?_
    have hX := (contDiff_covX hU).continuous; have hQX := (contDiff_covX hQ_ok).continuous
    have hY := (contDiff_covY hU).continuous; have hQY := (contDiff_covY hQ_ok).continuous
    exact (hc.1.continuous.mul ((Complex.continuous_re.comp (hX.mul (Complex.continuous_conj.comp hQX))).add
        (Complex.continuous_re.comp (hY.mul (Complex.continuous_conj.comp hQY))))).sub
      (((hc.2.2.1.continuous.div_const 2).mul (hc.2.2.2.1.continuous.sub (hU.1.continuous.norm.pow 2))).mul
        (Complex.continuous_re.comp (hU.1.continuous.mul (Complex.continuous_conj.comp hQ.continuous)))))
  have hI2 : IntegrableOn d₂ Ω := intOn_of_contOn_compact hΩ.2.2.1 (by
    have hQX := (contDiff_covX hQ_ok).continuous; have hQY := (contDiff_covY hQ_ok).continuous
    have hc1 := hc.1.continuous; have hs := hc.2.2.1.continuous; have hq := hc.2.2.2.1.continuous
    have hP := hU.1.continuous; have hQc := hQ.continuous
    exact Continuous.continuousOn (by dsimp only [d₂]; fun_prop))
  have hI3 : IntegrableOn d₃ Ω := intOn_of_contOn_compact hΩ.2.2.1
    (((hc.2.2.1.continuous.div_const 2).mul (Complex.continuous_re.comp (hU.1.continuous.mul
      (Complex.continuous_conj.comp hQ.continuous)))).mul (hQ.continuous.norm.pow 2)).continuousOn
  have hI4 : IntegrableOn d₄ Ω := intOn_of_contOn_compact hΩ.2.2.1
    ((hc.2.2.1.continuous.div_const 8).mul (hQ.continuous.norm.pow 4)).continuousOn
  have hf_eq : ∀ t : ℝ, f t = f 0 + t * (∫ z in Ω, c₁ z) + t ^ 2 * (∫ z in Ω, d₂ z) +
      t ^ 3 * (∫ z in Ω, d₃ z) + t ^ 4 * (∫ z in Ω, d₄ z) := by
    intro t
    have hf0 : f 0 = ∫ z in Ω, dens k a s q H U z := by
      dsimp [f, energy]; congr 1; ext z; rw [hexp 0 z]; ring
    dsimp [f, energy]
    have hcongr : ∫ z in Ω, dens k a s q H (W t) z =
        ∫ z in Ω, ((((dens k a s q H U z + t * c₁ z) + t ^ 2 * d₂ z) + t ^ 3 * d₃ z) + t ^ 4 * d₄ z) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by rw [hexp t z]
    have ha4 := MeasureTheory.integral_add (((hI0.add (hI1.const_mul t)).add (hI2.const_mul (t ^ 2))).add (hI3.const_mul (t ^ 3))) (hI4.const_mul (t ^ 4))
    have ha3 := MeasureTheory.integral_add ((hI0.add (hI1.const_mul t)).add (hI2.const_mul (t ^ 2))) (hI3.const_mul (t ^ 3))
    have ha2 := MeasureTheory.integral_add (hI0.add (hI1.const_mul t)) (hI2.const_mul (t ^ 2))
    have ha1 := MeasureTheory.integral_add hI0 (hI1.const_mul t)
    dsimp only [Pi.add_apply] at ha4 ha3 ha2 ha1
    rw [hcongr, ha4, ha3, ha2, ha1,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      show ∫ z in Ω, dens k a s q H (W 0) z = ∫ z in Ω, dens k a s q H U z from hf0]
  have hhd : HasDerivAt f (∫ z in Ω, c₁ z) 0 := by
    have hfe : f = ((((fun _ : ℝ => f 0) + fun y => id y * (∫ z in Ω, c₁ z)) +
        fun y => y ^ 2 * (∫ z in Ω, d₂ z)) + fun y => y ^ 3 * (∫ z in Ω, d₃ z)) +
        fun y => y ^ 4 * (∫ z in Ω, d₄ z) := funext hf_eq
    rw [hfe]
    have h := ((((hasDerivAt_const (0 : ℝ) (f 0)).add ((hasDerivAt_id (0 : ℝ)).mul_const (∫ z in Ω, c₁ z))).add
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ z in Ω, d₂ z)))).add
      (((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ z in Ω, d₃ z)))).add
      (((hasDerivAt_pow 4 (0 : ℝ)).mul_const (∫ z in Ω, d₄ z)))
    exact h.congr_deriv (by norm_num)
  have hlocal : IsLocalMin f 0 := Filter.Eventually.of_forall fun t => by
    have := hmin (W t) (hW_ok t)
    have h0 : energy Ω k a s q H U = f 0 := by
      dsimp [f, energy]; congr 1; ext z; rw [hexp 0 z]; ring
    rwa [h0] at this
  exact hlocal.hasDerivAt_eq_zero hhd

/-- Trivial case: if `U.1 = 0` everywhere on `Ω`, then `Y_* = a B - H = 0` on `closure Ω`. -/
lemma Yfield_eq_zero_of_P_eq_zero {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W)
    (hP0 : ∀ z ∈ Ω, U.1 z = 0) :
    ∀ z ∈ closure Ω, Yfield a H U z = 0 := by
  by_cases hΩe : Ω = ∅
  · intro z hz; simp [hΩe] at hz
  have hne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩe
  classical
  have hYf_cd := contDiff_Yfield hc hU
  have hdx0 : ∀ z ∈ Ω, dx (Yfield a H U) z = 0 := fun z hz => by
    rw [dx_Yfield_eq hΩ hc hU hmin z (subset_closure hz), hP0 z hz]; simp
  have hdy0 : ∀ z ∈ Ω, dy (Yfield a H U) z = 0 := fun z hz => by
    rw [dy_Yfield_eq hΩ hc hU hmin z (subset_closure hz), hP0 z hz]; simp
  have hconst : ∀ z w : ℂ, z ∈ Ω → w ∈ Ω → Yfield a H U z = Yfield a H U w := fun z w hz hw => by
    have hloc : IsLocallyConstant (fun p : Ω => Yfield a H U p.1) := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro ⟨p, hp⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.1 p hp
      refine Filter.eventually_of_mem (Metric.isOpen_ball.preimage continuous_subtype_val |>.mem_nhds
        (Metric.mem_ball_self hr)) fun ⟨u, hu⟩ hur => ?_
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t : ℂ) * (u - p) ∈ Ω := fun t ht =>
        hball (by
          rw [Metric.mem_ball, dist_eq_norm, show p + (t : ℂ) * (u - p) - p = (t : ℂ) * (u - p) by ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [dist_eq_norm] using hur))
      have hd0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Yfield a H U (p + (s : ℂ) * (u - p))) 0 t := fun t ht => by
        have hlin : HasDerivAt (fun s : ℝ => p + (s : ℂ) * (u - p)) (u - p) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (u - p)).const_add p
        have hc' := (hYf_cd.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt t hlin
        have hL0 : fderiv ℝ (Yfield a H U) (p + (t : ℂ) * (u - p)) (u - p) = 0 := by
          have hdeq : u - p = (u - p).re • (1 : ℂ) + (u - p).im • Complex.I := by
            apply Complex.ext <;> simp
          calc fderiv ℝ (Yfield a H U) (p + (t : ℂ) * (u - p)) (u - p)
              = fderiv ℝ (Yfield a H U) (p + (t : ℂ) * (u - p)) ((u - p).re • 1 + (u - p).im • Complex.I) := by
                congr 1
            _ = (u - p).re * dx (Yfield a H U) (p + (t : ℂ) * (u - p)) +
                (u - p).im * dy (Yfield a H U) (p + (t : ℂ) * (u - p)) := by
                rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                  ← dx_eq_fderiv (hYf_cd.differentiable smTop_ne_zero _),
                  ← dy_eq_fderiv (hYf_cd.differentiable smTop_ne_zero _)]
            _ = 0 := by rw [hdx0 _ (hseg t ht), hdy0 _ (hseg t ht)]; ring
        rwa [hL0] at hc'
      have hconst_seg : Yfield a H U (p + (1 : ℝ) * (u - p)) = Yfield a H U (p + (0 : ℝ) * (u - p)) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
          (fun t ht => hd0 t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at h
        exact sub_eq_zero.mp h.symm
      simpa using hconst_seg
    have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hΩ.2.1.isPreconnected
    exact hloc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclopen : IsClopen Ω := ⟨isClosed_of_closure_subset fun z hz => by
      by_contra hnot
      have : z ∈ frontier Ω := ⟨hz, by rwa [hΩ.1.interior_eq]⟩
      rw [hemp] at this; exact this, hΩ.1⟩
    have huniv : Ω = Set.univ := (isClopen_iff.mp hclopen).resolve_left hΩe
    have hbdd : Bornology.IsBounded (Set.univ : Set ℂ) := huniv ▸ hΩ.2.2.1.isBounded.subset subset_closure
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have := hR (Set.mem_univ ((|R| + 1 : ℝ) : ℂ))
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self R]
  obtain ⟨z₀, hz₀⟩ := hfr_ne
  obtain ⟨w₀, hw₀⟩ := hne
  have hval0 : Yfield a H U w₀ = 0 := by
    have hlim : Tendsto (Yfield a H U) (nhdsWithin z₀ Ω) (nhds (Yfield a H U z₀)) :=
      hYf_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hconst_ev : Yfield a H U =ᶠ[nhdsWithin z₀ Ω] fun _ => Yfield a H U w₀ :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => hconst z w₀ hz hw₀
    have hne_bot : (nhdsWithin z₀ Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₀.1
    have hlim2 : Tendsto (Yfield a H U) (nhdsWithin z₀ Ω) (nhds (Yfield a H U w₀)) :=
      tendsto_const_nhds.congr' hconst_ev.symm
    have heq := tendsto_nhds_unique hlim2 hlim
    rwa [Yfield_zero_on_frontier hΩ hc hU hmin z₀ hz₀] at heq
  intro z hz
  by_cases hzm : z ∈ Ω
  · rw [hconst z w₀ hzm hw₀, hval0]
  · exact Yfield_zero_on_frontier hΩ hc hU hmin z ⟨hz, by rwa [hΩ.1.interior_eq]⟩

end EL
end GeoFreeBdy

