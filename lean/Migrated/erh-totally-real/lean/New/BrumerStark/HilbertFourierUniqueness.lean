import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import DedekindZetaZeroFree.Adeles.Lattices.TraceIdealDuality
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Uniqueness of the complex Fourier expansion on a Hilbert cusp chart

Restrict a holomorphic function on a product of upper half planes to one
positive height. Its Fourier coefficients on the real period torus
determine the restriction. To recover the function at a point of another
height, restrict it to the complex line joining the two heights. The real
axis of that line lies in the original slice, so the one-variable identity
theorem applies along the segment from zero to `I`.
-/

noncomputable section
open scoped Classical Topology
open Set Filter Complex UnitAddTorus

namespace New.BrumerStark

variable {ι d : Type*} [Fintype ι] [Fintype d]

/-- The tube domain for the real embeddings of a totally real field. -/
def hilbertTube (ι : Type*) : Set (ι → ℂ) := {z | ∀ i, 0 < (z i).im}

/-- The point with real part `x` and imaginary part `y`. -/
def horizontal (x y : ι → ℝ) : ι → ℂ := fun i ↦ (x i : ℂ) + (y i : ℂ) * I

/-- A holomorphic function on the Hilbert tube vanishing at one fixed
positive height vanishes throughout the tube. -/
theorem eqOn_zero_of_horizontal {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (hilbertTube ι))
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) (hzero : ∀ x : ι → ℝ, f (fun i ↦ (x i : ℂ) + (y i : ℂ) * I) = 0) :
    EqOn f 0 (hilbertTube ι) := by
  intro z hz
  let line : ℂ → ι → ℂ := fun t i ↦ ((z i).re : ℂ) + (y i : ℂ) * I + (((z i).im - y i : ℝ) : ℂ) * t
  let strip : Set ℂ := im ⁻¹' Icc 0 1
  have hconn : IsPreconnected strip :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage imLm).isPreconnected
  have hline (t : ℂ) (ht : t ∈ strip) : line t ∈ hilbertTube ι := by
    intro i
    change 0 ≤ t.im ∧ t.im ≤ 1 at ht
    simp only [line, add_im, ofReal_im, I_im, mul_one, ofReal_re, mul_im, zero_mul, add_zero, zero_add]
    have hi := hz i
    by_cases h1 : t.im = 1
    · simpa [h1] using hi
    · nlinarith [mul_pos (hy i) (sub_pos.mpr (lt_of_le_of_ne ht.2 h1)), mul_nonneg hi.le ht.1]
  have han : AnalyticOnNhd ℂ (f ∘ line) strip := fun t ht ↦
    (hf _ (hline t ht)).comp (by
      apply AnalyticAt.pi
      intro i
      exact analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hfreq : (0 : ℂ) ∈ closure ({t : ℂ | (f ∘ line) t = 0} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := ε / 2
    refine ⟨(t : ℂ), ⟨?_, by simpa [t] using (half_pos hε).ne'⟩, ?_⟩
    · change f (line t) = 0
      convert hzero (fun i ↦ (z i).re + ((z i).im - y i) * t) using 1
      congr 1
      funext i
      simp [line]
      ring
    · simpa [t, dist_zero_right, abs_of_pos hε] using half_lt_self hε
  have H := han.eqOn_zero_of_preconnected_of_mem_closure hconn (show (0 : ℂ) ∈ strip by simp [strip]) hfreq
    (show I ∈ strip by simp [strip])
  have endpt : line I = z := by
    funext i
    apply Complex.ext <;> simp [line]
  simpa [Function.comp_apply, endpt] using H

private def torusQuot : (d → ℝ) → UnitAddTorus d := fun x i ↦ (x i : UnitAddCircle)

omit [Fintype d] in
private theorem torusQuot_open : IsOpenQuotientMap (torusQuot (d := d)) :=
  IsOpenQuotientMap.piMap (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)

private def realRep (t : UnitAddTorus d) : d → ℝ := fun i ↦ Quotient.out (t i)

omit [Fintype d] in
private theorem torusQuot_realRep (t : UnitAddTorus d) : torusQuot (realRep t) = t :=
  funext fun i ↦ Quotient.out_eq' (t i)

/-- Fourier coefficients on the period torus at height `y` in real
coordinates `A`. The indices are the integral coordinates on its dual
lattice, including the zero character. -/
def hilbertSliceCoeff (A : (d → ℝ) ≃L[ℝ] (ι → ℝ)) (y : ι → ℝ)
    (f : (ι → ℂ) → ℂ) (n : d → ℤ) : ℂ :=
  mFourierCoeff (fun t : UnitAddTorus d ↦ f (horizontal (A (realRep t)) y)) n

omit [Fintype ι] in
/-- Scalar multiplication on a component multiplies each slice coefficient by
the same scalar, including the constant term. -/
theorem hilbertSliceCoeff_const_mul (A : (d → ℝ) ≃L[ℝ] (ι → ℝ)) (y : ι → ℝ)
    (c : ℂ) (f : (ι → ℂ) → ℂ) (n : d → ℤ) :
    hilbertSliceCoeff A y (fun z ↦ c * f z) n = c * hilbertSliceCoeff A y f n := by
  unfold hilbertSliceCoeff mFourierCoeff
  simp only [smul_eq_mul, mul_left_comm _ c, MeasureTheory.integral_const_mul]

omit [Fintype d] in
private lemma rep_periodic (u : (d → ℝ) → ℂ)
    (hu : ∀ (x : d → ℝ) (n : d → ℤ), u (x + fun i ↦ (n i : ℝ)) = u x)
    (x : d → ℝ) : u (realRep (torusQuot x)) = u x := by
  have H := torusQuot_realRep (torusQuot x)
  have h (i : d) : ∃ n : ℤ, (n : ℝ) = realRep (torusQuot x) i - x i := by
    have hi := congrFun H i
    change (↑(realRep (torusQuot x) i) : UnitAddCircle) = (x i : UnitAddCircle) at hi
    have h0 : (↑(realRep (torusQuot x) i - x i) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hi, sub_self]
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  choose n hn using h
  convert hu x n using 2
  ext i
  simp [hn]

open MeasureTheory in
/-- The coefficient with probability Haar measure on the period torus,
expressed on the actual parallelotope with Lebesgue measure. Its volume is
the precise factor relating the two normalizations. -/
theorem volume_mul_hilbertSliceCoeff (A : (d → ℝ) ≃L[ℝ] (ι → ℝ)) (y : ι → ℝ)
    (f : (ι → ℂ) → ℂ) (n : d → ℤ)
    (hperiod : ∀ (x : d → ℝ) (m : d → ℤ), f (horizontal (A (x + fun i ↦ (m i : ℝ))) y) =
      f (horizontal (A x) y)) :
    let B := (Pi.basisFun ℝ d).map A.toLinearEquiv
    (volume.real (ZSpan.fundamentalDomain B) : ℂ) * hilbertSliceCoeff A y f n =
      ∫ x in ZSpan.fundamentalDomain B,
        mFourier (-n) (fun i ↦ ((A.symm x) i : UnitAddCircle)) * f (horizontal x y) := by
  intro B
  let S := ZSpan.fundamentalDomain B
  let T := ZSpan.fundamentalDomain (Pi.basisFun ℝ d)
  let μ := (volume : Measure (d → ℝ)).map A
  have hpre : A ⁻¹' S = T := by
    change A ⁻¹' ZSpan.fundamentalDomain ((Pi.basisFun ℝ d).map A.toLinearEquiv) = _
    rw [← ZSpan.map_fundamentalDomain]
    exact A.injective.preimage_image _
  have hT : T = Set.univ.pi (fun _ : d ↦ Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [T, ZSpan.fundamentalDomain]
  have hTvol : volume T = 1 := by rw [hT, MeasureTheory.volume_pi_pi]; simp
  have hμ : μ S = 1 := by
    rw [show μ S = volume (A ⁻¹' S) from Measure.map_apply A.continuous.measurable (ZSpan.fundamentalDomain_measurableSet B),
      hpre, hTvol]
  let c := Measure.addHaarScalarFactor (volume : Measure (ι → ℝ)) μ
  have hmeasure : (volume : Measure (ι → ℝ)) = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  have hvol : volume.real S = (c : ℝ) := by rw [measureReal_def, hmeasure, smul_apply, hμ]; simp
  let g (x : ι → ℝ) := mFourier (-n) (fun i ↦ ((A.symm x) i : UnitAddCircle)) * f (horizontal x y)
  have hraw : hilbertSliceCoeff A y f n = ∫ x in T, g (A x) := by
    rw [hilbertSliceCoeff, mFourierCoeff_eq_integral _ _ 0, hT]
    have hsets : {x : d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} =ᵐ[volume]
        Set.univ.pi (fun _ : d ↦ Set.Ico (0 : ℝ) 1) := by
      have h := Measure.ae_eq_set_pi (μ := fun _ : d ↦ (volume : Measure ℝ))
        (I := Set.univ) (fun _ _ ↦ (Ico_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).symm)
      have hl : {x : d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : d → ℝ) i) ((0 : d → ℝ) i + 1)} =
          Set.univ.pi (fun _ : d ↦ Set.Ioc (0 : ℝ) 1) := by ext; simp
      rw [hl]
      exact h
    rw [Measure.restrict_congr_set hsets]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h := rep_periodic (fun t ↦ f (horizontal (A t) y)) hperiod x
    simp only [smul_eq_mul, g, A.symm_apply_apply]
    congr 1
  have hm : ∫ x in S, g x ∂μ = ∫ x in T, g (A x) := by
    rw [show ∫ x in S, g x ∂μ = ∫ x in A ⁻¹' S, g (A x) from A.toHomeomorph.measurableEmbedding.setIntegral_map g S, hpre]
  change (volume.real S : ℂ) * _ = ∫ x in S, g x
  rw [hvol, hraw, ← hm, hmeasure, Measure.restrict_smul, integral_smul_nnreal_measure]
  rfl

omit [Fintype ι] [Fintype d] in
private theorem continuous_torus_slice (A : (d → ℝ) ≃L[ℝ] (ι → ℝ))
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {f : (ι → ℂ) → ℂ} (hf : ContinuousOn f (hilbertTube ι))
    (hperiod : ∀ (x : d → ℝ) (n : d → ℤ),
      f (horizontal (A (x + fun i ↦ (n i : ℝ))) y) = f (horizontal (A x) y)) :
    Continuous (fun t : UnitAddTorus d ↦ f (horizontal (A (realRep t)) y)) := by
  have hs (x : ι → ℝ) : horizontal x y ∈ hilbertTube ι := by
    intro i
    simpa [horizontal] using hy i
  let u : (d → ℝ) → ℂ := fun x ↦ f (horizontal (A x) y)
  change Continuous (fun t : UnitAddTorus d ↦ u (realRep t))
  rw [← torusQuot_open.continuous_comp_iff]
  have eq : (fun t : UnitAddTorus d ↦ u (realRep t)) ∘ torusQuot = u := funext (rep_periodic u hperiod)
  rw [eq]
  apply (hf.comp_continuous ?_ fun x ↦ hs (A x))
  fun_prop (disch := aesop) [horizontal]

/-- The Fourier coefficients at a single horizontal slice determine a
periodic holomorphic function on the whole Hilbert tube. -/
theorem hilbertSliceCoeff_eq_zero_iff (A : (d → ℝ) ≃L[ℝ] (ι → ℝ))
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (hilbertTube ι))
    (hperiod : ∀ (x : d → ℝ) (n : d → ℤ),
      f (horizontal (A (x + fun i ↦ (n i : ℝ))) y) = f (horizontal (A x) y)) :
    (∀ n, hilbertSliceCoeff A y f n = 0) ↔ EqOn f 0 (hilbertTube ι) := by
  have hs (x : ι → ℝ) : horizontal x y ∈ hilbertTube ι := by
    intro i
    simpa [horizontal] using hy i
  let u : (d → ℝ) → ℂ := fun x ↦ f (horizontal (A x) y)
  have hc := continuous_torus_slice A hy hf.continuousOn hperiod
  let g : C(UnitAddTorus d, ℂ) := ⟨_, hc⟩
  change (∀ n, mFourierCoeff g n = 0) ↔ _
  constructor
  · intro h
    have he : mFourierCoeff g = 0 := funext h
    have summ : Summable (mFourierCoeff g) := he ▸ summable_zero
    have htorus (t : UnitAddTorus d) : g t = 0 := by
      have H := hasSum_mFourier_series_apply_of_summable summ t
      simp only [h, zero_smul] at H
      exact H.unique hasSum_zero
    apply eqOn_zero_of_horizontal hf hy
    intro x
    have H := htorus (torusQuot (A.symm x))
    change u (realRep (torusQuot (A.symm x))) = 0 at H
    rw [rep_periodic u hperiod] at H
    change f (horizontal x y) = 0
    simpa only [u, A.apply_symm_apply] using H
  · intro h n
    have hg : (g : UnitAddTorus d → ℂ) = 0 := funext fun t ↦ h (hs (A (realRep t)))
    rw [hg, mFourierCoeff]
    simp

open MeasureTheory in
/-- Two holomorphic, periodic components with the same coefficients at one
positive height agree throughout the tube. -/
theorem eqOn_of_hilbertSliceCoeff_eq (A : (d → ℝ) ≃L[ℝ] (ι → ℝ))
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {f g : (ι → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (hilbertTube ι)) (hg : AnalyticOnNhd ℂ g (hilbertTube ι))
    (pf : ∀ (x : d → ℝ) (m : d → ℤ), f (horizontal (A (x + fun i ↦ (m i : ℝ))) y) = f (horizontal (A x) y))
    (pg : ∀ (x : d → ℝ) (m : d → ℤ), g (horizontal (A (x + fun i ↦ (m i : ℝ))) y) = g (horizontal (A x) y))
    (he : ∀ n, hilbertSliceCoeff A y f n = hilbertSliceCoeff A y g n) : EqOn f g (hilbertTube ι) := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have hzero := (hilbertSliceCoeff_eq_zero_iff A hy (hf.sub hg) (fun x m ↦ by
    simp only [Pi.sub_apply, pf, pg])).mp (fun n ↦ by
      have cf := (mFourier (-n)).continuous.mul (continuous_torus_slice A hy hf.continuousOn pf)
      have cg := (mFourier (-n)).continuous.mul (continuous_torus_slice A hy hg.continuousOn pg)
      have H := he n
      unfold hilbertSliceCoeff mFourierCoeff at H ⊢
      simp only [Pi.sub_apply, smul_eq_mul, mul_sub] at H ⊢
      rw [integral_sub]
      · exact sub_eq_zero.mpr H
      · exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact fun z hz ↦ sub_eq_zero.mp (hzero hz)

omit [Fintype ι] in
/-- Read a coefficient from an absolutely convergent horizontal Fourier
expansion. The exponential monomials are orthonormal for the probability
Haar measure used by `hilbertSliceCoeff`. -/
theorem hilbertSliceCoeff_of_hasSum (A : (d → ℝ) ≃L[ℝ] (ι → ℝ)) (y : ι → ℝ)
    (f : (ι → ℂ) → ℂ) (c : (d → ℤ) → ℂ) (hc : Summable fun n ↦ ‖c n‖)
    (hf : ∀ x : d → ℝ, HasSum (fun n ↦ c n * mFourier n (fun i ↦ (x i : UnitAddCircle)))
      (f (horizontal (A x) y))) (n : d → ℤ) : hilbertSliceCoeff A y f n = c n := by
  let : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
    inferInstanceAs (MeasureTheory.IsProbabilityMeasure AddCircle.haarAddCircle)
  let g := ∑' m, c m • mFourier m
  have hs : Summable (fun m ↦ c m • mFourier m) :=
    .of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hc)
  have hg (t : UnitAddTorus d) : f (horizontal (A (realRep t)) y) = g t := by
    have h := hf (realRep t)
    change HasSum (fun m ↦ c m * mFourier m (torusQuot (realRep t))) _ at h
    rw [torusQuot_realRep] at h
    exact h.unique (by simpa only [map_smul, ContinuousMap.evalCLM_apply, smul_eq_mul] using
      (ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum)
  change mFourierCoeff (fun t ↦ f (horizontal (A (realRep t)) y)) n = c n
  rw [funext hg, ← mFourierCoeff_toLp, ← mFourierBasis_repr, mFourierBasis.repr_apply_apply, coe_mFourierBasis]
  let φ : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ := (innerSL ℂ (mFourierLp 2 n)).comp (ContinuousMap.toLp 2 MeasureTheory.volume ℂ)
  change φ g = c n
  have hφ (m : d → ℤ) : φ (mFourier m) = if n = m then 1 else 0 :=
    (orthonormal_iff_ite.mp orthonormal_mFourier) n m
  have h := (φ.hasSum hs.hasSum).tsum_eq
  simp only [map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero, tsum_ite_eq'] at h
  exact h.symm

omit [Fintype ι] in
/-- Read a series indexed by an arbitrary copy of the dual lattice, including
a separately specified constant term. -/
theorem hilbertSliceCoeff_of_equiv_hasSum {L : Type*} (e : L ≃ (d → ℤ))
    (A : (d → ℝ) ≃L[ℝ] (ι → ℝ)) (y : ι → ℝ) (f : (ι → ℂ) → ℂ)
    (c₀ : ℂ) (a : L → ℂ) (ha : Summable fun l ↦ ‖a l‖)
    (hf : ∀ x : d → ℝ, HasSum (fun l ↦ a l * mFourier (e l) (fun i ↦ (x i : UnitAddCircle)))
      (f (horizontal (A x) y) - c₀)) (n : d → ℤ) :
    hilbertSliceCoeff A y f n = (if n = 0 then c₀ else 0) + a (e.symm n) := by
  let c (j : d → ℤ) := (if j = 0 then c₀ else 0) + a (e.symm j)
  apply hilbertSliceCoeff_of_hasSum A y f c
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
      ((hasSum_ite_eq (0 : d → ℤ) ‖c₀‖).summable.add (e.symm.summable_iff.mpr ha))
    intro j
    simpa only [c, apply_ite norm, norm_zero, Function.comp_apply] using
      norm_add_le (if j = 0 then c₀ else 0) (a (e.symm j))
  · intro x
    let t : UnitAddTorus d := fun i ↦ (x i : UnitAddCircle)
    have h0 : HasSum (fun j : d → ℤ ↦ (if j = 0 then c₀ else 0) * mFourier j t) c₀ := by
      convert hasSum_ite_eq (0 : d → ℤ) c₀ using 1
      funext j
      by_cases h : j = 0 <;> simp [h, mFourier_zero]
    have hrest := e.symm.hasSum_iff.mpr (hf x)
    simp only [Function.comp_def, Equiv.apply_symm_apply] at hrest
    simpa only [c, add_mul, add_sub_cancel] using h0.add hrest

section IdealPeriods

open NumberField Module
open scoped NumberField nonZeroDivisors

variable (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]
variable (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)

/-- Real coordinates for the period lattice of a Hilbert cusp with
translation ideal `J`. Its integral coordinates are exactly the
translations furnished by the fractional ideal. -/
def idealPeriodCoordinates : (Free.ChooseBasisIndex ℤ J → ℝ) ≃L[ℝ]
    ({v : InfinitePlace F // v.IsReal} → ℝ) := by
  letI : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal v.1)) v.2⟩
  exact ((mixedEmbedding.fractionalIdealLatticeBasis F J).equivFun.symm.trans
    LinearEquiv.prodUnique).toContinuousLinearEquiv

/-- Every vector of integral coordinates maps to the real embeddings of
an element of the prescribed fractional ideal. -/
theorem idealPeriodCoordinates_integral (n : Free.ChooseBasisIndex ℤ J → ℤ) :
    ∃ a ∈ (J : Set F), idealPeriodCoordinates F J (fun i ↦ (n i : ℝ)) =
      (mixedEmbedding F a).1 := by
  let B := mixedEmbedding.fractionalIdealLatticeBasis F J
  have hm : B.equivFun.symm (fun i ↦ (n i : ℝ)) ∈ Submodule.span ℤ (range B) := by
    rw [B.equivFun_symm_apply]
    apply Submodule.sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  obtain ⟨a,ha,he⟩ := (mixedEmbedding.mem_span_fractionalIdealLatticeBasis F J).mp hm
  exact ⟨a,ha,congrArg Prod.fst he.symm⟩

/-- Every arithmetic period has integral torus coordinates. -/
theorem exists_integral_periodCoordinates {a : F} (ha : a ∈ (J : Set F)) :
    ∃ n : Free.ChooseBasisIndex ℤ J → ℤ, idealPeriodCoordinates F J (fun i ↦ (n i : ℝ)) =
      (mixedEmbedding F a).1 := by
  let B := mixedEmbedding.fractionalIdealLatticeBasis F J
  obtain ⟨n,hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    ((mixedEmbedding.mem_span_fractionalIdealLatticeBasis F J).mpr ⟨a,ha,rfl⟩)
  refine ⟨n,?_⟩
  change (B.equivFun.symm (fun i ↦ (n i : ℝ))).1 = _
  rw [B.equivFun_symm_apply]
  simpa only [Int.cast_smul_eq_zsmul] using congrArg Prod.fst hn

/-- At a cusp with any nonzero fractional translation ideal of a totally
real field, the Fourier coefficients at one positive height detect
vanishing of the holomorphic component. Periodicity is required only
under translations by elements of that ideal. -/
theorem idealSliceCoeff_eq_zero_iff
    {y : {v : InfinitePlace F // v.IsReal} → ℝ} (hy : ∀ v, 0 < y v)
    {f : ({v : InfinitePlace F // v.IsReal} → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (hilbertTube _))
    (hperiod : ∀ a ∈ (J : Set F), ∀ x, f (horizontal (x + (mixedEmbedding F a).1) y) =
      f (horizontal x y)) :
    (∀ n, hilbertSliceCoeff (idealPeriodCoordinates F J) y f n = 0) ↔
      EqOn f 0 (hilbertTube _) := by
  apply hilbertSliceCoeff_eq_zero_iff _ hy hf
  intro x n
  obtain ⟨a,ha,he⟩ := idealPeriodCoordinates_integral F J n
  rw [map_add, he]
  exact hperiod a ha _

open DedekindZetaZeroFree.AbelianQuotient.Theta

/-- The integral Fourier indices of the cusp torus are the elements of
the trace-dual fractional ideal. -/
def traceFrequency : (traceDualIdealUnit F J) ≃ₗ[ℤ] (Free.ChooseBasisIndex ℤ J → ℤ) :=
  (LinearEquiv.ofEq _ _ (span_traceDual_basisOfFractionalIdeal F J)).symm.trans
    (((basisOfFractionalIdeal F J).traceDual.restrictScalars ℤ).equivFun)

omit [IsTotallyReal F] in
theorem traceFrequency_apply (ξ : (traceDualIdealUnit F J).val) (i : Free.ChooseBasisIndex ℤ J) :
    ((traceFrequency F J ξ i : ℤ) : ℚ) = Algebra.trace ℚ F ((ξ : F) * basisOfFractionalIdeal F J i) := by
  let B := (basisOfFractionalIdeal F J).traceDual
  let z := (LinearEquiv.ofEq _ _ (span_traceDual_basisOfFractionalIdeal F J)).symm ξ
  change (algebraMap ℤ ℚ) ((B.restrictScalars ℤ).repr z i) = _
  rw [B.restrictScalars_repr_apply ℤ z i, Module.Basis.traceDual_repr_apply]
  rfl

/-- In real cusp coordinates the integral character pairs by the usual
sum over real embeddings, with the trace-dual arithmetic frequency. -/
theorem dot_traceFrequency (ξ : (traceDualIdealUnit F J).val) (x : Free.ChooseBasisIndex ℤ J → ℝ) :
    ∑ i, (traceFrequency F J ξ i : ℝ) * x i =
    ∑ v, (mixedEmbedding F (ξ : F)).1 v * idealPeriodCoordinates F J x v := by
  let B := mixedEmbedding.fractionalIdealLatticeBasis F J
  have hcoords : idealPeriodCoordinates F J x = (B.equivFun.symm x).1 := rfl
  let : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal v.1)) v.2⟩
  have hb (i : Free.ChooseBasisIndex ℤ J) : (traceFrequency F J ξ i : ℝ) =
      ∑ v, (mixedEmbedding F (ξ : F)).1 v * (B i).1 v := by
    have ht := mixedTracePairing_mixedEmbedding F (ξ : F) (basisOfFractionalIdeal F J i)
    rw [← traceFrequency_apply F J ξ i] at ht
    simpa [mixedTracePairing, B] using ht.symm
  rw [hcoords, B.equivFun_symm_apply]
  simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The Fourier monomial itself equals the exponential of the Hilbert
trace pairing, with the period and the sign fixed. -/
theorem mFourier_traceFrequency (ξ : (traceDualIdealUnit F J).val) (x : Free.ChooseBasisIndex ℤ J → ℝ) :
    mFourier (traceFrequency F J ξ) (fun i ↦ (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * I *
        ((∑ v, (mixedEmbedding F (ξ : F)).1 v * idealPeriodCoordinates F J x v : ℝ) : ℂ)) := by
  rw [← dot_traceFrequency F J ξ x]
  change (∏ i, fourier (traceFrequency F J ξ i) (x i : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, Complex.exp_sum, mul_assoc]

/-- Vanishing at all the frequencies of the trace-dual fractional ideal
detects zero on the whole tube from the expansion at a single height. -/
theorem traceSliceCoeff_eq_zero_iff
    {y : {v : InfinitePlace F // v.IsReal} → ℝ} (hy : ∀ v, 0 < y v)
    {f : ({v : InfinitePlace F // v.IsReal} → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (hilbertTube _))
    (hperiod : ∀ a ∈ (J : Set F), ∀ x, f (horizontal (x + (mixedEmbedding F a).1) y) =
      f (horizontal x y)) :
    (∀ ξ : (traceDualIdealUnit F J).val,
      hilbertSliceCoeff (idealPeriodCoordinates F J) y f (traceFrequency F J ξ) = 0) ↔
      EqOn f 0 (hilbertTube _) := by
  rw [← idealSliceCoeff_eq_zero_iff F J hy hf hperiod]
  constructor
  · intro h n
    obtain ⟨ξ,rfl⟩ := (traceFrequency F J).surjective n
    exact h ξ
  · exact fun h ξ ↦ h _

end IdealPeriods

end New.BrumerStark
